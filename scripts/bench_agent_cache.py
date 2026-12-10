#!/usr/bin/env python3
"""Compare cold and CAS-restored LeanSys builds on one fresh Linux agent VM.

Example: python3 scripts/bench_agent_cache.py --revision <published-main-sha> \
    --verifier /path/to/ci/turbo-lean --cache-client /path/to/transport/turbo-lean

Run with the Lean toolchain and untrusted sandbox installed. Use the verifier
and cache client pinned by the CI workflow for the revision being measured.
Reports one pair; OS page cache is shared. Repeat before claiming a speedup.

Each arm is a fresh detached checkout. Untrusted verification requires the
static shim archive that CI builds before `turbo-lean build`, so this script
builds it the same way. `--no-auto-worktree-link` is not used: that opt-out
refuses both compiling a missing module and restoring one from CAS.
"""

import argparse
import json
import os
from pathlib import Path
import hashlib
import platform
import shutil
import subprocess
import tempfile
import time

REPO = "Th0rgal/lean-sys"
TARGETS = ["LeanSys:c", "+LeanSys.Core:c"]


def run(*args, cwd, env=None):
    return subprocess.check_output(args, cwd=cwd, env=env, text=True).strip()


def build_shim(checkout, env):
    """Match scripts/ci_verify.sh: the untrusted domain will not compile the extern lib."""
    prefix = run("lean", "--print-prefix", cwd=checkout, env=env)
    obj_dir = checkout / ".lake" / "build" / "c"
    lib_dir = checkout / ".lake" / "build" / "lib"
    obj_dir.mkdir(parents=True, exist_ok=True)
    lib_dir.mkdir(parents=True, exist_ok=True)
    obj = obj_dir / "lean_sys_shim.o"
    archive = lib_dir / "liblean_sys_shim.a"
    subprocess.check_call(
        ["cc", "-I" + str(Path(prefix) / "include"), "-O3", "-fPIC", "-c",
         "c/lean_sys_shim.c", "-o", str(obj)],
        cwd=checkout, env=env)
    subprocess.check_call(["ar", "rcs", str(archive), str(obj)], cwd=checkout, env=env)


def timed_json(args, cwd, env):
    start = time.monotonic()
    report = json.loads(run(*args, cwd=cwd, env=env))
    return report, round(time.monotonic() - start, 3)


def binary_digest(binary):
    digest = hashlib.sha256()
    with open(binary, "rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", required=True, help="published revision in this checkout")
    parser.add_argument("--verifier", default="turbo-lean")
    parser.add_argument("--cache-client", default="turbo-lean")
    args = parser.parse_args()
    verifier = shutil.which(args.verifier)
    client = shutil.which(args.cache_client)
    if not verifier or not client:
        parser.error("install both the verifier and the cache client")
    verifier = str(Path(verifier).resolve())
    client = str(Path(client).resolve())
    source = Path(__file__).resolve().parents[1]
    revision = run("git", "rev-parse", "--verify", "--end-of-options",
                   args.revision + "^{commit}", cwd=source)
    result = {
        "repository": REPO, "revision": revision, "architecture": platform.machine(),
        "verifier": run(verifier, "--version", cwd=source),
        "cache_client": run(client, "--version", cwd=source), "targets": TARGETS,
        "verifier_sha256": binary_digest(verifier), "cache_client_sha256": binary_digest(client),
    }
    # Keep compiler/toolchain setup, but start with no inherited CAS, remote
    # credentials, or fallback stores. Supply a private CAS path to both CLIs.
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("TURBO_LEAN_", "LEANCI_CACHE_", "GH_", "GITHUB_", "LAKE_", "LEAN_PATH"))}
    env.update(TURBO_LEAN_NO_DAEMON="1", TURBO_LEAN_NO_AUTO_PULL="1",
               TURBO_LEAN_EMIT_C="1", TURBO_LEAN_TELEMETRY="off", TURBO_LEAN_JOBS="2",
               LEAN_NUM_THREADS="1", LAKE_ARTIFACT_CACHE="false")
    with tempfile.TemporaryDirectory(prefix="lean-sys-cache-") as tmp:
        checkout = Path(tmp) / "project"
        for arm in ("cold", "restored"):
            start = time.monotonic()
            run("git", "clone", "--quiet", "--no-checkout", "--local", str(source),
                str(checkout), cwd=tmp)
            run("git", "checkout", "--quiet", "--detach", revision, cwd=checkout)
            build_shim(checkout, env)
            setup_s = round(time.monotonic() - start, 3)
            result["toolchain"] = (checkout / "lean-toolchain").read_text().strip()
            store = str(Path(tmp) / arm)
            opts = ["--json", "--cache-dir", store]
            env["TURBO_LEAN_HOME"] = store
            pull_s = 0
            if arm == "restored":
                pull, pull_s = timed_json(
                    [client, *opts, "cache", "pull", "--url", "https://cas.lean.ci",
                     "--repo", REPO, "--project-dir", ".", "--trust-domain", "untrusted"],
                    checkout, env)
                result["pull"] = pull
                if (pull.get("source") != "cas" or pull.get("matched_commit") != revision
                        or (pull.get("cas") or {}).get("downloaded_blobs", 0) <= 0):
                    print(json.dumps(result, indent=2))
                    raise SystemExit("Exact public CAS restore with downloaded blobs required")
            build, build_s = timed_json(
                [verifier, *opts, "build", *TARGETS,
                 "--project-dir", ".", "--trust-domain", "untrusted"], checkout, env)
            result[arm] = {
                "checkout_s": setup_s, "pull_s": pull_s, "build_s": build_s,
                "time_to_check_s": round(setup_s + pull_s + build_s, 3),
                "modules_compiled": build["modules_compiled"],
                "modules_cached": build["modules_cached"], "modules_total": build["modules_total"],
                "modules_up_to_date_reused": build["modules_up_to_date_reused"],
            }
            shutil.rmtree(checkout)
    print(json.dumps(result, indent=2))
    cold, warm = result["cold"], result["restored"]
    cold_hits = cold["modules_cached"] + cold["modules_up_to_date_reused"]
    warm_hits = warm["modules_cached"] + warm["modules_up_to_date_reused"]
    if not (warm["modules_total"] == cold["modules_total"] and cold_hits == 0 and warm_hits > 0
            and warm["modules_compiled"] < cold["modules_compiled"]):
        raise SystemExit("Restore did not measurably reduce compilation on the same target cone")


if __name__ == "__main__":
    main()
