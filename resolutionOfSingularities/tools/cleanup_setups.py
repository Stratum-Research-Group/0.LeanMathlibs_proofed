#!/usr/bin/env python3
"""Remove reproducible Lake setup JSON only after the module build succeeds.

Lean 4.33.1's Lake writes setup JSON before each compile (Build/Actions.lean:54)
and waits for Lean and optional leanir before returning (lines 60-98).
Build/Common.lean:307-329 writes the successful trace after the build returns.
Build/Module.lean:812-823 does not require setup JSON as a retained artifact.
These paths are beneath the toolchain's src/lean/lake/Lake directory.

Only this project's .lake/build/ir is scanned. Sources, dependencies, proof
artifacts and traces are never removed. A missing setup is regenerated on a
future compilation; incremental reuse does not require it.
"""

import argparse
import datetime
import json
import os
from pathlib import Path
import shutil
import stat
import time


ROOT = Path(__file__).resolve().parents[1]
IR = ROOT / ".lake/build/ir"
LEAN = ROOT / ".lake/build/lib/lean"
LOGS = ROOT / "build-logs"
MARGIN_SECONDS = 30
INTERVAL_SECONDS = 15


def utc_now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def process_exists(pid):
    try:
        os.kill(pid, 0)
        return True
    except ProcessLookupError:
        return False
    except PermissionError:
        # The sandbox can prohibit signalling an existing process.
        return True


def fingerprint(info):
    return (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns,
            info.st_ctime_ns)


def regular_file(path):
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode):
        raise ValueError("Not a regular file")
    return info


def candidates():
    if not IR.is_dir() or IR.is_symlink():
        return
    for directory, dirs, files in os.walk(IR, followlinks=False):
        dirs[:] = [name for name in dirs
                   if not (Path(directory) / name).is_symlink()]
        for name in files:
            if name.endswith(".setup.json"):
                yield Path(directory) / name


def cleanup_once():
    result = {"examined": 0, "removed": 0, "reclaimed_bytes": 0,
              "reclaimed_allocated_bytes": 0, "skipped": 0, "errors": []}
    cutoff = time.time() - MARGIN_SECONDS
    for setup in candidates():
        result["examined"] += 1
        try:
            setup_info = regular_file(setup)
            stem = str(setup.relative_to(IR))[:-len(".setup.json")]
            trace = LEAN / (stem + ".trace")
            olean = LEAN / (stem + ".olean")
            trace_info = regular_file(trace)
            olean_info = regular_file(olean)
            # A stale trace from a previous build cannot qualify a new setup.
            if not (trace_info.st_mtime_ns > setup_info.st_mtime_ns
                    and olean_info.st_mtime_ns > setup_info.st_mtime_ns
                    and trace_info.st_mtime <= cutoff
                    and olean_info.st_mtime <= cutoff):
                result["skipped"] += 1
                continue
            data = json.loads(trace.read_text())
            outputs = data.get("outputs", {})
            if not (data.get("synthetic") is False
                    and isinstance(outputs, dict)
                    and isinstance(outputs.get("o"), list)
                    and outputs["o"]
                    and all(isinstance(item, str) for item in outputs["o"])
                    and isinstance(outputs.get("i"), str) and outputs["i"]
                    and isinstance(outputs.get("c"), str) and outputs["c"]):
                result["skipped"] += 1
                continue
            # Recheck all three files immediately before removing the setup.
            if any(fingerprint(regular_file(path)) != fingerprint(old)
                   for path, old in ((setup, setup_info), (trace, trace_info),
                                     (olean, olean_info))):
                result["skipped"] += 1
                continue
            setup.unlink()
            result["removed"] += 1
            result["reclaimed_bytes"] += setup_info.st_size
            result["reclaimed_allocated_bytes"] += setup_info.st_blocks * 512
        except (FileNotFoundError, ValueError, json.JSONDecodeError):
            # Incomplete/current module outputs are expected during a build.
            result["skipped"] += 1
        except OSError as error:
            result["skipped"] += 1
            if len(result["errors"]) < 10:
                result["errors"].append({"path": str(setup.relative_to(ROOT)),
                                         "error": str(error)})
    return result


def save_status(status):
    LOGS.mkdir(exist_ok=True)
    status["updated_utc"] = utc_now()
    status["free_bytes"] = shutil.disk_usage(ROOT).free
    temporary = LOGS / f"cleanup-status.{os.getpid()}.tmp"
    temporary.write_text(json.dumps(status, indent=2) + "\n")
    temporary.replace(LOGS / "cleanup-status.json")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--once", action="store_true")
    mode.add_argument("--watch", action="store_true")
    parser.add_argument("--pid", type=int,
                        help="Lake process to watch; defaults to build status")
    args = parser.parse_args()
    pid = args.pid
    if args.watch and pid is None:
        try:
            pid = json.loads((LOGS / "status.json").read_text())["lake_pid"]
        except (OSError, ValueError, KeyError) as error:
            parser.error(f"Cannot read Lake PID; pass --pid explicitly: {error}")
    if args.watch and (not isinstance(pid, int) or pid <= 0):
        parser.error("--pid must be positive")
    status = {"started_utc": utc_now(), "cleaner_pid": os.getpid(),
              "lake_pid": pid, "state": "watching" if args.watch else "once",
              "margin_seconds": MARGIN_SECONDS,
              "interval_seconds": INTERVAL_SECONDS,
              "total_removed": 0, "total_reclaimed_bytes": 0,
              "total_reclaimed_allocated_bytes": 0}
    try:
        while True:
            if args.watch and not process_exists(pid):
                status["state"] = "lake_exited"
                break
            result = cleanup_once()
            status["last_pass"] = result
            status["total_removed"] += result["removed"]
            status["total_reclaimed_bytes"] += result["reclaimed_bytes"]
            status["total_reclaimed_allocated_bytes"] += result["reclaimed_allocated_bytes"]
            save_status(status)
            if args.once:
                status["state"] = "completed"
                break
            time.sleep(INTERVAL_SECONDS)
    except KeyboardInterrupt:
        status["state"] = "interrupted"
    except Exception as error:
        status["state"] = "failed"
        status["error"] = repr(error)
        raise
    finally:
        save_status(status)
        print(json.dumps(status, indent=2), flush=True)


if __name__ == "__main__":
    main()
