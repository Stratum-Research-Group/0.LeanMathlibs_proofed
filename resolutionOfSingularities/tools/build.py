#!/usr/bin/env python3
"""Run the pinned Lake build with durable logs and a free-disk reserve."""
import datetime
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import time
from cleanup_setups import cleanup_once

ROOT = Path(__file__).resolve().parents[1]
LOGS = ROOT / "build-logs"
LOGS.mkdir(exist_ok=True)
RESERVE = 5 * 1024**3
env = os.environ.copy()
env.setdefault("LEAN_NUM_THREADS", "8")
started = datetime.datetime.now(datetime.timezone.utc).isoformat()
status = {"started_utc": started, "command": ["lake", "build"],
          "threads": env["LEAN_NUM_THREADS"], "reserve_bytes": RESERVE,
          "wrapper_pid": os.getpid(), "state": "starting"}

def save():
    status["updated_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    status["free_bytes"] = shutil.disk_usage(ROOT).free
    tmp = LOGS / "status.tmp"
    tmp.write_text(json.dumps(status, indent=2) + "\n")
    tmp.replace(LOGS / "status.json")

save()
if status["free_bytes"] < RESERVE:
    status["state"] = "stopped_low_disk"
    save()
    raise SystemExit("Less than 5 GiB free; build not started.")

with (LOGS / "build.log").open("a", buffering=1) as log:
    log.write(f"\nBuild started {started}; LEAN_NUM_THREADS={env['LEAN_NUM_THREADS']}\n")
    proc = subprocess.Popen(["lake", "build"], cwd=ROOT, env=env,
                            stdout=log, stderr=subprocess.STDOUT,
                            start_new_session=True)
    status.update(state="running", lake_pid=proc.pid)
    save()
    try:
        while proc.poll() is None:
            status["last_setup_cleanup"] = cleanup_once()
            if shutil.disk_usage(ROOT).free < RESERVE:
                status["state"] = "stopped_low_disk"
                log.write("Stopping: free disk space fell below 5 GiB.\n")
                os.killpg(proc.pid, signal.SIGTERM)
                try:
                    proc.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    os.killpg(proc.pid, signal.SIGKILL)
                    proc.wait()
                break
            save()
            time.sleep(15)
    except BaseException:
        if proc.poll() is None:
            os.killpg(proc.pid, signal.SIGTERM)
        status["state"] = "interrupted"
        save()
        raise
    status["exit_code"] = proc.wait()
    if status["state"] == "running":
        status["state"] = "succeeded" if proc.returncode == 0 else "failed"
    save()
    log.write(f"Build ended: {status['state']}; exit={proc.returncode}\n")
raise SystemExit(proc.returncode)
