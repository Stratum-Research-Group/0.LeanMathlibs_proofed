#!/usr/bin/env python3
"""Import the published source release, checking its recorded SHA-256 hashes."""
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
BASE = "https://www.math.ias.edu/~bhatt/resolutions/"
if (ROOT / "Desingularization.lean").exists():
    print("Source already present; nothing to import.")
    raise SystemExit(0)

manifest = json.loads((ROOT / "source-archives.json").read_text())
assert len(manifest) == 8
paths = []
with tempfile.TemporaryDirectory() as directory:
    temporary = Path(directory)
    for item in manifest:
        name = item["file"]
        assert name.startswith("Resolution_part") and "/" not in name
        archive = ROOT / "imports" / name
        if not archive.exists():
            archive = temporary / name
            print("Downloading", name, flush=True)
            request = urllib.request.Request(BASE + name, headers={"User-Agent": "resolution-source-mirror/1.0"})
            with urllib.request.urlopen(request, timeout=120) as response:
                archive.write_bytes(response.read())
        data = archive.read_bytes()
        assert len(data) == item["size"], (name, "size mismatch")
        assert hashlib.sha256(data).hexdigest() == item["sha256"], (name, "checksum mismatch")
        with tarfile.open(archive) as bundle:
            members = bundle.getmembers()
            assert len(members) == item["members"]
            for member in members:
                path = Path(member.name)
                assert not path.is_absolute() and ".." not in path.parts
                assert path.parts[0] == "Resolution"
                assert member.isfile() or member.isdir()
                relative = Path(*path.parts[1:])
                assert relative.parts and not any(part.startswith(".") for part in relative.parts)
                destination = ROOT / relative
                if member.isdir():
                    destination.mkdir(parents=True, exist_ok=True)
                else:
                    assert not destination.exists(), (str(relative), "would overwrite existing file")
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    with bundle.extractfile(member) as source:
                        destination.write_bytes(source.read())
                    paths.append(str(relative))
        print("Verified and extracted", name, flush=True)
    pathspec = temporary / "paths"
    pathspec.write_bytes(b"".join(path.encode() + b"\0" for path in paths))
    subprocess.run(["git", "add", "--pathspec-from-file=" + str(pathspec), "--pathspec-file-nul"], cwd=ROOT, check=True)
print("Staged", len(paths), "original source files.")
