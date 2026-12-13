"""Package only the committed tree and four newly checked Lean exports."""
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

sys.dont_write_bytecode = True
from check_release import configuration, independent
from verify_all import MODULE, PAPERS, ROOT, examples, index, require


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def create():
    require(not git("status", "--porcelain"), "Build a release from a clean checkout.")
    index()
    examples()
    subprocess.run(["lake", "build", MODULE], check=True, cwd=ROOT)
    revision = git("rev-parse", "HEAD").decode().strip()
    version = next(line.split('"')[1] for line in
                   (ROOT / "lakefile.toml").read_text().splitlines() if line.startswith("version = "))
    folder = f"manxome-foes-math-{version}"
    out = ROOT / "dist" / f"{folder}-review.zip"
    out.parent.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as scratch:
        base = Path(scratch)
        snapshot = git("archive", "--format=zip", revision)
        with ZipFile(io.BytesIO(snapshot)) as source:
            files = {p: source.read(p) for p in source.namelist() if not p.endswith("/")}
        files["SOURCE_COMMIT"] = (revision + "\n").encode()
        for key, (_, _, target, _) in PAPERS.items():
            cfg = configuration(key)
            export = base / cfg["export_file_path"]
            export.parent.mkdir(parents=True)
            with export.open("wb") as stream:
                subprocess.run(["lake", "env", "leanexport", target, "--", *cfg["pp_declars"]],
                               cwd=ROOT, check=True, stdout=stream)
            config = export.with_name("nanoda.json")
            config.write_bytes((json.dumps(cfg, indent=2) + "\n").encode())
            independent(base, key)
            for p in (config, export):
                files[p.relative_to(base).as_posix()] = p.read_bytes()
        files["SHA256SUMS"] = "".join(f"{hashlib.sha256(data).hexdigest()}  {path}\n"
                                     for path, data in sorted(files.items())).encode()
        with ZipFile(out, "w") as archive:
            for path, data in sorted(files.items()):
                info = ZipInfo(folder + "/" + path, (2026, 12, 13, 0, 0, 0))
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                info.compress_type = ZIP_DEFLATED
                archive.writestr(info, data)
        with ZipFile(out) as archive:
            require(archive.testzip() is None, "Unreadable release")
    print(f"{hashlib.sha256(out.read_bytes()).hexdigest()}  {out.name}")


if __name__ == "__main__":
    create()
