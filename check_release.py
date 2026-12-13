"""Check a complete extracted release with Python and nanoda_bin on PATH."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
from verify_all import AXIOMS, PAPERS, ROOT, claims, examples, index, require


def configuration(key):
    return {
        "export_file_path": f"independent/{key}/proofs.ndjson",
        "permitted_axioms": sorted(AXIOMS),
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "pp_declars": sorted(claims(key)),
        "pp_to_stdout": True,
        "pp_options": {"proofs": False, "width": 100},
        "print_success_message": True,
    }


def independent(folder, key):
    expected = configuration(key)
    config = folder / "independent" / key / "nanoda.json"
    require(json.loads(config.read_text(encoding="utf8")) == expected, f"Configuration mismatch in {key}")
    result = subprocess.run(["nanoda_bin", str(config)], cwd=folder, check=True,
                            stdout=subprocess.PIPE, encoding="utf8").stdout
    summary = re.search(r"Checked [\d,]+ declarations with no errors", result)
    require(summary is not None, f"Missing checker result for {key}")
    for name in expected["pp_declars"]:
        require("theorem " + name + " " in result, f"Missing declaration {name}")
    print(f"PASS  {key}  {len(expected['pp_declars'])} named theorems. {summary.group()}", flush=True)


def hashes():
    manifest = ROOT / "SHA256SUMS"
    require(manifest.is_file(), "Extract the full review archive or run verify_all.py for a source checkout.")
    seen = set()
    for line in manifest.read_text(encoding="utf8").splitlines():
        digest, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        require(ROOT in path.parents and name not in seen, f"Bad manifest entry {name}")
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"Changed file {name}")
        seen.add(name)
    for path in ROOT.rglob("*"):
        if path.is_file() and path != manifest:
            name = path.relative_to(ROOT).as_posix()
            if name.startswith((".lake/", ".git/")) or "__pycache__" in path.parts:
                continue
            require(name in seen, f"Unlisted file {name}. Check a clean extraction.")
    print(f"PASS  {len(seen)} file hashes", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", nargs="?", choices=list(PAPERS))
    args = parser.parse_args()
    hashes()
    index()
    examples()
    for key in ([args.paper] if args.paper else PAPERS):
        independent(ROOT, key)


if __name__ == "__main__":
    main()
