"""Build all four studies, check every audited declaration and run the examples."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODULE = "ManxomeFoesMath"
PAPERS = {
    "prime-square": ("", "Prime-square certificates", "PlatosKey", 15),
    "integer": ("integer/", "Integer certificates", "PlatosKey.Integer.Paper", 29),
    "reuse": ("reuse/", "Modular clause learning", "PlatosKey.Reuse.Paper", 68),
    "unique": ("unique/", "Unique-solution readouts", "PlatosKey.Unique.Paper", 84),
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def run(*args):
    print("$", *args, flush=True)
    subprocess.run(args, cwd=ROOT, check=True)


def claims(key):
    prefix, title, target, count = PAPERS[key]
    audit = (ROOT / prefix / "Audit.lean").read_text(encoding="utf8")
    names = re.findall(r"^#print axioms (PlatosKey\.[\w.]+)$", audit, re.M)
    spec = runpy.run_path(str(ROOT / prefix / "verify.py"))
    require(len(names) == len(set(names)) == count, f"Wrong audit length for {title}")
    require(set(names) == {"PlatosKey." + x for x in spec["CLAIMS"]}, f"Claim mismatch in {title}")
    require(spec["AXIOMS"] == AXIOMS and spec["MATHLIB"] == MATHLIB, f"Check pins for {title}")
    require(spec.get("TARGET", "PlatosKey") == target, f"Unexpected target for {title}")
    return names


def locations():
    """Index the simple namespace and theorem syntax used by these modules."""
    result = {}
    for src in sorted((ROOT / "PlatosKey").rglob("*.lean")):
        scope = []
        for n, line in enumerate(src.read_text(encoding="utf8").splitlines(), 1):
            opener = re.fullmatch(r"namespace ([\w.]+)", line)
            if opener:
                scope.append(opener[1])
            if scope and line.strip() == "end " + scope[-1]:
                scope.pop()
            name = re.match(r"^(?:@\[[^]]+\] )?(?:theorem|lemma) ([\w.]+)", line)
            if name:
                full = ".".join(scope + [name[1]])
                require(full not in result, f"Duplicate declaration {full}")
                result[full] = (src.relative_to(ROOT).as_posix(), n)
    return result


def index(write=False):
    """Produce source links, then compare the checked-in files byte for byte."""
    loc = locations()
    records = []
    md = ["# Index of audited theorems", "",
          "Each link points to a declaration in the Lean source. The audit files print its axiom dependencies. "
          "Run `python verify_all.py --write-index` to regenerate this index.", ""]
    for key, (prefix, title, module, count) in PAPERS.items():
        names = claims(key)
        md += [f"## {title}", "", f"[Audit of {count} declarations](../{prefix}Audit.lean)", ""]
        for name in sorted(names):
            require(name in loc, f"No declaration found for {name}")
            path, line = loc[name]
            records.append(dict(paper=key, module=module, theorem=name, file=path, line=line))
            md.append(f"- [{name}](../{path}#L{line})")
        md.append("")
    require(len(set(r["theorem"] for r in records)) == 196, "Expected 196 distinct theorems")
    for filename, text in [("theorems.md", "\n".join(md)),
                           ("theorems.json", json.dumps(records, indent=2) + "\n")]:
        path = ROOT / "docs" / filename
        if write:
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(text.encode())
        require(path.read_text(encoding="utf8") == text, f"Regenerate {filename} with --write-index")
    print(f"PASS  {len(records)} distinct audited theorems indexed", flush=True)


def examples():
    for prefix, title, _, _ in PAPERS.values():
        if not prefix:
            continue
        output = subprocess.check_output([sys.executable, "-B", prefix + "example.py"],
                                         cwd=ROOT, encoding="utf8")
        reference = (ROOT / prefix / "verification/example.txt").read_text(encoding="utf8")
        require(output.splitlines() == reference.splitlines(), f"Example changed in {title}")
        print(f"PASS  {title} example", flush=True)


def audit(key):
    prefix, title, _, _ = PAPERS[key]
    expected = set(claims(key))
    check = subprocess.run(["lake", "env", "lean", prefix + "Audit.lean"], cwd=ROOT,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8")
    print(check.stdout, flush=True)
    check.check_returncode()
    entries = re.findall(r"'(PlatosKey\.[\w.]+)' depends on axioms:\s*\[([^\]]*)\]", check.stdout)
    require(len(entries) == len(expected) and {n for n, _ in entries} == expected,
            f"Missing or duplicated audit entry for {title}")
    for name, values in entries:
        require({s.strip() for s in values.split(",")} <= AXIOMS, f"Check {name} dependencies")
    print(f"PASS  {title} audited {len(entries)} declarations", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="obtain cached mathlib imports")
    parser.add_argument("--fresh", action="store_true", help="replay the unified import closure")
    parser.add_argument("--second", action="store_true", help="export all studies to Nanoda")
    parser.add_argument("--write-index", action="store_true", help="only regenerate the two indexes")
    parser.add_argument("--examples-only", action="store_true", help="only check index and examples")
    args = parser.parse_args()
    index(args.write_index)
    if args.write_index:
        return
    examples()
    if args.examples_only:
        return
    os.environ.setdefault("MATHLIB_NO_CACHE_ON_UPDATE", "1")
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf8"))
    require([p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"] == [MATHLIB],
            "Unexpected mathlib revision")
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, encoding="utf8")
    require("version 4.35.0," in version, "Use the pinned Lean version")
    print(version.strip(), "\nmathlib", MATHLIB, flush=True)
    if args.cache:
        imports = {m for src in (ROOT / "PlatosKey").rglob("*.lean")
                   for m in re.findall(r"^(?:public )?import (Mathlib\.[\w.]+)$",
                                       src.read_text(encoding="utf8"), re.M)}
        require(imports, "No mathlib imports found")
        run("lake", "exe", "cache", "get", *sorted(imports))
    run("lake", "build", MODULE)
    for key in PAPERS:
        audit(key)
    if args.fresh:
        run("lake", "env", "leanchecker", "--fresh", "-v", MODULE)
        print("PASS  Fresh kernel replay for all four studies", flush=True)
    if args.second:
        for prefix, title, _, _ in PAPERS.values():
            print("Independent check of", title, flush=True)
            runpy.run_path(str(ROOT / prefix / "verify.py"))["second_check"]()
    print("PASS  All requested checks completed", flush=True)


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
