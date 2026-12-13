"""Verify the Lean artifact. Only the Python standard library is required."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TARGET = "PlatosKey.Unique.Paper"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
CLAIMS = {
    'Unique.LocalMap.joint',
    'Unique.LocalMap.low',
    'Unique.times',
    'Unique.Error.widen',
    'Unique.Error.times',
    'Unique.Error.linear',
    'Unique.Error.support',
    'Unique.Error.constant',
    'Unique.Bank.and',
    'Unique.Bank.up',
    'Unique.Bank.all',
    'Unique.tiny',
    'Unique.atom',
    'Unique.triple',
    'Unique.fac',
    'Unique.choose_bound',
    'Unique.tail',
    'Unique.geometric',
    'Unique.scope',
    'Unique.low_guard',
    'Unique.invariant',
    'Unique.valid',
    'Unique.certified',
    'Unique.unpack_digit',
    'Unique.digit_unpack',
    'Unique.xor_eq',
    'Unique.mem_code',
    'Unique.zero_code',
    'Unique.difference',
    'Unique.code_add',
    'Unique.code_size',
    'Unique.distance',
    'Unique.Net.compile',
    'Unique.eigen_independent',
    'Unique.dimension',
    'Unique.signals',
    'Unique.family',
    'Unique.full',
    'Unique.separates',
    'Unique.exact_signal',
    'Unique.gates',
    'Unique.any_step',
    'Unique.odd_step',
    'Unique.Closed.union',
    'Unique.boundary',
    'Unique.closure',
    'Unique.Covers.sub',
    'Unique.peel',
    'Unique.Net.read',
    'Unique.Net.blank',
    'Unique.Net.inLabels',
    'Unique.Net.inShared',
    'Unique.Net.total',
    'Unique.Net.plant',
    'Unique.Net.only',
    'Unique.completions',
    'Unique.all_lengths',
    'Unique.reduce_signal',
    'Unique.compress',
    'Unique.rank_limit',
    'Unique.impossible',
    'Unique.no_eigen_readout',
    'Unique.unique_readouts',
    'Unique.Space.sub',
    'Unique.Space.pull',
    'Unique.separate',
    'Unique.Waste.space',
    'Unique.project',
    'Unique.Error.localize',
    'Unique.integrate',
    'Unique.kernels',
    'Unique.mass',
    'Unique.leak_bound',
    'Unique.sample_exists',
    'Unique.entropy',
    'Unique.many',
    'Unique.Net.size',
    'Unique.incidences',
    'Unique.split_graph',
    'Unique.obtain_graph',
    'Unique.charts_card',
    'Unique.low_span',
    'Unique.covering',
    'Unique.functional',
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(*cmd):
    print("$", *cmd, flush=True)
    task = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    print(task.stdout, end="", flush=True)
    if task.returncode:
        raise SystemExit(task.returncode)
    return task.stdout


def second_check():
    # Export only the audited declarations and their transitive dependencies.
    # The binary stream must not pass through a shell's text conversion.
    with tempfile.TemporaryDirectory() as scratch:
        export = Path(scratch) / "proofs.ndjson"
        config = Path(scratch) / "nanoda.json"
        names = ["PlatosKey." + name for name in sorted(CLAIMS)]
        cmd = ["lake", "env", "leanexport", TARGET, "--", *names]
        print("$", *cmd, flush=True)
        with export.open("wb") as output:
            subprocess.run(cmd, cwd=ROOT, check=True, stdout=output)
        config.write_text(json.dumps({
            "export_file_path": str(export),
            "permitted_axioms": sorted(AXIOMS),
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_to_stdout": True,
            "pp_declars": names,
            "pp_options": {"proofs": False, "width": 100},
            "print_success_message": True,
        }), encoding="utf-8")
        print("$ nanoda_bin <temporary config>", flush=True)
        result = subprocess.run(["nanoda_bin", str(config)], cwd=ROOT, check=True,
                                stdout=subprocess.PIPE, encoding="utf-8").stdout
        summary = re.search(r"Checked [\d,]+ declarations with no errors", result)
        if not summary or any("theorem " + name + " " not in result for name in names):
            print(result)
            raise SystemExit("Incomplete external theorem check")
        print(summary.group())
        print("PASS  Nanoda verified all exported claims and their dependencies")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="get only the mathlib imports used")
    parser.add_argument("--fresh", action="store_true", help="replay the entire import closure")
    parser.add_argument("--second", action="store_true", help="check the exported claims with Nanoda")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    if not shutil.which("lake"):
        raise SystemExit("Install the pinned Lean toolchain and put lake on PATH.")
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    os.environ.setdefault("MATHLIB_NO_CACHE_ON_UPDATE", "1")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    rev = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    if rev != MATHLIB:
        raise SystemExit("Unexpected mathlib revision in the manifest")
    print("mathlib", rev)
    version = run("lean", "--version")
    if "version 4.35.0," not in version:
        raise SystemExit("Unexpected Lean version")
    if args.cache:
        imports = set()
        for file in (ROOT / "PlatosKey").rglob("*.lean"):
            imports.update(re.findall(r"^public import (Mathlib\.[\w.]+)$",
                                      file.read_text(encoding="utf-8"), re.M))
        run("lake", "exe", "cache", "get", *sorted(imports))
    run("lake", "build", TARGET)
    audit = run("lake", "env", "lean", "unique/Audit.lean")
    found = re.findall(r"'PlatosKey\.([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", audit)
    if len(found) != len(CLAIMS) or {name for name, _ in found} != CLAIMS:
        raise SystemExit("Unexpected or missing theorem in axiom audit")
    for name, axioms in found:
        if {s.strip() for s in axioms.split(",")} - AXIOMS:
            raise SystemExit(f"Unexpected dependency in {name}: {axioms}")
    print(f"PASS  {len(found)} declarations audited")
    if args.fresh:
        run("lake", "env", "leanchecker", "--fresh", "-v", TARGET)
        print("PASS  Lean kernel replay from empty environment")
    if args.second:
        second_check()
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
