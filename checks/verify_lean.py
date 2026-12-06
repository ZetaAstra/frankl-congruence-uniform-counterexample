"""Compile from fresh sources and compare every printed axiom report to the release."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
REPORT = re.compile(r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", re.MULTILINE)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def axiom_reports(output):
    reports = []
    for match in REPORT.finditer(output):
        name, listed = match.groups()
        if listed is None:
            reports.append(f"'{name}' does not depend on any axioms")
            continue
        axioms = [word.strip() for word in listed.split(',') if word.strip()]
        if set(axioms) - STANDARD_AXIOMS:
            raise SystemExit(f"Unexpected dependency in {name}: {axioms}")
        reports.append(f"'{name}' depends on axioms: [{', '.join(axioms)}]")
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.12.0 executable")
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    if not lean:
        raise SystemExit("Lean 4.12.0 was not found.")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.12.0," not in version:
        raise SystemExit("Expected Lean 4.12.0: " + version)
    print(version, flush=True)
    sources = {p.stem:p for p in (ROOT/"lean").glob("*.lean")}
    expected = (ROOT/"verification"/"axioms.txt").read_text(encoding="utf-8").splitlines()
    printed = []
    with tempfile.TemporaryDirectory(prefix="zeta29-") as temp:
        work = Path(temp)
        for path in sources.values():
            shutil.copyfile(path, work/path.name)
        remaining = set(sources)
        while remaining:
            ready = []
            for module in sorted(remaining):
                source = sources[module].read_text(encoding="utf-8")
                imports = set(re.findall(r"^import[ \t]+([\w.]+)", source, re.MULTILINE))
                if not imports.intersection(remaining):
                    ready.append(module)
            if not ready:
                raise SystemExit("Local Lean imports are cyclic.")
            for module in ready:
                result = subprocess.run([lean, "-o", module+".olean", module+".lean"],
                                        cwd=work, env={**os.environ, "LEAN_PATH":str(work)},
                                        capture_output=True, encoding="utf-8")
                print(result.stdout, end="", flush=True)
                if result.stderr:
                    print(result.stderr, end="", flush=True)
                result.check_returncode()
                if "declaration uses 'sorry'" in result.stdout + result.stderr:
                    raise SystemExit("Incomplete Lean proof.")
                reports = axiom_reports(result.stdout)
                source = sources[module].read_text(encoding="utf-8")
                if len(reports) != len(re.findall(r"^#print axioms\s+", source, re.MULTILINE)):
                    raise SystemExit("Missing axiom report in " + module)
                printed.extend(reports)
                remaining.remove(module)
    if not printed or sorted(printed) != sorted(expected):
        raise SystemExit("Axiom reports differ from verification/axioms.txt.")
    print(f"Verified {len(sources)} Lean modules and {len(printed)} axiom reports.")


if __name__ == "__main__":
    main()
