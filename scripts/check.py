#!/usr/bin/env python3
"""Build every delivered module, exercise the public API and audit axioms/docs."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import os
import shlex
import subprocess
import re
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]


def modules(package: Path, namespace: str) -> list[str]:
    """Discover source modules, including an optional namespace aggregator."""
    sources = sorted((package / namespace).rglob("*.lean"))
    aggregator = package / f"{namespace}.lean"
    if aggregator.is_file():
        sources.insert(0, aggregator)
    if not sources:
        raise RuntimeError(f"No Lean sources found for {namespace} in {package}")
    return [".".join(path.relative_to(package).with_suffix("").parts) for path in sources]


def lake_command() -> list[str]:
    """Read the Lake command from the `LAKE` environment variable."""
    command = shlex.split(os.environ.get("LAKE", "lake"))
    if not command:
        raise RuntimeError("LAKE must contain a nonempty command")
    return command


TIMES: dict[str, list[float]] = {}


def run(*args: str, step: str = "other") -> None:
    print("+ " + " ".join(args), flush=True)
    start = time.monotonic()
    subprocess.run(args, cwd=ROOT, check=True)
    TIMES.setdefault(step, []).append(time.monotonic() - start)


def run_many(commands: list[tuple[str, ...]], jobs: int, step: str) -> None:
    """Run independent commands, at most `jobs` at a time; print each output in order.

    Fail if any command failed, after all have finished, so that every failure is reported."""
    if jobs <= 1:
        for command in commands:
            run(*command, step=step)
        return

    def one(command: tuple[str, ...]) -> tuple[tuple[str, ...], subprocess.CompletedProcess, float]:
        start = time.monotonic()
        result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
        return command, result, time.monotonic() - start

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(one, commands))
    failed = []
    for command, result, elapsed in results:
        print("+ " + " ".join(command), flush=True)
        sys.stdout.write(result.stdout)
        sys.stderr.write(result.stderr)
        TIMES.setdefault(step, []).append(elapsed)
        if result.returncode:
            failed.append((command, result.returncode))
    if failed:
        for command, code in failed:
            print(f"FAILED (exit {code}): {' '.join(command)}", file=sys.stderr, flush=True)
        raise subprocess.CalledProcessError(failed[0][1], failed[0][0])


def report_times(wall: float, jobs: int) -> None:
    parts = [f"{step} {sum(times):.0f}s ({len(times)})" for step, times in TIMES.items()]
    print(f"check.py timing (jobs={jobs}, wall {wall:.0f}s): " + ", ".join(parts), flush=True)


def audit_source(names: list[str]) -> str:
    imports = "\n".join(f"import all {name}" for name in names)
    expected = ", ".join(f"`{name}" for name in names)
    return f"""/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
{imports}
import Lean.Util.CollectAxioms
import Batteries.Tactic.Lint

/-! Generated project and vendor axiom audit, including private/generated constants. -/

-- Generated file: one import line per audited module, so its length grows with the library.
set_option linter.style.longFile 0

open Lean in
-- The module array literal below grows with the library; past ~2500 modules its compilation
-- exceeds the default recursion depth of the code generator.
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
-- The audited module list of the whole library is one large array literal.
run_cmd do
  let env := (← getEnv).setExporting false
  let expected : Array Name := #[{expected}]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for modName in expected do
    unless env.header.moduleNames.contains modName do
      throwError "Missing audited module {{modName}}"
  for idx in [:env.header.moduleNames.size] do
    if expected.contains env.header.moduleNames[idx]! then
      for name in env.header.moduleData[idx]!.constNames do
        let axioms ← collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Forbidden axiom {{ax}} in {{name}}"
        checked := checked + 1
  if checked == 0 then throwError "Audit selected no project constants"
  logInfo m!"Axiom audit passed: {{checked}} constants from {{expected.size}} modules."

#lint only docBlame in BGW
"""


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1,
                        help="compile up to this many consumer files at once (default 1)")
    jobs = parser.parse_args().jobs
    wall = time.monotonic()
    bgw = modules(ROOT, "BGW")
    vendor = modules(ROOT / "vendor/brownian-motion", "BrownianMotion")
    vendor += modules(ROOT / "vendor/kolmogorov-extension4", "KolmogorovExtension4")
    run(sys.executable, "scripts/check_imports.py", step="imports")
    lake = lake_command()
    # BGW's glob covers all its sources; explicit supplier targets cover orphan modules too.
    run(*lake, "build", "BGW", *(f"+{name}" for name in vendor), step="build")
    lean = (
        *lake, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
        "-Dlinter.style.header=true", "-Dlinter.style.native=true",
        "-Dlinter.style.maxHeartbeats=true", "-Dlinter.style.longFile=1500",
    )
    consumers = sorted((ROOT / "BGWTest").rglob("*.lean"))
    if not consumers:
        raise RuntimeError("No Lean consumer files found under BGWTest")
    # A consumer may import another BGWTest module (a shared fixture). Per-file Lean calls emit no
    # importable artifacts, so compile every imported test module to an .olean first, suppliers
    # before their importers.
    test_imports = {
        consumer: re.findall(r"^(?:public\s+)?import\s+(BGWTest(?:\.\w+)+)", consumer.read_text(),
                             re.MULTILINE)
        for consumer in consumers
    }
    compiled: set[str] = set()

    def compile_test_supplier(module: str, stack: tuple[str, ...] = ()) -> None:
        if module in compiled:
            return
        if module in stack:
            raise RuntimeError(f"Import cycle among BGWTest modules: {' -> '.join(stack + (module,))}")
        source = ROOT / (module.replace(".", "/") + ".lean")
        if not source.exists():
            raise RuntimeError(f"BGWTest module {module} is imported but {source} does not exist")
        for dependency in test_imports.get(source, []):
            compile_test_supplier(dependency, stack + (module,))
        target = ROOT / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        run(*lean, "-o", str(target), str(source.relative_to(ROOT)), step="test suppliers")
        compiled.add(module)

    for module in sorted({m for modules_ in test_imports.values() for m in modules_}):
        compile_test_supplier(module)
    commands = [(*lean, str(consumer.relative_to(ROOT))) for consumer in consumers]
    run_many(commands, jobs, "consumers")
    # Generate imports from the current checkout, never from a hand-maintained manifest.
    with tempfile.TemporaryDirectory(prefix="bgw-check-") as temporary:
        audit = Path(temporary) / "Audit.lean"
        audit.write_text(audit_source(bgw + vendor), encoding="utf-8")
        run(*lean, str(audit), step="audit")
    report_times(time.monotonic() - wall, jobs)


if __name__ == "__main__":
    main()
