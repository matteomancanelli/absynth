"""Shared helpers of the reproduction scripts: output folder, description of the
environment, quiet execution of a chain, and workers in fresh processes."""

from __future__ import annotations

import contextlib
import datetime as _dt
import io
import json
import os
import platform
import statistics
import subprocess
import sys
import time
from importlib import metadata
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES = ROOT / "examples" / "yaml"
RESULTS = ROOT / "repro" / "results"


# ---------------------------------------------------------------------------
# Output folder
# ---------------------------------------------------------------------------

def results_dir(out: Optional[str]) -> Path:
    """The folder for this run's outputs: ``out`` if given, otherwise
    ``repro/results/<today>``. Created if missing."""
    path = Path(out) if out else RESULTS / _dt.date.today().isoformat()
    path.mkdir(parents=True, exist_ok=True)
    return path


def write_json(path: Path, data: Any) -> None:
    path.write_text(json.dumps(data, indent=2, sort_keys=False) + "\n", encoding="utf-8")


def write_csv(path: Path, rows: List[Dict[str, Any]]) -> None:
    import csv
    if not rows:
        path.write_text("", encoding="utf-8")
        return
    with open(path, "w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


# ---------------------------------------------------------------------------
# Environment
# ---------------------------------------------------------------------------

def _read(path: str) -> str:
    try:
        return Path(path).read_text(encoding="utf-8", errors="replace")
    except OSError:
        return ""


def _cpu_model() -> str:
    for line in _read("/proc/cpuinfo").splitlines():
        if line.startswith("model name"):
            return line.split(":", 1)[1].strip()
    if sys.platform == "win32":
        try:
            import winreg
            key = winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE,
                                 r"HARDWARE\DESCRIPTION\System\CentralProcessor\0")
            return winreg.QueryValueEx(key, "ProcessorNameString")[0].strip()
        except OSError:
            pass
    if sys.platform == "darwin":
        try:
            return subprocess.run(["sysctl", "-n", "machdep.cpu.brand_string"],
                                  capture_output=True, text=True).stdout.strip()
        except OSError:
            pass
    return platform.processor() or platform.machine()


def _memory_gib() -> Optional[float]:
    for line in _read("/proc/meminfo").splitlines():
        if line.startswith("MemTotal:"):
            return round(int(line.split()[1]) / 1024 ** 2, 1)
    if sys.platform == "win32":
        import ctypes

        class MemoryStatus(ctypes.Structure):
            _fields_ = [("dwLength", ctypes.c_ulong), ("dwMemoryLoad", ctypes.c_ulong),
                        ("ullTotalPhys", ctypes.c_ulonglong),
                        ("ullAvailPhys", ctypes.c_ulonglong),
                        ("ullTotalPageFile", ctypes.c_ulonglong),
                        ("ullAvailPageFile", ctypes.c_ulonglong),
                        ("ullTotalVirtual", ctypes.c_ulonglong),
                        ("ullAvailVirtual", ctypes.c_ulonglong),
                        ("ullAvailExtendedVirtual", ctypes.c_ulonglong)]

        status = MemoryStatus()
        status.dwLength = ctypes.sizeof(MemoryStatus)
        if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
            return round(status.ullTotalPhys / 1024 ** 3, 1)
    return None


def _virtualization() -> Optional[str]:
    version = _read("/proc/version").lower()
    if "microsoft" in version or "wsl" in version:
        return "WSL (Windows Subsystem for Linux)"
    return None


def _git(path: Path) -> Dict[str, Any]:
    def run(*args):
        return subprocess.run(["git", "-C", str(path), *args],
                              capture_output=True, text=True).stdout.strip()
    try:
        commit = run("rev-parse", "HEAD")
    except OSError:
        return {}
    if not commit:
        return {}
    return {
        "commit": commit,
        "describe": run("describe", "--tags", "--always", "--dirty"),
        "dirty": bool(run("status", "--porcelain", "--untracked-files=no")),
    }


def _package(name: str) -> Dict[str, Any]:
    module = __import__(name)
    info: Dict[str, Any] = {"version": getattr(module, "__version__", None),
                            "location": str(Path(module.__file__).resolve().parent)}
    info.update(_git(Path(module.__file__).resolve().parent))
    return info


def environment() -> Dict[str, Any]:
    """CPU, OS, Python, Z3, sitkit/absynth versions and every installed
    distribution (the equivalent of ``pip freeze``)."""
    import z3
    return {
        "date": _dt.datetime.now(_dt.timezone.utc).isoformat(timespec="seconds"),
        "cpu": _cpu_model(),
        "logical_cpus": os.cpu_count(),
        "memory_gib": _memory_gib(),
        "os": platform.platform(),
        "virtualization": _virtualization(),
        "python": sys.version,
        "python_executable": sys.executable,
        "z3": z3.get_version_string(),
        "sitkit": _package("sitkit"),
        "absynth": _package("absynth"),
        "distributions": sorted(
            f"{d.metadata['Name']}=={d.version}" for d in metadata.distributions()),
    }


def write_environment(out_dir: Path) -> Dict[str, Any]:
    env = environment()
    write_json(out_dir / "environment.json", env)
    return env


# ---------------------------------------------------------------------------
# Running a chain
# ---------------------------------------------------------------------------

def run_steps(theory, steps, base_dir, simplify: bool):
    """Run ``steps`` from ``theory`` as ``absynth run`` does, with its output
    captured. Returns ``(final_theory, step_reports, seconds, output)``.

    The time covers the steps only: for each, parsing its mapping, the operation
    with its SMT checks, the reports ``absynth run`` prints (one-step
    Markovianity check, parameter independence, completeness when asked) and the
    validation of the result. It excludes interpreter start-up, imports, and
    loading the chain file and the base theory."""
    from absynth.cli import run_step

    state: dict = {}
    results = []
    buffer = io.StringIO()
    current = theory
    with contextlib.redirect_stdout(buffer):
        t0 = time.perf_counter()
        for step in steps:
            current = run_step(current, step, base_dir, False, state, simplify=simplify)
            results.append((step.get("op"), current))
        seconds = time.perf_counter() - t0
    reports = [{"op": op, "name": th.name, "valid": not th.validate()}
               for op, th in results]
    return current, reports, seconds, buffer.getvalue()


def run_chain_file(path: Path, simplify: bool):
    """Load a chain file and run it (see :func:`run_steps`)."""
    from absynth.cli import load_chain
    theory, steps, base_dir = load_chain(path)
    return run_steps(theory, steps, base_dir, simplify)


# ---------------------------------------------------------------------------
# Workers in fresh processes
# ---------------------------------------------------------------------------

def run_worker(module: str, args: Sequence[str], timeout: Optional[float] = None):
    """Run ``python -m module --worker args...`` in a fresh process (Z3 keeps a
    global context, so every measurement starts from a clean interpreter).

    Returns the JSON object the worker prints on its last line of output, or
    ``None`` if it did not finish within ``timeout`` seconds."""
    cmd = [sys.executable, "-m", module, "--worker", *args]
    try:
        proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True,
                              timeout=timeout)
    except subprocess.TimeoutExpired:
        return None
    if proc.returncode != 0:
        raise RuntimeError(f"worker failed: {' '.join(cmd)}\n{proc.stderr}")
    return json.loads(proc.stdout.strip().splitlines()[-1])


def emit(data: Dict[str, Any]) -> None:
    """Print the worker's result as the last line of its output."""
    print(json.dumps(data))


def median(values: Sequence[float]) -> float:
    return statistics.median(values)
