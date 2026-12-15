#!/usr/bin/env python3
"""Fetch the exact transitive OAI.* import closure needed by JSP-001049.

Pins openai/math at commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
fetches all required modules into ./oai_lean/, records the sorted list
in scripts/openai_modules.txt, and audits for non-OAI/non-Mathlib imports.
"""
import concurrent.futures as cf
import os
import re
import sys
import urllib.request
from collections import deque

COMMIT = "0a7d702ba75db81ba09de7600adeefcd637588c1"
BASE = f"https://raw.githubusercontent.com/openai/math/{COMMIT}/lean/"
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "oai_lean")
MODLIST = os.path.join(ROOT, "scripts", "openai_modules.txt")

ROOT_MODULES = [
    "OAI.NumberTheory.EffectiveVojta.SolverTheorems",
    "OAI.NumberTheory.EffectiveVojta.HomogeneousExceptionalEquation",
    "OAI.NumberTheory.EffectiveVojta.ProjectiveSetup",
    "OAI.NumberTheory.EffectiveVojta.NumberFieldHeights",
    "OAI.NumberTheory.EffectiveVojta.GeneratingSectionTuples",
    "OAI.NumberTheory.Vojta.FixedRank.Comparison",
    "OAI.NumberTheory.Vojta.Comparison.Numerical",
]

IMPORT_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)",
    re.MULTILINE,
)

ALLOWED_PREFIXES = ("OAI.", "Mathlib", "Init", "Std", "Lean", "Batteries", "Qq", "Aesop", "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient")


def strip_comments(text: str) -> str:
    # Remove block comments /- ... -/ (nested) and line comments -- ...
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i:i+2] == "/-":
            depth = 1
            i += 2
        elif depth > 0 and text[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0 and text[i:i+2] == "--":
            j = text.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def fetch_module(module: str):
    rel = module.replace(".", "/") + ".lean"
    dest = os.path.join(OUT, rel)
    if os.path.exists(dest) and os.path.getsize(dest) > 0:
        with open(dest, "r", encoding="utf-8", errors="replace") as f:
            return module, f.read(), True
    os.makedirs(os.path.dirname(dest), exist_ok=True)
    last = None
    for attempt in range(4):
        try:
            with urllib.request.urlopen(BASE + rel, timeout=90) as r:
                data = r.read()
            with open(dest, "wb") as f:
                f.write(data)
            return module, data.decode("utf-8", errors="replace"), False
        except Exception as e:
            last = e
    raise RuntimeError(f"failed to fetch {module}: {last}")


def main() -> int:
    seen = set(ROOT_MODULES)
    queue = deque(ROOT_MODULES)
    fetched = {}
    external_imports = []
    cached_count = 0

    with cf.ThreadPoolExecutor(max_workers=24) as ex:
        while queue:
            batch = []
            while queue:
                batch.append(queue.popleft())
            results = list(ex.map(fetch_module, batch))
            for mod, text, was_cached in results:
                if was_cached:
                    cached_count += 1
                fetched[mod] = True
                clean = strip_comments(text)
                for m in IMPORT_RE.finditer(clean):
                    imp = m.group(1)
                    if imp.startswith("OAI.") or imp == "OAI":
                        if imp not in seen:
                            seen.add(imp)
                            queue.append(imp)
                    elif not any(imp == p or imp.startswith(p + ".") or (p.endswith(".") and imp.startswith(p)) for p in ALLOWED_PREFIXES):
                        external_imports.append((mod, imp))
            print(f"  progress: fetched={len(fetched)} queued={len(queue)} cached={cached_count}", flush=True)

    mods = sorted(seen)
    os.makedirs(os.path.dirname(MODLIST), exist_ok=True)
    with open(MODLIST, "w", encoding="utf-8") as f:
        for m in mods:
            f.write(m + "\n")

    print(f"DONE: {len(mods)} OAI modules written to {MODLIST} (commit {COMMIT[:12]})")
    if external_imports:
        print(f"WARNING: {len(external_imports)} non-OAI/non-Mathlib imports detected:")
        for mod, imp in external_imports[:50]:
            print(f"  {mod} -> {imp}")
        return 2
    print("OK: 0 non-OAI/non-Mathlib imports.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
