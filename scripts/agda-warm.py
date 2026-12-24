#!/usr/bin/env python3
"""Copy checked interfaces from one working tree of a library to another.
usage: agda-warm.py TARGET SOURCE [--dry-run]

An interface is copied when the module and everything it imports inside the library have the same source text in both
trees, and TARGET has no interface or an older one than the module's source. Agda still validates every interface it
reads, so a wrong copy costs time but cannot make a false module pass."""
import os, re, shutil, sys
from pathlib import Path

target, source = (Path(p).resolve() for p in sys.argv[1:3])
dry = "--dry-run" in sys.argv
IMPORT = re.compile(r"^\s*(?:open\s+)?import\s+([^\s;(){}]+)", re.M)


def build(tree):
    """The interface folder of the newest Agda version that this tree uses."""
    versions = [d for d in (tree / "_build").glob("*/agda") if d.is_dir()]
    return max(versions, key=lambda d: [int(n) for n in re.findall(r"\d+", d.parent.name)], default=None)


root = build(source)
if root is None or target == source:
    sys.exit("agda-warm: no interfaces to copy")
out = target / root.relative_to(source)
modules = {".".join(f.relative_to(target / "src").with_suffix("").parts): f.relative_to(target)
           for f in (target / "src").rglob("*.agda")}
same, active = {}, set()


def equal(name):
    """Do module NAME and its imports in the library have the same text in both trees?"""
    if name not in modules:
        return True                                            # another library; both trees share it
    if name not in same:
        same[name] = False                                     # an import cycle counts as different
        f = modules[name]
        text = (target / f).read_bytes()
        other = source / f
        same[name] = other.exists() and other.read_bytes() == text and all(
            [equal(m) for m in IMPORT.findall(text.decode(errors="replace"))])
    return same[name]


sys.setrecursionlimit(10000)
copied = kept = missing = different = 0
for name, f in modules.items():
    if not equal(name):
        different += 1
        continue
    old, new = (root / f).with_suffix(".agdai"), (out / f).with_suffix(".agdai")
    if not old.exists() or old.stat().st_mtime < (source / f).stat().st_mtime:
        missing += 1
    elif new.exists() and new.read_bytes() == old.read_bytes():
        kept += 1
    else:
        copied += 1
        if not dry:
            new.parent.mkdir(parents=True, exist_ok=True)
            tmp = new.with_suffix(f".tmp{os.getpid()}")
            shutil.copy2(old, tmp)
            os.replace(tmp, new)
print(f"agda-warm: {copied} interfaces {'to copy' if dry else 'copied'}, {kept} already equal, "
      f"{different} modules differ from {source.name}, {missing} not checked there")
