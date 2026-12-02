#!/usr/bin/env python3
"""Read module names and imports for the BGW import checker."""

from __future__ import annotations

from pathlib import Path
import re

IMPORT_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?"
    r"(?P<module>[A-Za-z_][A-Za-z0-9_'.]*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)"
)


def module_name(path: Path, root: Path) -> str:
    return ".".join(path.relative_to(root).with_suffix("").parts)


def strip_comments(text: str) -> str:
    """Blank Lean line and nested block comments, preserving lines and strings."""
    out: list[str] = []
    depth = 0
    in_string = False
    escaped = False
    i = 0
    while i < len(text):
        pair = text[i:i + 2]
        char = text[i]
        if depth:
            if pair == "/-":
                depth += 1
                out.extend("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if char == "\n" else " ")
                i += 1
        elif in_string:
            out.append(char)
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                in_string = False
            i += 1
        elif pair == "/-":
            depth = 1
            out.extend("  ")
            i += 2
        elif pair == "--":
            while i < len(text) and text[i] != "\n":
                out.append(" ")
                i += 1
        else:
            out.append(char)
            if char == '"':
                in_string = True
            i += 1
    return "".join(out)


def imports_in_text(text: str) -> list[str]:
    imports: list[str] = []
    for line in strip_comments(text).splitlines():
        match = IMPORT_RE.match(line)
        if match:
            imports.append(match.group("module"))
    return imports


def imports_in_file(path: Path) -> list[str]:
    return imports_in_text(path.read_text(encoding="utf-8"))
