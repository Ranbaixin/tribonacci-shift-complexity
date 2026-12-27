"""Input boundary and deterministic encodings for the finite checks."""

from hashlib import sha256
from pathlib import Path
import json

SOURCE_BYTES = 62059
SOURCE_SHA256 = "d328facd597b54b810f1355b72fbb33d85945ed67f55eef54c03c73677e13f8e"


class CheckError(ValueError):
    """A finite comparison or input check failed."""


def require(condition, message):
    if not condition:
        raise CheckError(message)


def check_source(data):
    require(len(data) == SOURCE_BYTES, "wrong TeX byte count")
    require(sha256(data).hexdigest() == SOURCE_SHA256, "wrong TeX SHA-256")
    return data.decode("utf-8")


def read_source(arguments):
    require(len(arguments) == 2, "supply the path to the unmodified v3 TeX source")
    path = Path(arguments[1])
    require(path.is_file(), "expected one regular TeX file")
    with path.open("rb") as source:
        return check_source(source.read(SOURCE_BYTES + 1))


def digest(values):
    """Hash arrays in their indicated order, without whitespace or a final LF."""
    data = json.dumps(values, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return sha256(data.encode("ascii")).hexdigest()


def classes(items):
    """Use dense class names assigned in order of first appearance."""
    seen = {}
    return tuple(seen.setdefault(item, len(seen)) for item in items)
