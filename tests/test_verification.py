"""Regression: a receipt must not attribute old checks to changed source bytes."""

import unittest

from verify import require_same_manifest


class SourceManifestTest(unittest.TestCase):
    def test_stable_sources(self):
        require_same_manifest({"a.lean": "old"}, {"a.lean": "old"})

    def test_changed_added_and_deleted_sources(self):
        for after in ({"a.lean": "new"}, {"a.lean": "old", "b.lean": "added"}, {}):
            with self.subTest(after=after), self.assertRaises(RuntimeError):
                require_same_manifest({"a.lean": "old"}, after)


if __name__ == "__main__":
    unittest.main()
