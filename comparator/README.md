# Comparing the statements

`Challenge.lean` states the 29 theorems of `lean/OrdinaryBaseChange/Paper/Statements.lean` with their proofs left open. `comparator.json` lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` builds both sides in a sandbox and checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms.

## How to run

1. Make a new folder. Copy into it `OrdinaryBaseChange.lean`, `OrdinaryBaseChange/`, `lean-toolchain` and `lake-manifest.json` from `lean/`, and `Challenge.lean`, `comparator.json` and `lakefile.toml` from this folder.
2. In that folder run

       lake comparator --config=comparator.json
       lake comparator --config=comparator.json --paranoid

   Each run ends with `Your solution is okay!`. The `--paranoid` run also checks the export with further kernels.

## NanoDa

With `"enable_nanoda": true`, `lake comparator` runs the NanoDa kernel that it finds as `nanoda_bin` on your `PATH`; the `--paranoid` run also uses the NanoDa bundled with the comparator. To name a NanoDa binary explicitly (for example NanoDa 0.4.32), copy `comparator.json` to `comparator-nanoda.json`, replace the line `"enable_nanoda": true` by

    "external_kernels": {"nanoda": ["/absolute/path/to/nanoda-0.4.32"]}

with the path to that binary, and run the two commands above with `--config=comparator-nanoda.json`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
