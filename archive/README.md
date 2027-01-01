# Earlier calculations

The paper and the tests used for it are in [manuscript](../manuscript/), [numerics](../numerics/) and [proofs](../proofs/). This directory preserves additional research code. It includes exploratory calculations and tests of earlier conjectures, some of which were superseded.

| Directory | Subject |
| --- | --- |
| [lean](lean/) | Additional Lean developments on pressure bounds, moment problems and response |
| [critical](critical/), [winding](winding/) and [unified](unified/) | Finite systems, critical scaling, boundary conditions and spectral calculations |
| [research](research/) | Pressure and high-field series, masking, moment baselines and anisotropy |
| [research/loops](research/loops/), [research/frontier](research/frontier/) and [research/closure](research/closure/) | Loop expansions, partial sums and attempts at exact resummation |
| [research/push](research/push/) and [research/field](research/field/) | Twists, finite sections, numerical checks and earlier transfer calculations |
| [Opus](Opus/) and [Anti Gravity](Anti%20Gravity/) | Additional test programs from AI-assisted reviews |

## Reconstruct the historical paths

The archived sources share some dependencies with the current proof development. From the top level run `make history` to assemble the original relative paths in `build/history/`. The 68 additional Lean files in this archive are outside the 652-module verification count. Historical programs can require their own packages, working directory and inputs. Earlier editorial documents, private review text, intermediate builds and caches are omitted. In particular, checks against obsolete manuscript bundles require those historical inputs.

## Optional data for the older series calculations

Several historical scripts read a [34-row coefficient table](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4/data/b_nk_n1_to_34.csv) from an external repository. The table and the external Lean project are omitted. The current preprint calculations and formal replay run without them.

If reproducing those older tests, place the table in `build/history/references/ising-lean/data/b_nk_n1_to_34.csv`. The older revision test also looks for `build/history/research/field/revision/tests/coefficients.csv`. The expected SHA-256 digest is `0d96202bbdc5ed90d2a3b55c3bda7b519380f7eed95b51a73ca820c3696310e5`.
