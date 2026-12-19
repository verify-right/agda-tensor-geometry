# Numerical checks cited from the Agda sources

Each script is referenced by a module header or by `docs/THEOREM-INDEX.md`. They are evidence for hypotheses and for
refutations, not part of the build: nothing here is needed to check the library.

Run with Python 3, no third-party packages except where noted:

| script | what it reports | cited by |
|---|---|---|
| `check_arrangement_exactness.py` | dim H⁻¹ of the additive arrangement complex over 𝔽₂: 0 for two subgroups, 1 for three lines in a plane | `Algebra.NestedArrangement`, `Algebra.ChainArrangement` |
| `check_tor_layer.py` | Tor lengths of cyclic chains by brute-force group computation, against the Smith-form formula | `Arithmetic.TorLayer`, `Arithmetic.TorLayerExample` |
| `check_kunneth_tor.py` | tensor and Tor lengths from Smith normal forms against enumerated kernels | `Arithmetic.KunnethLayer`, `Arithmetic.KunnethLayerExample` |
| `check_defect_tor.py` | refutes "defect correction = Tor length": the correction was 0 in 393 of 400 random trials while the double-min sum was positive in 132 | `ATG-ROADMAP-HOMOLOGICAL.md` (plan directory) |

`../experiments/` holds the older scripts cited from the arrangement and QEC modules;
`experiments/distributive_check.py` imports `arrangement_homology` from the same directory, so run it from there
(`cd experiments && python3 distributive_check.py`), and `experiments/qec/bh_counterexample.py` needs NumPy.
