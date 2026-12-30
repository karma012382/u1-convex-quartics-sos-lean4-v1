# Sums of squares for convex quartics with circle symmetry

Kangsu Kim · KΛRMA Research · ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151) · [KARMA082@proton.me](mailto:KARMA082@proton.me)

Version 1.0.0 | 29 December 2026

Read the [paper](MANUSCRIPT.pdf) or its [Markdown edition](MANUSCRIPT.md). The [TeX source](MANUSCRIPT.tex) contains the complete paper, including its disclosure and references.

Every convex circle-invariant quartic in complex dimension at most four is a real sum of squares (Corollary 1).

Theorem 1 gives real sums of squares for negative index at most two in every finite complex dimension. Theorem 2 gives squares of Hermitian quadratics for negative index at most three in complex dimension five. Theorem 3 concerns the irreducible symmetric powers of the defining representation in dimensions five through seven and concludes real SOS. The paper distinguishes these conclusions from bounds on particular Gram representations.

## Reproduce the calculations

Use Python 3.11 or later with its standard library, from this directory.

```sh
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
```

The first run should print `FloatOps=0 AstDiv=0 BAD=0` and exit with status 0. The second should print `rejected=4` and return status 1. It corrupts inputs in memory. Status 2 indicates an unexpected result or a failed run. Check the manifest separately with `sha256sum -c SHA256SUMS.txt` on systems with GNU coreutils.

| File | What it checks |
| --- | --- |
| [axis.py](checks/axis.py) | Row and factor identities, the block example and the independent 774-leaf bound |
| [moment.py](checks/moment.py) | Simplex covers for dimensions five, six and seven, radial and eigenvector bounds, and representation cones |
| [blocks.py](checks/blocks.py) | Split forms, balanced shift, scalar optimum at the extremizer, skew matrices, the [integer matrix](symmetric6.txt) and its partial transpose |
| [cycle.py](checks/cycle.py) | Zonal and real sphere calculations, cyclic states, the Hessian identity, fixed-phase tests and three-mode inequalities |

The calculations include finite examples alongside exhaustive certificate checks. The paper supplies the analytic arguments.

## Lean

Use Lean 4.35.0 with an existing Mathlib v4.35.0 installation at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [source directory](lean/) includes both dependencies used by the balanced shift module. From the root of an already built Mathlib project, pass the path to this package to Lake's environment. For example, with this directory as the current directory and the Mathlib project in the environment variable `MATHLIB`, run

```sh
lake -d "$MATHLIB" env python -I -B -X utf8 "$PWD/replay_lean.py"
```

The runner uses a temporary directory, builds in dependency order and runs leanchecker on each module. Add `--nanoda` when leanexport and nanoda_bin are on PATH. The runner exports the declarations named by the axiom queries and uses an empty axiom list for Arithmetic and AxisNumbers. All other modules permit only `propext`, `Classical.choice` and `Quot.sound`. The arithmetic modules are Arithmetic, AxisNumbers and Shield. Appendix B specifies the assumptions and the scope of formal verification.

## Typesetting

Use pdfLaTeX with Latin Modern, AMS packages, microtype, upquote, geometry, graphicx, xcolor, booktabs, fancyhdr and hyperref. Run `pdflatex -no-shell-escape -halt-on-error MANUSCRIPT.tex` twice in a working copy for bookmarks. A further pass checks byte stability on the same installation. The manifest describes the distributed files.

