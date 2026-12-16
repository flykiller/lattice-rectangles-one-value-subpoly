# Counting Lattice Rectangles in n^(o(1)) Bit Operations

Lean 4 formalization of the algorithm for counting rectangles on an $n \times n$ grid of points. Each set of four vertices counts once. The count includes squares and tilted rectangles.

## Build

Install Elan and Git. From the directory containing `lakefile.toml`, run

```sh
lake exe cache get
lake build
```

The first command downloads the Mathlib cache. The second checks all 191 Lean files. The project pins Lean 4.36.0 in `lean-toolchain` and the dependency revisions in `lake-manifest.json`.

## Main theorems

The main declarations are in the namespace `Rectangles.Grid.Binary`.

| Declaration | Statement |
| --- | --- |
| [`answer_exact`](lean/OneValue.lean) | For every positive integer $n$, the algorithm returns the cardinality of the geometric set of rectangles. |
| [`one_value`](lean/OneValue.lean) | The cost recurrence gives subpolynomial time. |
| [`operations_le`](lean/BitWork.lean) | The recurrence bounds the detailed operation count. |
| [`bit_work`](lean/BitWork.lean) | The detailed count satisfies the time bound with leading coefficient $9\sqrt{6}/2$. |
| [`space_bound`](lean/BitWork.lean) | The same asymptotic bound applies to storage charged to work. |

The correctness proof in `answer_exact` is unconditional for $n>0$. The asymptotic results take three mathematical inputs as explicit hypotheses. These are the [partition estimate](lean/BinaryHardy.lean), [fixed-motif conversion](lean/BinaryMotif.lean) and [rational matrix rank bound](lean/BinaryBlockExistence.lean). Appendix H of the paper maps the declarations to the proofs.

## Optional kernel check

To recheck the two main modules, run `lake env leanchecker OneValue BitWork`.
