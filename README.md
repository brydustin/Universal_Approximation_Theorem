# Constructive approximation by sigmoidal functions in Isabelle/HOL

An Isabelle/HOL mechanization of D. Costarelli and R. Spigler, *Constructive
approximation by superposition of sigmoidal functions*, Analysis in Theory and
Applications 29(2), 2013. It accompanies the paper *Mechanizing Constructive Sigmoidal
Approximation in Isabelle/HOL* by D. Bryant, J. Woodcock, and S. Foster.

The current development is on the branch `costarelli-spigler-formalization`.

## Sessions

| Session | Directory | Contents |
|---|---|---|
| `Mollifiers_Lp` | `Mollifiers_Lp/` | L^p inequalities, density of continuous functions in L^p, mollifiers |
| `Sigmoid_Universal_Approximation` | `.` | the approximation theorems; capstone `Sigmoid_Universal_Approximation.thy` |
| `Sigmoid_Universal_Approximation_Audit` | `audit/` | checks every stored fact for oracles, hidden hypotheses, free variables, and non-definitional axioms |
| `Sigmoid_Universal_Approximation_Hermitian` | `hermitian/` | Theorem 2.1 of the source for functions of a Hermitian matrix |

## Building

Isabelle2026 and the AFP entry `Smooth_Manifolds`. The AFP entry
`Sigmoid_Universal_Approximation` holds an earlier, univariate version of this work under
the same session name, so pass only the AFP entries needed, not the whole AFP directory.

    isabelle build -v -d AFP/thys/Smooth_Manifolds -d . -d audit Sigmoid_Universal_Approximation_Audit

The extension session also needs the AFP entry `Hermitian_Functional_Calculus` and its
dependencies:

    tools/build_hermitian.sh AFP/thys HFC_DIR

## Earlier material

Lemmas that no stated result uses were removed in commit `dfed164`; the tag
`before-pruning` marks the last commit that contains them.
