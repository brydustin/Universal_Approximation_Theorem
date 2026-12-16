#!/bin/bash
# Build the session Sigmoid_Universal_Approximation_Hermitian (directory hermitian/).
#
#   tools/build_hermitian.sh AFP_THYS HFC_DIR [ISABELLE]
#
# AFP_THYS  the "thys" directory of the Archive of Formal Proofs
# HFC_DIR   the directory of the entry Hermitian_Functional_Calculus (in the AFP since
#           24 October 2026, so AFP_THYS/Hermitian_Functional_Calculus in a newer snapshot)
# ISABELLE  the isabelle executable (default: isabelle)
#
# The AFP contains an older entry whose session is also called
# Sigmoid_Universal_Approximation, so AFP_THYS cannot be passed to Isabelle as a whole.
# The entries that Hermitian_Functional_Calculus needs are therefore listed one by one
# (computed for the AFP snapshot of 29 October 2026).
set -e
AFP="$1"; HFC="$2"; ISA="${3:-isabelle}"
if [ -z "$AFP" ] || [ -z "$HFC" ]; then
  echo "usage: $0 AFP_THYS HFC_DIR [ISABELLE]" >&2; exit 2
fi
HERE="$(cd "$(dirname "$0")/.." && pwd)"
ENTRIES="Abstract-Rewriting Automatic_Refinement Binomial-Heaps CAVA_Automata Cauchy Collections Containers Datatype_Order_Generator Deep_Learning Deriving Finger-Trees Gauss_Jordan Isabelle_Marries_Dirac Jordan_Normal_Form Matrix Matrix_Tensor Native_Word Open_Induction Partial_Function_MR Polynomial_Factorization Polynomial_Interpolation Polynomials QHLProver Rank_Nullity_Theorem Refine_Monadic Regular-Sets Show Smooth_Manifolds Sqrt_Babylonian Trie VectorSpace Well_Quasi_Orders Word_Lib"
D=()
for e in $ENTRIES; do D+=(-d "$AFP/$e"); done
exec "$ISA" build -v "${D[@]}" -d "$HFC" -d "$HERE" -d "$HERE/hermitian" \
  Sigmoid_Universal_Approximation_Hermitian
