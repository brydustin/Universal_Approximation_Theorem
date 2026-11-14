# Paper correspondence (updated 2026-11-14)

Reference: D. Costarelli and R. Spigler, *Constructive Approximation by Superposition of Sigmoidal Functions*, Analysis in Theory and Applications 29(2), 169–196 (2013), [publisher record](https://www.global-sci.com/index.php/ata/article/view/7982), DOI 10.4208/ata.2013.v29.n2.8. Printed page numbers are used below.

The original findings are preserved in [the audit snapshot](PAPER_AUDIT_2026-09-05.md). The current work list is [PAPER_FIXES_TODO.md](PAPER_FIXES_TODO.md). This document supersedes historical whole-paper completion claims, not the historical verification results.

## Current statement correspondence

| Paper | Current Isabelle result or definition | Correspondence and qualifications |
|---|---|---|
| Definition 2.1 | sigmoidal | The two limits only. Boundedness is the separate predicate bounded_function, matching the paper's "boundedness, continuity and/or monotonicity may be prescribed in addition"; continuity and monotonicity are never imposed. |
| Lemma 2.1 | saturated; sigmoidal_saturated | Stated without nodes, for the difference t = x - x_k: the predicate saturated sigma w h tau says that sigma (w t) is within tau of 1 for t >= h and of 0 for t <= -h, and a sigmoidal function is saturated for every slope beyond a threshold. Non-strict inequalities. |
| Lemma 5.1 | sigmoidal_uniform_approximation_dist | The radial companion of Lemma 2.1, generalized from R^2 to an arbitrary real normed vector space. Derived from sigmoidal_saturated. |
| Equation (2.2) | G_network | The endpoint-coefficient univariate network. The list has the exterior node at index 0, so paper indices are shifted by one. |
| Theorem 2.1 | sigmoidal_approximation_all_weights; sigmoidal_uniform_approximation_sup_all_weights; sigmoidal_approximation_theorem; sigmoidal_uniform_approximation_sup | Continuous targets, for every slope beyond a threshold (the remark after the theorem in the source). All four are consequences of the error bound G_network_error_bound. The estimate with the parameters of the source's proof, sigmoidal_approximation_fixed_parameters, is an instance of that bound and is used by the prescribed-weight corollaries. |
| Theorem 3.1 | sigmoidal_Lp_approximation_theorem | Continuous targets and the ordinary extended-real Lp error; Borel-measurable activation is explicit. |
| Equations (3.1)-(3.4); radial extension after Theorem 5.4 | zero_extension, mollifier_bump, mollifier, mollified_target | Exact exponential bump, dimension-dependent normalization, support radius 1/k, and the convolution of the original completed-Lebesgue zero extension. |
| Theorem 3.2 | mollifier_approximation; sigmoidal_Lp_approximation_lebesgue | The explicit integral-coefficient network approximates every Lebesgue Lp target. No global Borel, boundedness, or continuity assumption on the target. The existential Lebesgue form is derived from the constructive one by instantiating the mollifier index. |
| Equations (4.2), (4.3), estimate (4.4) | forward_diff, Gj_network, forward_diff_consistency, forward_diff_node_error | Finite differences of target samples, not derivatives of the activation. Estimate (4.4), which the source cites as well known, is proved with the constant j sup abs f^(j+1). |
| Theorem 4.1 | forward_diff_simultaneous_approximation; forward_diff_simultaneous_approximation_sup | One N and weight work for derivative orders 1 through n. Derived from the rate of Theorem 4.2 (derivative_networks_rate). The second gives the printed strict supremum conclusion. |
| Theorem 4.2 | forward_diff_paper_rate; forward_diff_rate_saturated; forward_diff_rate_pointwise | The printed bound, for every positive constant that satisfies (4.4) at the nodes and every N > j (the source assumes N > j+3). The second form holds for every slope whose saturation tolerance at distance h is 1/N. Both follow from Gj_network_error_bound, which is the estimate of the source's proof without its case distinction. |
| Equation (5.1) | multivariate_network, sample_point, grid_point, sigma_anchor | Function coefficients now sample endpoints. Positive-height radial centers remain midpoints; the boundary radial center is exterior. These roles are no longer conflated. |
| Theorem 5.1 | multivariate_uniform_approximation_sup; translated_multivariate_uniform_approximation | Strict supremum approximation. The translation wrapper allows a separate coordinate origin in each equal-length interval, including the paper's square [a,b] × [c,d]. |
| Theorem 5.2 | multivariate_holder_rate_sup; holder_rate_printed_bound; holder_rate_printed_bound_unit_range; paper_5_2_counterexample; paper_5_2_counterexample_general; paper_5_2_counterexample_continuous | The rate in every dimension with the constant L (b-a)^alpha (d^(alpha/2) + sup abs sigma) plus an arbitrary c > 0. The printed bound holds for d = 2 when sup abs sigma <= 2^(alpha/2), in particular for activations with values in [0,1], and fails in general, also for a continuous activation. See below. |
| Theorem 5.3 | multivariate_sigmoidal_Lp_approximation_theorem; translated_multivariate_Lp_approximation | Corrected endpoint operator on [a,b]^d; Borel-measurable activation. The translated-domain wrapper carries it to independently translated equal-length coordinate intervals. |
| Theorem 5.4 | multivariate_mollifier_approximation; multivariate_sigmoidal_Lp_approximation_lebesgue; translated_mollifier_approximation | Corrected endpoint operator, the exact radial mollifier and integral coefficients, and arbitrary Lebesgue Lp targets on [a,b]^d and on translated cubes. The existential Lebesgue form is derived from the constructive one. |
| Corollary 6.1 | logistic_paper_joint_approximation | The prescribed logistic weight, arbitrary positive slack, one N > n+3, the function and all derivatives 1..n, strict supremum errors. |
| Corollary 6.2 | gompertz_paper_joint_approximation | The printed Gompertz weight, including both absolute-value bars, arbitrary positive slack, and the same joint conclusion. |
| Other Section 6 examples | Logistic, Gompertz, Heaviside and related function lemmas | Unnumbered supporting properties and supplementary identities are labelled as such, not assigned invented paper theorem numbers. |
| Remark 5.2 | multivariate_network, and every Section 5 theorem, at the two choices of r0 | The distinguished difference coordinate r0 is a parameter throughout. The paper's (5.1) and the transposed (5.3) of Remark 5.2 are the two instances at CARD('n) = 2; no separate development. |
| RBF commentary before Theorem 5.1, and Remark 5.1 | multivariate_network; sigmoidal_uniform_approximation_dist | Informal in the paper, so not labelled on any result. The activation is applied to a signed distance from a center, never to an affine functional, which is the structural reason Lemma 5.1 replaces Lemma 2.1. Recorded in the theory header. |
| Remarks 4.1 and 5.1 | not formalized | Prose commentary. Remark 4.1 explains why differentiating G_N f is the wrong route, which is why Theorem 4.1 uses forward differences of f instead. |
| Equation (7.1); Example 7.1 | example_f, example_f', example_71_joint_approximation, example_71_explicit_parameters, example_71_explicit_network | The target and the derivative printed on p.192, which is proved to be its derivative. Corollary 6.1 is instantiated at it. With the proved bounds abs f' <= 21/4 and abs (f (-5)) <= 23/8 the explicit logistic theorem gives N and w for every accuracy, for instance N = 934 for 1/4. |
| Equation (7.2); Example 7.2 | example_g, example_g_Lp_integrable, example_72_mollifier_approximation | The target and the constructive Theorem 3.2 instantiated at it, that is, the network with mollifier-integral coefficients that the paper plots. |
| Example 7.3 | example_h, example_h_continuous, example_73_uniform_approximation | The bivariate target on the square, continuous everywhere, with Theorem 5.1 instantiated at it for either choice of the distinguished coordinate. |
| Section 7 figures and reported errors | Not formalized | Figures 4-12 are plots, and the relative errors (approximately 1.08e-1, 5.88e-2, 7.27e-2, 9.40e-2) and sup-norm estimates are numerical measurements stated with an approximation sign. Nothing claims them, nor the comparative remarks about them. |

## Theorem 5.2: where the printed bound holds and where it fails

The proof on p. 185 bounds the active term by 2^(alpha/2) h^alpha sup|sigma|, where the factor L is missing. The valid local estimate, proved as multivariate_H2_holder_bound in every dimension d, is

    L h^alpha (d^(alpha/2) + sup|sigma|).

Three results follow.

- multivariate_holder_rate_sup: for every N and every c > 0 there is a weight threshold beyond which the supremum error is below [c + L (b-a)^alpha (d^(alpha/2) + sup|sigma|)] / N^alpha.
- holder_rate_printed_bound: for d = 2 and sup|sigma| <= 2^(alpha/2), the bound printed in the paper holds. holder_rate_printed_bound_unit_range is the case of an activation with values in [0,1], which covers the logistic, Gompertz, and Heaviside functions.
- paper_5_2_counterexample_general and paper_5_2_counterexample_continuous: the same failure for every nonnegative activation with value 10 at zero, in particular for the continuous function tent_activation. All coefficients of the operator are nonnegative for this target, so the network value at the centre is at least (10/3) sigma(0).
- paper_5_2_counterexample (in [Theorem_5_2_Counterexample.thy](Theorem_5_2_Counterexample.thy)): the hypothesis on sup|sigma| cannot be dropped. With Q = [0,1]^2, N = 3, alpha = 1, f(x,y) = 10y, and the activation that is 0 for negative arguments, 1 for positive arguments, and 10 at zero, the network value at z = (1/6,1/6) is 100/3 for every positive weight, the target value is 5/3, and the printed bound specializes to (30 sqrt(2) + 10)/3 < 95/3.

Costarelli's thesis (Roma Tre, 2013/2014) repeats the printed bound as its Theorem 2.13. No erratum is known to us.

## Results that are not in the source

| Result | Isabelle | Content |
|---|---|---|
| Estimate for arbitrary coefficients | step_sum_error_bound | The sum of differences of a sequence q times shifted copies of the activation is within tau (abs (q 1) + (N-1) D) + 2 Ms D of q r, where D bounds the differences and r is the node two cells to the left of x. Theorems 2.1, 4.1, and 4.2 are derived from it. |
| Error bound for the derivative networks | Gj_network_error_bound | If the forward differences are within E of a Lipschitz function g at the nodes, the derivative network is within tau (abs q0 + (N-1)(2E + L h)) + 2 Ms (2E + L h) + E + L max {2, j} h of g. |
| Error bound | G_network_error_bound | For every N and every slope: the error is at most tau (abs (f a) + (N-1) eta1) + 2 Ms eta1 + eta2, with tau the saturation tolerance at distance h and eta1, eta2 the oscillation of f at the scales h and 2h. |
| Lipschitz targets | G_network_lipschitz_error | tau (abs (f a) + L (b-a)) + 2 (1 + Ms) L (b-a) / N. |
| Explicit logistic network | logistic_saturated; logistic_lipschitz_error; logistic_explicit_network | Thresholds for N and w with no existential quantifier. |
| Worked example | oscillating_target_explicit_parameters; oscillating_target_explicit_network | Thresholds for every accuracy. N = 3047 and w = 3047 ln (1501 + 1800 pi) give error below 1/100 on [0,1]. |
| Example 7.1 of the source | example_f_lipschitz; example_f_left_endpoint; example_71_explicit_parameters; example_71_explicit_network | Thresholds for every accuracy. N = 934 and w = (467/5) ln 2216 give error below 1/4 on [-5,5]. |
| Affine units in several variables | affine_unit_span_dense | Cybenko's theorem for every bounded sigmoidal activation, continuous or not, on compact subsets of a real inner product space. Theorem 2.1 for the exponential function plus Stone-Weierstrass. |
| Hermitian matrices | hermitian_sigmoidal_approximation (session hermitian/) | Theorem 2.1 for functions of a Hermitian matrix. |

## Assumption and norm safeguards

The final Lp target assumptions are local to the completed Lebesgue measure on the approximation domain. Lp_borel_representative_on supplies a global Borel representative agreeing almost everywhere there, and the approximation error is transferred back to the original target.

The activation measurability premise remains explicit. Boundedness and sigmoidal limits permit arbitrary nonmeasurable behavior on a bounded set, so they alone do not justify ordinary Lebesgue Lp expressions. This is a qualification of the paper's wording, not a replacement by the much stronger assumption of continuous activation.

Lp_enorm returns infinity when its powered absolute value is nonmeasurable, as well as for divergent measurable integrals. Lp_enorm_finite_integrable proves that a finite public error bound implies integrability. The internal real-valued Lp_norm and multivariate_Lp_norm are used only with integrability premises: their unspecified values do not constitute a domain guard. The misleading older explanations have been corrected.

C_k_on expresses finite differentiability and continuity on an open neighborhood containing the interval. It does not impose analyticity, despite the parent library session's name.

Theorem 4.2 is proved for every positive constant that satisfies estimate (4.4). The constant j sup|f^(j+1)| satisfies it (forward_diff_node_error). The pointwise bound is smaller than the printed one by (C + L_j) h / N, which gives the strict inequality for the supremum.

## Explicit general-Lp mollifier construction

The previously missing construction is implemented in [Mollifiers.thy](Mollifiers_Lp/Mollifiers.thy) and [Mollifier_Networks.thy](Mollifier_Networks.thy). The exact seed is exp(1/(norm(x)^2 - 1)) inside the unit ball and zero outside. Its normalized dilates have integral one, are smooth to every order, are nonnegative, and vanish outside radius 1/k. These are not the older library-bump kernels of support radius 2/k.

mollified_target S f k is the integral over S of rho_k(x-y) f(y). mollified_target_zero_extension identifies it with the whole-space convolution in (3.2), or its multivariate counterpart after (5.4). The coefficient definitions use the original f, not an arbitrarily chosen continuous approximation or a separately specified Borel representative.

The proof establishes normalized convolution contraction, continuity for integrable targets, and Lp convergence for unbounded targets. mollified_target_Lp gives convergence on the approximation domain; mollified_target_global_Lp gives convergence to the original zero extension in the whole ambient space, together with integrability of every positive-index error. The intermediate L1 premise is derived from Lp integrability and bounded support, not imposed on the final target.

Continuous-function density is used internally to prove convergence of this specific approximate identity. It no longer replaces the final mollified target. The final theorems first choose a sufficiently large mollifier index k and then obtain N and w for the network applied to that same rho_k * f-tilde. They assert this for every sufficiently large k.

The univariate coefficients are the differences of convolution integrals displayed after (3.4), with the separate integral at a for the boundary coefficient. In the multivariate network they are the analogous differences at the endpoint sample points in (5.1). The source comments identify the one-index offset in the univariate list representation. The coefficient-integrability lemma and whole-space/single-integral identities explicitly check that these are meaningful integrals, including for unbounded targets.

## Domain formulations

Theorem 5.1 has an exported translated-domain wrapper. [Translated_Lp_Approximation.thy](Translated_Lp_Approximation.thy) now carries Theorems 5.3 and 5.4 across the same transport, in both their existential and their coefficient-explicit forms, and specializes them to the paper's square. Translation is a measure isomorphism of the completed Lebesgue measure, so the Lp error and the mollifier coefficients transport exactly.

This covers the domain shapes the paper uses. It is not a claim of literal coverage of every possible domain formulation.

## Theory layout

The Lp layer is arranged so that no theory sits off the path of a stated result:

- [Lp_Inequalities.thy](Mollifiers_Lp/Lp_Inequalities.thy) — Lp_seminorm and Lp_enorm, Hölder, Minkowski, measurability of the Lp integrand, and affine invariance of the Bochner integral over lborel. Imports only HOL-Analysis.
- [Lp_Restriction.thy](Mollifiers_Lp/Lp_Restriction.thy) — bridges between lborel, lebesgue and lebesgue_on S, zero extension, and almost-everywhere Borel representatives.
- [Lp_Density.thy](Mollifiers_Lp/Lp_Density.thy) — tent functions, and density of continuous functions in Lp of the whole space, derived from the L^1 case in HOL-Analysis (absolutely_integrable_approximate_continuous) by truncation and clipping.
- [Mollifiers.thy](Mollifiers_Lp/Mollifiers.thy) — the mollifier, equation (3.3), over 'a::euclidean_space, and its approximate-identity convergence.
- [Mollifier_Networks.thy](Mollifier_Networks.thy) — the coefficient formulas following (3.4) and the constructive Theorems 3.2 and 5.4.
- [Lp_Representatives.thy](Lp_Representatives.thy) — the existential Lebesgue-target forms of those two theorems, derived from the constructive ones.

Each result of the paper now sits beside the result it refines. The strict-supremum forms of Theorems 2.1, 4.1, 4.2, 5.1 and 5.2 are in the same theories as their pointwise counterparts, and Corollaries 6.1-6.2 are in [Concrete_Sigmoidal_Examples.thy](Concrete_Sigmoidal_Examples.thy) beside the logistic and Gompertz functions they are about. The single generic ingredient those supremum forms share, deriving a strict supremum bound from a halved pointwise bound, is [Sup_Estimates.thy](Sup_Estimates.thy) at the bottom of the import order. Two earlier theories, Paper_Corollaries and Paper_Multivariate, existed only because that four-line lemma sat high in the import order and forced the results that use it upwards; they have been dissolved.

## Constructivity

Every Lp theorem in the project now reaches its conclusion through the paper's own construction. The witness produced by each of the four Theorem 3.2 / 5.4 statements is the mollified target rho_k * f-tilde of (3.2)/(3.3)/(3.4), and the network is the integral-coefficient network, read back through mollifier_network_eq or its multivariate counterpart. No stated result depends on an existence-only choice of continuous approximant.

Density of continuous functions in Lp survives, and is necessary, but only as an ingredient inside the mollifier convergence proof (compact_continuous_dense in Mollifiers.thy), where it supplies compactly supported continuous comparison functions. It is not an alternative route to any theorem.

What remains existential is what is existential in the paper: N, the weight w, and the mollifier index k, the last as "for every sufficiently large k". The coefficients are explicit in every theorem — sample differences in Theorems 2.1, 3.1, 5.1 and 5.3, forward differences of f in Theorems 4.1 and 4.2, mollifier integrals in Theorems 3.2 and 5.4 — and Corollaries 6.1 and 6.2 additionally prescribe w.

This is constructivity in the paper's sense, that "a precise analytic form of the sums would be obtained" (p. 174). It is not a claim of executability: the development is classical HOL throughout, uses choice for almost-everywhere representatives, and generates no code.

The earlier duplicate mollifier developments — a (real,'n) vec construction and a separate plain-real copy of it — were unused by any stated result and have been removed; their four dimension-generic measure lemmas were moved into Lp_Inequalities.thy. The single remaining mollifier is the paper's.

## Source loading and repeatable checks

Run ./open_sources.sh to open every project theory. Its logic image is Real_and_Complex_Analytic and its included source session is Sigmoid_Universal_Approximation. Thus the parent libraries may be prebuilt, but all this project's theories are read and processed from source. Existing unrelated heaps are not deleted.

ROOT explicitly sets quick_and_dirty = false and includes Proof_Audit after the capstone. Proof_Audit rejects transitive oracle dependencies, hidden theorem hypotheses, fixed free term variables, and non-definitional project axioms. Short correspondence comments precede every lemma, theorem and corollary declaration.

Verification counts and the final build time are recorded in PAPER_FIXES_TODO.md after the final source build.

## Additions of 2026-11-13

These close gaps between the paper draft and the formalization, and add one extension. None
is a numbered result of the source paper except the stronger form of Theorem 5.1.

| Paper draft | Isabelle result | Remark |
|---|---|---|
| Theorem 5.1 for every sufficiently large weight (the form the draft states) | multivariate_uniform_approximation_all_weights; multivariate_uniform_approximation_sup_all_weights | One N and a threshold w0 such that the bound holds for every w >= w0. The former existence statements are now corollaries. |
| The recipe of the numerical section | recipe_width, recipe_width_props, sigmoidal_approximation_recipe | Theorem 2.1 with upper bounds for the suprema and a Lipschitz constant in place of the exact suprema and a modulus. |
| The logistic network of the numerical section | logistic_ln_weight_saturation, logistic_recipe, logistic_recipe_width, logistic_threshold_value, logistic_ln_value | The weight N ln N / (b - a) satisfies the saturation condition; with the recipe's N every parameter is explicit. The tail is exactly 1/N at the source's threshold and 1/(N+1) at ln N. |
| Analyticity radius | sigmoid_denom_zero, sigmoid_denom_nonzero_disc, sigmoid_holomorphic_disc, sigmoid_no_holomorphic_extension | The complex logistic function is holomorphic on the disc of radius sqrt (c^2 + pi^2) about a real centre c, and no holomorphic function on a larger disc agrees with it. The radius pi of sigmoid_holomorphic is uniform, not sharp; the header comment of Sigmoid_Analytic.thy was corrected. |
| Hermitian matrices (extension) | hermitian/Hermitian_Matrix_Approximation.thy: mat_fun_uniformly_close, hermitian_sigmoidal_approximation, hermitian_network_entries, hermitian_sigmoid_unit | Separate session Sigmoid_Universal_Approximation_Hermitian (parent: the main session; needs the AFP entry Hermitian_Functional_Calculus). Build with tools/build_hermitian.sh. |

New theory in the main session: Certified_Parameters.thy (imported by the capstone). After
these additions the main session has 30 theories, 19,888 lines and 491 declared results; the
audit checks 562 fact entries. Not formalized: the bounds M_f and L for the two numerical
targets, the evaluation of the recipe in floating point, and the sampled errors.

## Revision of 2026-11-14

- One estimate for sums with arbitrary coefficients (step_sum_error_bound) now yields Theorems 2.1, 4.1, and 4.2. The derivative theorems are in one theory, [Simultaneous_Approximation.thy](Simultaneous_Approximation.thy). The theories for the first derivative, Simultaneous_Approximation_Rate and Simultaneous_Approximation_General_j, and the Taylor bounds for orders one to four are gone.
- Theorem 4.2 is proved as printed (see the table above).
- Lemma 2.1 is sigmoidal_saturated, in [Sigmoidal_Functions.thy](Sigmoidal_Functions.thy). Lemma 5.1 and the saturation lemma of the multivariate proof are derived from it.
- New results: the classical multivariate theorem for affine units (affine_unit_span_dense), the continuous counterexample to the printed bound of Theorem 5.2, and the instance of the explicit logistic theorem for Example 7.1.
- Removed: the two theories with the Borel-target forms of Theorems 3.2 and 5.4, which were special cases of the Lebesgue forms, the existence-only corollaries for the logistic and Gompertz functions, and the lemmas that no result used.
- No proof uses the smt method.

The main session has 28 theories, 12,514 lines, and 408 declared results. The audit checks 479 fact entries. Not formalized: the bound M_f for Example 7.1, the numbers computed with the parameters of the source's proof, and the sampled errors.

## Session layout (2026-11-14, later)

The four general theories Lp_Inequalities, Lp_Density, Lp_Restriction, and Mollifiers form the
session Mollifiers_Lp in the subdirectory [Mollifiers_Lp](Mollifiers_Lp), which the main
directory names in [ROOTS](ROOTS). Its parent is HOL-Analysis and it uses only the bump function
of Smooth_Manifolds; none of its theories refers to sigmoidal functions, so it can be submitted to
the AFP as an entry of its own (it has its own document/root.tex). The main session
Sigmoid_Universal_Approximation has Mollifiers_Lp as parent. G_network_measurable moved from
Lp_Restriction to Lp_Approximation. Lp_Density is now 298 lines (1,025 before). The two sessions
have 28 theories and 11,748 lines; the audit checks 473 facts in both directories.
