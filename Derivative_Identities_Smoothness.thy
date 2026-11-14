section \<open>Derivative Identities and Smoothness\<close>

theory Derivative_Identities_Smoothness
  imports Sigmoid_Definition
begin

text \<open>
  Higher-order derivatives are expressed directly via the canonical library iterate
  \<open>(deriv ^^ n) f\<close> (theory Real\_and\_Complex\_Analytic.Limits\_Higher\_Order\_Derivatives),
  not a locally re-defined recursive function and not a convenience abbreviation either --
  every occurrence below is written out as \<open>(deriv ^^ n) f\<close>.
\<close>

text \<open>
  Second derivative:
  The second derivative of the sigmoid function \(\sigma\) can be written as
  \[
    \sigma''(x) = \sigma(x)\,(1 - \sigma(x))\,(1 - 2\,\sigma(x)).
  \]
  This identity is useful when analysing the curvature of \(\sigma\),
  particularly in optimisation problems.
\<close>

(* Supplementary logistic derivative identity for Section 6; no separate paper label. *)
lemma sigmoid_second_derivative:
  shows "(deriv ^^ 2) sigmoid (x::real) = sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x)"
proof - 
  have "(deriv ^^ 2) sigmoid x =  deriv ((\<lambda>w. deriv sigmoid w)) x"
    by (simp add: second_derivative_alt_def)
  also have "... = deriv ((\<lambda>w. (\<lambda>a. sigmoid a) w * (((\<lambda>u.1) - (\<lambda>v. sigmoid v)) w ))) x"
    by (simp add: sigmoid_derivative)
  also have "... = sigmoid x * (deriv ((\<lambda>u.1) - (\<lambda>v. sigmoid v)) x) + deriv (\<lambda>a. sigmoid a) x * ((\<lambda>u.1) - (\<lambda>v. sigmoid v)) x"
    by (rule deriv_mult,
        simp add: sigmoid_differentiable',
        simp add: Derivative.field_differentiable_diff sigmoid_differentiable')
  also have "... = sigmoid x * (deriv (\<lambda>y. 1 - sigmoid y) x) + deriv (\<lambda>a. sigmoid a) x * ((\<lambda>u.1) - (\<lambda>v. sigmoid v)) x"
    by (meson minus_apply)
  also have "... = sigmoid x * (deriv (\<lambda>y. 1 - sigmoid y) x) + deriv (\<lambda>a. sigmoid a) x * (\<lambda>y. 1 - sigmoid y) x"
    by simp
  also have "... = sigmoid x * sigmoid x * (sigmoid x -1) + sigmoid x * (1 - sigmoid x) * (1 - sigmoid x)"
    by (simp add: deriv_one_minus_sigmoid sigmoid_derivative)
  also have "... = sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x)"
    by (simp add: right_diff_distrib)
  finally show ?thesis.
qed

(*Reference: https://eecs.ceas.uc.edu/~minaiaa/papers/minai_sigmoids_NN93.pdf 
             https://analyticphysics.com/Mathematical%20Methods/Multiple%20Derivatives%20of%20the%20Sigmoid%20Function.htm *)

text \<open>
  The closed form of the \(n\)-th derivative of the logistic function is due to Minai and
  Williams~\cite{MINAI1993845}.  It is proved here by induction on \(n\), with the recurrence
  of the Stirling numbers of the second kind from the session \<open>HOL-Combinatorics\<close>.
\<close>

(* Auxiliary for the derivative formula: summation by parts for the powers of s. *)
lemma power_sum_shift:
  fixes c :: "nat \<Rightarrow> real" and s :: real
  shows "(\<Sum>k = 1..N. real k * c k * (s ^ k - s ^ (k + 1)))
       = (\<Sum>k = 1..N+1. (real k * c k - real (k - 1) * c (k - 1)) * s ^ k)
         - real (N + 1) * c (N + 1) * s ^ (N + 1)"
  by (induction N) (simp_all add: algebra_simps)

(* Supplementary logistic derivative identity for Section 6; no separate paper label. *)
theorem nth_derivative_sigmoid:
  "\<And>x::real. (deriv ^^ n) sigmoid x =
    (\<Sum>k = 1..n+1. (-1)^(k+1) * fact (k - 1) * Stirling (n+1) k * (sigmoid x)^k)"
proof (induct n)
  case 0
  show ?case by simp
next
  case (Suc n x)
  define c :: "nat \<Rightarrow> real" where "c k = (-1)^(k+1) * fact (k - 1) * real (Stirling (n+1) k)" for k
  define d :: "nat \<Rightarrow> real" where "d k = (-1)^(k+1) * fact (k - 1) * real (Stirling (n+2) k)" for k
  define s where "s = sigmoid x"
  have IH: "(deriv ^^ n) sigmoid = (\<lambda>w. \<Sum>k = 1..n+1. c k * sigmoid w ^ k)"
    unfolding c_def using Suc by (simp add: fun_eq_iff)
  have dterm: "((\<lambda>w. c k * sigmoid w ^ k) has_real_derivative
      c k * (real k * (sigmoid x * (1 - sigmoid x) * sigmoid x ^ (k - Suc 0)))) (at x)" for k
    by (intro DERIV_cmult DERIV_power sigmoid_derivative')
  have der: "((\<lambda>w. \<Sum>k = 1..n+1. c k * sigmoid w ^ k) has_real_derivative
      (\<Sum>k = 1..n+1. c k * (real k * (sigmoid x * (1 - sigmoid x) * sigmoid x ^ (k - Suc 0))))) (at x)"
    by (intro DERIV_sum dterm)
  have simp_term: "c k * (real k * (s * (1 - s) * s ^ (k - Suc 0))) = real k * c k * (s ^ k - s ^ (k + 1))"
    if k1: "k \<in> {1..n+1}" for k
  proof -
    obtain m where "k = Suc m" using k1 by (cases k) auto
    then show ?thesis by (simp add: algebra_simps)
  qed
  have rec: "d k = real k * c k - real (k - 1) * c (k - 1)" if k1: "k \<in> {1..n+2}" for k
  proof -
    obtain m where k: "k = Suc m" using k1 by (cases k) auto
    show ?thesis
    proof (cases m)
      case 0
      then show ?thesis unfolding k c_def d_def by simp
    next
      case (Suc j)
      then show ?thesis unfolding k c_def d_def by (simp add: algebra_simps)
    qed
  qed
  have top: "c (n + 2) = 0" unfolding c_def by simp
  have "(deriv ^^ Suc n) sigmoid x = deriv (\<lambda>w. \<Sum>k = 1..n+1. c k * sigmoid w ^ k) x"
    by (simp add: IH)
  also have "\<dots> = (\<Sum>k = 1..n+1. c k * (real k * (s * (1 - s) * s ^ (k - Suc 0))))"
    unfolding s_def by (rule DERIV_imp_deriv[OF der])
  also have "\<dots> = (\<Sum>k = 1..n+1. real k * c k * (s ^ k - s ^ (k + 1)))"
    by (rule sum.cong[OF refl simp_term])
  also have "\<dots> = (\<Sum>k = 1..n+2. (real k * c k - real (k - 1) * c (k - 1)) * s ^ k)"
    using power_sum_shift[of c s "n + 1"] top by simp
  also have "\<dots> = (\<Sum>k = 1..n+2. d k * s ^ k)"
    by (rule sum.cong[OF refl]) (simp add: rec)
  finally show ?case unfolding d_def s_def by simp
qed

(* Supplementary logistic derivative identity for Section 6; no separate paper label. *)
corollary nth_derivative_sigmoid_differentiable:
  "(deriv ^^ n) sigmoid differentiable (at (x::real))"
proof -
  have "(\<lambda>x. \<Sum>k = 1..n+1. (-1)^(k+1) * fact (k - 1) * Stirling (n+1) k * (sigmoid x)^k)
   differentiable (at x)"
  proof - 
    have differentiable_terms: "\<And>k. 1 \<le> k \<and> k \<le> n+1 \<Longrightarrow> 
      (\<lambda>x. (-1)^(k+1) * fact (k - 1) * Stirling (n+1) k * (sigmoid x)^k) differentiable (at x)"
      by(clarify, simp add: field_differentiable_imp_differentiable sigmoid_differentiable')
    then show ?thesis
      by(subst differentiable_sum, simp_all)
  qed
  then show ?thesis
     using nth_derivative_sigmoid by presburger 
qed

(* Supplementary logistic derivative identity for Section 6; no separate paper label. *)
corollary next_deriviative_sigmoid: "((deriv ^^ n) sigmoid has_real_derivative (deriv ^^ (Suc n)) sigmoid x) (at (x::real))"
  by (simp add: DERIV_deriv_iff_real_differentiable nth_derivative_sigmoid_differentiable)

(* Supplementary logistic derivative identity for Section 6; no separate paper label. *)
corollary deriv_sigmoid_has_deriv: "(deriv sigmoid has_real_derivative deriv (deriv sigmoid) x) (at (x::real))"
proof -
  have "\<forall>f. (deriv ^^ (Suc 0)) f = deriv f"
    using first_derivative_alt_def by simp
  then show ?thesis
    by (metis (no_types) DERIV_deriv_iff_real_differentiable nth_derivative_sigmoid_differentiable)
qed

(* Supplementary logistic derivative identity for Section 6; no separate paper label. *)
corollary sigmoid_second_derivative':
  "(deriv sigmoid has_real_derivative (sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x))) (at (x::real))"
proof -
  have eq1: "(deriv ^^ 2) (sigmoid::real \<Rightarrow> real) = deriv (deriv sigmoid)"
    by (rule second_derivative_alt_def)
  have val_eq: "deriv (deriv sigmoid) x = sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x)"
    using eq1 sigmoid_second_derivative by metis
  show ?thesis
    by (subst val_eq[symmetric], rule deriv_sigmoid_has_deriv)
qed

text \<open>
  \<^theory>\<open>HOL-Analysis.Higher_Order_Derivatives\<close> declares no \<open>smooth_on\<close>, so we
  keep our own small definition here, directly in terms of the library's \<open>C_k_on\<close>.
  Smooth\_Manifolds supplies an unrelated Smooth.smooth\_on whose arguments come in the
  opposite order, and its fact \<open>smooth_on_def\<close> shadows ours in any theory that also
  imports \<^file>\<open>Mollifiers_Lp/Mollifiers.thy\<close>; such theories must qualify the name.
\<close>
definition smooth_on :: "(real \<Rightarrow> real) \<Rightarrow> real set \<Rightarrow> bool" where
  "smooth_on f U \<equiv> \<forall>k. C_k_on k f U"

text \<open>
  This derives smoothness from the derivative formula above.  Theory Sigmoid\_Analytic
  reaches the same conclusion independently, from real analyticity; neither route depends
  on the other.
\<close>
(* Supplementary logistic derivative identity for Section 6; no separate paper label. *)
corollary smooth_sigmoid:
  "smooth_on sigmoid UNIV"
  unfolding smooth_on_def
  by (meson C_k_on_def differentiable_imp_continuous_on differentiable_on_def nth_derivative_sigmoid_differentiable open_UNIV sigmoid_differentiable)


end
