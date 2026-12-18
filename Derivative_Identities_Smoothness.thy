section \<open>Derivative Identities and Smoothness\<close>

theory Derivative_Identities_Smoothness
  imports Sigmoid_Definition "HOL-Combinatorics.Stirling" "HOL-Analysis.Higher_Order_Derivatives"
begin

(*Reference: https://eecs.ceas.uc.edu/~minaiaa/papers/minai_sigmoids_NN93.pdf 
             https://analyticphysics.com/Mathematical%20Methods/Multiple%20Derivatives%20of%20the%20Sigmoid%20Function.htm *)

text \<open>
  \<^bold>\<open>A side theory.\<close> No approximation theorem depends on it, and only the capstone
  theory \<open>Sigmoid_Universal_Approximation\<close> imports it. It can be skipped.

  The first derivative of the logistic function and its bounds, and the \<open>n\<close>-th derivative
  in closed form, due to Minai and Williams~\cite{MINAI1993845}, by induction on \<open>n\<close> with the recurrence of the Stirling numbers of
  the second kind.
\<close>

subsection \<open>The first derivative\<close>

lemma sigmoid_differentiable: 
  "(\<lambda>x::real. sigmoid x) differentiable_on UNIV"
proof -
  have "\<forall>x::real. sigmoid differentiable (at x)"
  proof 
    fix x :: real
    have num_diff: "(\<lambda>x. exp x) differentiable (at x)"
      by (simp only: field_differentiable_imp_differentiable field_differentiable_within_exp)
    have denom_diff: "(\<lambda>x. 1 + exp x) differentiable (at x)"
      by (simp add: num_diff)
    hence "(\<lambda>x. exp x / (1 + exp x)) differentiable (at x)"
      by (simp add: add_nonneg_eq_0_iff num_diff)
    thus "sigmoid differentiable (at x)"
      unfolding sigmoid_def by simp
  qed
  thus ?thesis
    by (simp add: differentiable_on_def)
qed

lemma sigmoid_differentiable':
 "sigmoid field_differentiable at (x::real)"
  using DERIV_deriv_iff_field_differentiable DERIV_deriv_iff_real_differentiable 
        differentiable_on_def sigmoid_differentiable by blast


lemma sigmoid_derivative:
  shows "deriv sigmoid (x::real) = sigmoid x * (1 - sigmoid x)"
  unfolding sigmoid_def
proof -    
  (* The three side conditions of deriv_divide, named. *)
  have "deriv (\<lambda>x. exp x /(1 + exp x)) x = (deriv (\<lambda>x. exp x) x * (\<lambda>x. 1 + exp x) x - (\<lambda>x. exp x) x * deriv (\<lambda>x. 1 + exp x) x) / ((\<lambda>x. 1 + exp x) x)\<^sup>2"
  proof (rule deriv_divide)
    show "(\<lambda>x. exp x) field_differentiable at x"
      by (rule field_differentiable_within_exp)
    show "(\<lambda>x. 1 + exp x) field_differentiable at x"
      by (intro field_differentiable_add field_differentiable_const field_differentiable_within_exp)
    show "(\<lambda>x. 1 + exp x) x \<noteq> 0"
      using add_pos_pos[OF zero_less_one exp_gt_zero[of x]] by simp
  qed
  also have "... = ((exp x) * (1 + exp x) -(exp x)* (deriv (\<lambda>w. ((\<lambda>v. 1)w + (\<lambda> u. exp u)w)) x)) / (1 + exp x)\<^sup>2"
    by (simp add: DERIV_imp_deriv)
  also have "... = ((exp x) * (1 + exp x) -(exp x) * (deriv (\<lambda>v. 1) x  + deriv (\<lambda> u. exp u) x)) / (1 + exp x)\<^sup>2"
    by (subst deriv_add, simp, simp only: field_differentiable_within_exp, auto)
  also have "... = ((exp x) * (1 + exp x) -(exp x)  * (exp x)) / (1 + exp x)\<^sup>2"
    by (simp add: DERIV_imp_deriv)
  also have "... = (exp x + (exp x)\<^sup>2 -(exp x)\<^sup>2) / (1 + exp x)\<^sup>2"
    by (simp add: ring_class.ring_distribs(1))  
  also have "... = (exp x / (1 + exp x))*(1 / (1 + exp x))"
    by (simp add: power2_eq_square)
  also have "... = exp x / (1 + exp x)*(1 - exp x / (1 + exp x))"
    by (simp add: add_divide_eq_if_simps(4))
  finally show "deriv (\<lambda>x. exp x / (1 + exp x)) x = exp x / (1 + exp x) * (1 - exp x / (1 + exp x))".  
qed

lemma  sigmoid_derivative': 
  "(sigmoid has_real_derivative (sigmoid x * (1 - sigmoid x))) (at (x::real))"
  by (metis field_differentiable_derivI sigmoid_derivative sigmoid_differentiable')

lemma sigmoid_positive_derivative:
"deriv sigmoid (x::real) > 0"
  by (simp add: sigmoid_derivative sigmoid_range)

corollary sigmoid_derivative_range:
  "0 < deriv sigmoid (x::real) \<and> deriv sigmoid x \<le> 1/4"
proof -
  have "sigmoid x * (1 - sigmoid x) \<le> 1/4"
    using zero_le_power2[of "sigmoid x - 1/2"] by (simp add: power2_eq_square algebra_simps)
  then show ?thesis using sigmoid_positive_derivative[of x] by (simp add: sigmoid_derivative)
qed

subsection \<open>Derivatives of all orders\<close>

(* Auxiliary for the derivative formula: summation by parts for the powers of s. *)
lemma power_sum_shift:
  fixes c :: "nat \<Rightarrow> real" and s :: real
  shows "(\<Sum>k = 1..N. real k * c k * (s ^ k - s ^ (k + 1)))
       = (\<Sum>k = 1..N+1. (real k * c k - real (k - 1) * c (k - 1)) * s ^ k)
         - real (N + 1) * c (N + 1) * s ^ (N + 1)"
  by (induction N) (simp_all add: algebra_simps)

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

text \<open>
  \<open>smooth_on\<close> in terms of \<open>C_k_on\<close>. \<open>Smooth_Manifolds\<close> has an unrelated \<open>smooth_on\<close>, so
  theories that import both must qualify the name.
\<close>
definition smooth_on :: "(real \<Rightarrow> real) \<Rightarrow> real set \<Rightarrow> bool" where
  "smooth_on f U \<equiv> \<forall>k. C_k_on k f U"

text \<open>
  Smoothness from the derivative formula; \<open>Sigmoid_Analytic\<close> proves it independently.
\<close>
corollary smooth_sigmoid:
  "smooth_on sigmoid UNIV"
  unfolding smooth_on_def
  by (meson C_k_on_def differentiable_imp_continuous_on differentiable_on_def nth_derivative_sigmoid_differentiable open_UNIV sigmoid_differentiable)


end
