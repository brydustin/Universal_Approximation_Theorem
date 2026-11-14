section \<open>Asymptotic and Qualitative Properties\<close>

theory Asymptotic_Qualitative_Properties
  imports Derivative_Identities_Smoothness Sigmoidal_Functions "HOL-Real_Asymp.Real_Asymp"
begin
subsection \<open>Limits at Infinity of Sigmoid and its Derivative\<close>

text \<open>
  --- Asymptotic Behaviour ---
  We have
  \[
    \lim_{x\to+\infty} \sigma(x) = 1,
    \quad
    \lim_{x\to-\infty} \sigma(x) = 0.
  \]
\<close>

(* Auxiliary logistic-function property for Section 6; not separately numbered. *)
lemma lim_sigmoid_infinity: "((\<lambda>x::real. sigmoid x) \<longlongrightarrow> 1) at_top"
  unfolding sigmoid_def[abs_def] by real_asymp

(* Auxiliary logistic-function property for Section 6; not separately numbered. *)
lemma lim_sigmoid_minus_infinity: "((sigmoid::real \<Rightarrow> real) \<longlongrightarrow> 0) at_bot"
  unfolding sigmoid_def[abs_def] by real_asymp

(* Auxiliary logistic-function property for Section 6; not separately numbered. *)
lemma sig_deriv_lim_at_top: "(deriv (sigmoid::real \<Rightarrow> real) \<longlongrightarrow> 0) at_top"
  unfolding sigmoid_derivative[abs_def] sigmoid_def by real_asymp

(* Auxiliary logistic-function property for Section 6; not separately numbered. *)
lemma sig_deriv_lim_at_bot: "(deriv (sigmoid::real \<Rightarrow> real) \<longlongrightarrow> 0) at_bot"
  unfolding sigmoid_derivative[abs_def] sigmoid_def by real_asymp

subsection \<open>Curvature and Inflection\<close>

(* Auxiliary logistic-function property for Section 6; not separately numbered. *)
lemma second_derivative_sigmoid_positive_on:
  assumes "(x::real) < 0"
  shows "(deriv ^^ 2) sigmoid x > 0"
proof -
  have "1 - 2 * sigmoid x > 0"
    using assms sigmoid_left_dom_range by force
  then show "(deriv ^^ 2) sigmoid x > 0"
    by (simp add: sigmoid_range sigmoid_second_derivative)
qed

(* Auxiliary logistic-function property for Section 6; not separately numbered. *)
lemma second_derivative_sigmoid_negative_on:
  assumes "(x::real) > 0"
  shows "(deriv ^^ 2) sigmoid x < 0"
proof -
  have "1 - 2 * sigmoid x < 0"
    using sigmoid_right_dom_range [OF assms] by simp
  then show "(deriv ^^ 2) sigmoid x < 0"
    by (simp add: mult_pos_neg sigmoid_range sigmoid_second_derivative)
qed

(* Auxiliary logistic-function property for Section 6; not separately numbered. *)
lemma sigmoid_inflection_point:
  "(deriv ^^ 2) (sigmoid::real \<Rightarrow> real) 0 = 0"
  by (simp add: sigmoid_alt_def sigmoid_second_derivative)

subsection \<open>Monotonicity and Bounds of the First Derivative\<close>

(* Auxiliary logistic-function property for Section 6; not separately numbered. *)
lemma sigmoid_positive_derivative:
"deriv sigmoid (x::real) > 0"
  by (simp add: sigmoid_derivative sigmoid_range)

(* Auxiliary logistic-function property for Section 6; not separately numbered. *)
lemma sigmoid_deriv_0:
  "deriv (sigmoid::real \<Rightarrow> real) 0 = 1/4"
  by (simp add: sigmoid_derivative sigmoid_at_zero)

(* Auxiliary logistic-function property for Section 6; not separately numbered. *)
lemma deriv_sigmoid_increase_on_negatives:
  assumes "(x2::real) < 0"
  assumes "x1 < x2" 
  shows "deriv sigmoid x1 < deriv sigmoid x2"
  by(rule DERIV_pos_imp_increasing, simp add: assms(2), metis assms(1) deriv_sigmoid_has_deriv 
          dual_order.strict_trans linorder_not_le nle_le second_derivative_alt_def second_derivative_sigmoid_positive_on)
  
(* Auxiliary logistic-function property for Section 6; not separately numbered. *)
lemma deriv_sigmoid_decreases_on_positives:
  assumes "(0::real) < x1"
  assumes "x1 < x2" 
  shows "deriv sigmoid x2 < deriv sigmoid x1"
  by(rule DERIV_neg_imp_decreasing, simp add: assms(2), metis assms(1) deriv_sigmoid_has_deriv 
          dual_order.strict_trans linorder_not_le nle_le second_derivative_alt_def second_derivative_sigmoid_negative_on)

(* Auxiliary logistic-function property for Section 6; not separately numbered. *)
lemma sigmoid_derivative_upper_bound:
  assumes "(x::real) \<noteq> 0"
  shows "deriv sigmoid x < 1/4"
proof(cases "x \<le> 0")
  assume "x\<le>0"
  then have neg_case: "x < 0"
    using assms by linarith
  then have "deriv sigmoid x < deriv sigmoid 0"
  proof(rule DERIV_pos_imp_increasing_open)
    show "\<And>xa::real. x < xa \<Longrightarrow> xa < 0 \<Longrightarrow> \<exists>y::real. (deriv sigmoid has_real_derivative y) (at xa) \<and> 0 < y"
      by (metis (no_types) deriv_sigmoid_has_deriv second_derivative_alt_def second_derivative_sigmoid_positive_on)
    show "continuous_on {x..0::real} (deriv sigmoid)"
      by (meson DERIV_atLeastAtMost_imp_continuous_on deriv_sigmoid_has_deriv)
  qed
  then show "deriv sigmoid x < 1/4"
    by (simp add: sigmoid_deriv_0)
next
  assume "\<not> x \<le> 0"
  then have "0 < x"
    by linarith
  then have "deriv sigmoid x < deriv sigmoid 0"
  proof(rule DERIV_neg_imp_decreasing_open)
    show "\<And>xa::real. 0 < xa \<Longrightarrow> xa < x \<Longrightarrow> \<exists>y::real. (deriv sigmoid has_real_derivative y) (at xa) \<and> y < 0"
      by (metis (no_types) deriv_sigmoid_has_deriv second_derivative_alt_def second_derivative_sigmoid_negative_on)
    show "continuous_on {0..x::real} (deriv sigmoid)"
      by (meson DERIV_atLeastAtMost_imp_continuous_on deriv_sigmoid_has_deriv)
  qed
  then show "deriv sigmoid x < 1/4"
    by (simp add: sigmoid_deriv_0)
qed

(* Auxiliary logistic-function property for Section 6; not separately numbered. *)
corollary sigmoid_derivative_range:
  "0 < deriv sigmoid (x::real) \<and> deriv sigmoid x \<le> 1/4"
proof -
  have "sigmoid x * (1 - sigmoid x) \<le> 1/4"
    using zero_le_power2[of "sigmoid x - 1/2"] by (simp add: power2_eq_square algebra_simps)
  then show ?thesis using sigmoid_positive_derivative[of x] by (simp add: sigmoid_derivative)
qed

subsection \<open>The logistic function is sigmoidal\<close>

(* Auxiliary logistic-function property for Section 6; not separately numbered. *)
lemma sigmoid_is_sigmoidal: "sigmoidal sigmoid"
  unfolding sigmoidal_def
  by (simp add: lim_sigmoid_infinity lim_sigmoid_minus_infinity)

end
