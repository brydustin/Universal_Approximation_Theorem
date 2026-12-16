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

subsection \<open>Curvature and Inflection\<close>

subsection \<open>Monotonicity and Bounds of the First Derivative\<close>

(* Auxiliary logistic-function property for Section 6; not separately numbered. *)
lemma sigmoid_positive_derivative:
"deriv sigmoid (x::real) > 0"
  by (simp add: sigmoid_derivative sigmoid_range)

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
