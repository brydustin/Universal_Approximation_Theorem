theory Sigmoid_Definition
  imports "HOL-Analysis.Analysis"
begin

section \<open>Definition and Analytical Properties\<close>

text \<open>
  The logistic function, defined for every real normed field that is a Banach space, so that
  its complex instance is the holomorphic extension used in \<open>Sigmoid_Analytic\<close>. The facts
  below are stated for real arguments, since \<open>1 + exp z\<close> vanishes at \<open>z = i\<pi>\<close>.
\<close>
definition sigmoid :: "'a::{real_normed_field,banach} \<Rightarrow> 'a" where
  "sigmoid x = exp x / (1 + exp x)"

lemma sigmoid_alt_def: "sigmoid (x::real) = inverse (1 + exp(-x))"
  unfolding sigmoid_def by (simp add: field_simps exp_minus)

subsection \<open>Range and Symmetry\<close>

lemma sigmoid_pos: "sigmoid (x::real) > 0"
  by (simp add: add_pos_pos sigmoid_def)

lemma sigmoid_less_1: "sigmoid (x::real) < 1"
  by (simp add: add_strict_increasing sigmoid_def)

text \<open>\<open>0 < \<sigma>(x) < 1\<close>.\<close>
corollary sigmoid_range: "0 < sigmoid (x::real) \<and> sigmoid x < 1"
  by (simp only: sigmoid_less_1 sigmoid_pos)

text \<open>\<open>\<sigma>(-x) = 1 - \<sigma>(x)\<close>.\<close>
lemma sigmoid_symmetry: "sigmoid (-x::real) = 1 - sigmoid x"
proof -
  have "sigmoid (-x) = inverse (1 + exp x)"
    by (simp add: sigmoid_alt_def)
  also have "... = 1 - exp x / (1 + exp x)"
    using add_pos_pos[OF zero_less_one exp_gt_zero[of x]] by (simp add: field_simps)
  also have "... = 1 - sigmoid x"
    by (simp only: sigmoid_def)
  finally show ?thesis.
qed

corollary "sigmoid(x::real) + sigmoid(-x) = 1"
  by (simp only: sigmoid_symmetry)

subsection \<open>Continuity and Borel Measurability\<close>

lemma sigmoid_continuous_on: "continuous_on S (sigmoid :: real \<Rightarrow> real)"
proof -
  have nz: "1 + exp (x::real) \<noteq> 0" for x
    using add_pos_pos [OF zero_less_one exp_gt_zero [of x]] by simp
  show ?thesis
    unfolding sigmoid_def by (intro continuous_intros, simp add: nz)
qed

lemma sigmoid_borel_measurable: "(sigmoid :: real \<Rightarrow> real) \<in> borel_measurable borel"
  by (rule borel_measurable_continuous_onI [OF sigmoid_continuous_on])

end
