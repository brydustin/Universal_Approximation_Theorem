theory Sigmoid_Definition
  imports "HOL-Analysis.Analysis" "HOL-Combinatorics.Stirling"
          "HOL-Analysis.Higher_Order_Derivatives"
begin

section \<open>Definition and Analytical Properties\<close>

text \<open>
  The logistic function, defined for every real normed field that is a Banach space, so that
  its complex instance is the holomorphic extension used in \<open>Sigmoid_Analytic\<close>. The facts
  below are stated for real arguments, since \<open>1 + exp z\<close> vanishes at \<open>z = i\<pi>\<close>.
\<close>
(* Section 6: logistic function (unnumbered). *)
definition sigmoid :: "'a::{real_normed_field,banach} \<Rightarrow> 'a" where
  "sigmoid x = exp x / (1 + exp x)"

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma sigmoid_alt_def: "sigmoid (x::real) = inverse (1 + exp(-x))"
  unfolding sigmoid_def by (simp add: field_simps exp_minus)

subsection \<open>Range, Monotonicity, and Symmetry\<close>

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma sigmoid_pos: "sigmoid (x::real) > 0"
  by (simp add: add_pos_pos sigmoid_def)

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma sigmoid_less_1: "sigmoid (x::real) < 1"
  by (simp add: add_strict_increasing sigmoid_def)

text \<open>\<open>0 < \<sigma>(x) < 1\<close>.\<close>
(* Supplementary logistic-function property for Section 6; no separate paper label. *)
corollary sigmoid_range: "0 < sigmoid (x::real) \<and> sigmoid x < 1"
  by (simp only: sigmoid_less_1 sigmoid_pos)

text \<open>\<open>\<sigma>(-x) = 1 - \<sigma>(x)\<close>.\<close>


(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma sigmoid_symmetry: "sigmoid (-x::real) = 1 - sigmoid x"
proof -
  have "sigmoid (-x) = inverse (1 + exp x)"
    by (simp add: sigmoid_alt_def)
  also have "... = 1 - exp x / (1 + exp x)"
    using add_pos_pos[OF zero_less_one exp_gt_zero[of x]] by (simp add: field_simps)
  also have "... = 1 - sigmoid x"
    by (simp add: sigmoid_def)
  finally show ?thesis.
qed

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
corollary "sigmoid(x::real) + sigmoid(-x) = 1"
  by (simp only: sigmoid_symmetry)

text \<open>The sigmoid function is strictly increasing.\<close>
(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma sigmoid_strictly_increasing:
  fixes x1 x2 :: real
  assumes "x1 < x2"
  shows "sigmoid x1 < sigmoid x2"
proof -
  have "exp x1 < exp x2" using assms by simp
  then have "exp x1 / (1 + exp x1) < exp x2 / (1 + exp x2)"
    using real_shrink_lt [of "exp x1" "exp x2"] by simp
  thus ?thesis unfolding sigmoid_def .
qed

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma sigmoid_at_zero: "sigmoid (0::real) = 1/2"
  by (simp add: sigmoid_def)

subsection \<open>Differentiability and Derivative Identities\<close>
(* Supplementary logistic-function property for Section 6; no separate paper label. *)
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

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma sigmoid_differentiable':
 "sigmoid field_differentiable at (x::real)"
  using DERIV_deriv_iff_field_differentiable DERIV_deriv_iff_real_differentiable 
        differentiable_on_def sigmoid_differentiable by blast


(* Supplementary logistic-function property for Section 6; no separate paper label. *)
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
      by (intro field_differentiable_add field_differentiable_const
                field_differentiable_within_exp)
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

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma  sigmoid_derivative': "(sigmoid has_real_derivative (sigmoid x * (1 - sigmoid x))) (at (x::real))"
  by (metis field_differentiable_derivI sigmoid_derivative sigmoid_differentiable')

subsection \<open>Logit, Softmax, and the Tanh Connection\<close>


text \<open>
  The logit function \<open>ln (y / (1 - y))\<close> on \<open>(0,1)\<close>, the inverse of \<open>\<sigma>\<close>.
\<close>

definition logit :: "real \<Rightarrow> real" where
  "logit p = (if 0 < p \<and> p < 1 then ln (p / (1 - p)) else undefined)"


(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma sigmoid_logit_comp:
  "0 < p \<and> p < 1 \<Longrightarrow> sigmoid (logit p) = p"
proof -
  assume p: "0 < p \<and> p < 1"
  then have pos: "0 < p / (1 - p)" by simp
  have "sigmoid (logit p) = (p / (1 - p)) / (1 + p / (1 - p))"
    using p pos by (simp add: logit_def sigmoid_def)
  also have "\<dots> = p" using p by (simp add: field_simps)
  finally show ?thesis .
qed

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma logit_sigmoid_comp:
  "logit (sigmoid p ) = p"
proof -
  have e: "0 < 1 + exp p" by (simp add: add_pos_pos)
  have "sigmoid p / (1 - sigmoid p) = exp p"
    unfolding sigmoid_def using e by (simp add: field_simps)
  then show ?thesis using sigmoid_pos[of p] sigmoid_less_1[of p] by (simp add: logit_def)
qed

subsection \<open>The Logistic Function as an Embedding of the Line into the Unit Interval\<close>

text \<open>
  \<open>\<sigma>\<close> is a bijection from \<open>\<real>\<close> onto \<open>(0,1)\<close>, an order isomorphism, a homeomorphism, and an
  isomorphism of measurable spaces.
\<close>

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma sigmoid_inj: "inj (sigmoid :: real \<Rightarrow> real)"
  by (rule inj_on_inverseI [where g = logit]) (rule logit_sigmoid_comp)

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma sigmoid_bij_betw: "bij_betw (sigmoid :: real \<Rightarrow> real) UNIV {0<..<1}"
  by (rule bij_betw_byWitness [where f' = logit])
     (auto simp: logit_sigmoid_comp sigmoid_logit_comp sigmoid_pos sigmoid_less_1)

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma logit_bij_betw: "bij_betw logit {0<..<1} UNIV"
  by (rule bij_betw_byWitness [where f' = sigmoid])
     (auto simp: logit_sigmoid_comp sigmoid_logit_comp sigmoid_pos sigmoid_less_1)

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma sigmoid_range_eq: "range (sigmoid :: real \<Rightarrow> real) = {0<..<1}"
  using sigmoid_bij_betw by (simp add: bij_betw_def)

text \<open>Order isomorphism: both directions are strictly increasing.\<close>

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma strict_mono_sigmoid: "strict_mono (sigmoid :: real \<Rightarrow> real)"
  by (rule strict_monoI) (rule sigmoid_strictly_increasing)

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma sigmoid_less_iff: "sigmoid (x::real) < sigmoid y \<longleftrightarrow> x < y"
  by (simp add: strict_mono_less strict_mono_sigmoid)

text \<open>The logit is continuous on \<open>(0,1)\<close>.\<close>

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma sigmoid_continuous_on: "continuous_on S (sigmoid :: real \<Rightarrow> real)"
proof -
  have nz: "1 + exp (x::real) \<noteq> 0" for x
    using add_pos_pos [OF zero_less_one exp_gt_zero [of x]] by simp
  show ?thesis
    unfolding sigmoid_def by (intro continuous_intros) (simp add: nz)
qed

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma logit_continuous_on: "continuous_on {0<..<1} logit"
proof -
  have "continuous_on {0<..<1} (\<lambda>p::real. ln (p / (1 - p)))"
    by (intro continuous_intros) auto
  moreover have "\<And>p::real. p \<in> {0<..<1} \<Longrightarrow> ln (p / (1 - p)) = logit p"
    by (simp add: logit_def)
  ultimately show ?thesis by (rule continuous_on_eq)
qed

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
theorem sigmoid_homeomorphism: "homeomorphism UNIV {0<..<1} sigmoid logit"
  unfolding homeomorphism_def
  using sigmoid_continuous_on logit_continuous_on sigmoid_bij_betw logit_bij_betw
  by (auto simp: logit_sigmoid_comp sigmoid_logit_comp bij_betw_def)

text \<open>
  Measurable in both directions, with the subspace \<open>\<sigma>\<close>-algebra on \<open>(0,1)\<close>.
\<close>

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma sigmoid_borel_measurable: "(sigmoid :: real \<Rightarrow> real) \<in> borel_measurable borel"
  by (rule borel_measurable_continuous_onI [OF sigmoid_continuous_on])

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
lemma logit_borel_measurable: "logit \<in> borel_measurable borel"
  unfolding logit_def by measurable

(* Supplementary logistic-function property for Section 6; no separate paper label. *)
theorem sigmoid_borel_iso:
  "(sigmoid :: real \<Rightarrow> real) \<in> borel \<rightarrow>\<^sub>M restrict_space borel {0<..<1}"
  "logit \<in> restrict_space borel {0<..<1} \<rightarrow>\<^sub>M borel"
proof -
  show "(sigmoid :: real \<Rightarrow> real) \<in> borel \<rightarrow>\<^sub>M restrict_space borel {0<..<1}"
    by (rule measurable_restrict_space2)
       (use sigmoid_borel_measurable sigmoid_pos sigmoid_less_1 in auto)
  show "logit \<in> restrict_space borel {0<..<1} \<rightarrow>\<^sub>M borel"
    by (rule measurable_restrict_space1 [OF logit_borel_measurable])
qed


definition softmax :: "real^'k \<Rightarrow> real^'k" where 
"softmax z = (\<chi> i. exp (z $ i) / (\<Sum> j\<in>UNIV. exp (z $ j)))"  

end
