section \<open>The logistic function as an embedding of the line into the unit interval\<close>

theory Sigmoid_Embedding
  imports Sigmoid_Definition
begin

text \<open>
  \<^bold>\<open>A side theory.\<close> No approximation theorem depends on it, and only the capstone
  theory \<open>Sigmoid_Universal_Approximation\<close> imports it. It can be skipped.

  It records the elementary structure of the logistic function that Mathlib also proves.
  \<open>\<sigma>\<close> is strictly increasing with \<open>\<sigma>(0) = 1/2\<close>. It is a bijection from \<open>\<real>\<close> onto
  \<open>(0,1)\<close>, an order isomorphism, a homeomorphism, and an isomorphism of measurable spaces.
  Its inverse is the logit function \<open>ln (p / (1 - p))\<close> on \<open>(0,1)\<close>.

  The facts about \<open>\<sigma>\<close> that the approximation theorems use are in \<open>Sigmoid_Definition\<close>
  and \<open>Asymptotic_Qualitative_Properties\<close>.
\<close>

subsection \<open>Order\<close>

text \<open>The sigmoid function is strictly increasing.\<close>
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

lemma sigmoid_at_zero: "sigmoid (0::real) = 1/2"
  by (simp add: sigmoid_def)

subsection \<open>The inverse\<close>

definition logit :: "real \<Rightarrow> real" where
  "logit p = (if 0 < p \<and> p < 1 then ln (p / (1 - p)) else undefined)"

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

lemma logit_sigmoid_comp:
  "logit (sigmoid p ) = p"
proof -
  have e: "0 < 1 + exp p" by (simp add: add_pos_pos)
  have "sigmoid p / (1 - sigmoid p) = exp p"
    unfolding sigmoid_def using e by (simp add: field_simps)
  then show ?thesis using sigmoid_pos[of p] sigmoid_less_1[of p] by (simp add: logit_def)
qed

lemma sigmoid_inj: "inj (sigmoid :: real \<Rightarrow> real)"
  by (rule inj_on_inverseI [where g = logit]) (rule logit_sigmoid_comp)

lemma sigmoid_bij_betw: "bij_betw (sigmoid :: real \<Rightarrow> real) UNIV {0<..<1}"
  by (rule bij_betw_byWitness [where f' = logit])
     (auto simp: logit_sigmoid_comp sigmoid_logit_comp sigmoid_pos sigmoid_less_1)

lemma logit_bij_betw: "bij_betw logit {0<..<1} UNIV"
  by (rule bij_betw_byWitness [where f' = sigmoid])
     (auto simp: logit_sigmoid_comp sigmoid_logit_comp sigmoid_pos sigmoid_less_1)

lemma sigmoid_range_eq: "range (sigmoid :: real \<Rightarrow> real) = {0<..<1}"
  using sigmoid_bij_betw by (simp add: bij_betw_def)

text \<open>Order isomorphism: both directions are strictly increasing.\<close>

lemma strict_mono_sigmoid: "strict_mono (sigmoid :: real \<Rightarrow> real)"
  by (rule strict_monoI) (rule sigmoid_strictly_increasing)

lemma sigmoid_less_iff: "sigmoid (x::real) < sigmoid y \<longleftrightarrow> x < y"
  by (simp add: strict_mono_less strict_mono_sigmoid)

lemma logit_continuous_on: "continuous_on {0<..<1} logit"
proof -
  have "continuous_on {0<..<1} (\<lambda>p::real. ln (p / (1 - p)))"
    by (intro continuous_intros) auto
  moreover have "\<And>p::real. p \<in> {0<..<1} \<Longrightarrow> ln (p / (1 - p)) = logit p"
    by (simp add: logit_def)
  ultimately show ?thesis by (rule continuous_on_eq)
qed

theorem sigmoid_homeomorphism: "homeomorphism UNIV {0<..<1} sigmoid logit"
  unfolding homeomorphism_def
  using sigmoid_continuous_on logit_continuous_on sigmoid_bij_betw logit_bij_betw
  by (auto simp: logit_sigmoid_comp sigmoid_logit_comp bij_betw_def)

text \<open>
  Measurable in both directions, with the subspace \<open>\<sigma>\<close>-algebra on \<open>(0,1)\<close>.
\<close>

lemma logit_borel_measurable: "logit \<in> borel_measurable borel"
  unfolding logit_def by measurable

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

end
