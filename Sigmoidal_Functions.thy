section \<open>Sigmoidal functions\<close>

theory Sigmoidal_Functions
  imports "HOL-Analysis.Analysis"
begin

text \<open>
  The notions with which the approximation theorems are stated: sigmoidal functions
  (Definition 2.1 of the source), boundedness, and saturation (Lemma 2.1).  Nothing here
  concerns a particular activation, apart from the Heaviside function as an example.
\<close>

subsection \<open>Sigmoidal functions and boundedness\<close>

(* Definition 2.1: sigmoidal function. *)
definition sigmoidal :: "(real \<Rightarrow> real) \<Rightarrow> bool" where
  "sigmoidal f \<equiv> (f \<longlongrightarrow> 1) at_top \<and> (f \<longlongrightarrow> 0) at_bot"

(* Bounded-activation hypothesis of Theorems 2.1-5.4; no separate paper definition number. *)
definition bounded_function :: "(real \<Rightarrow> real) \<Rightarrow> bool" where
  "bounded_function f \<longleftrightarrow> bounded (range f)"

(* The form in which the estimates use boundedness: the supremum of the absolute value exists. *)
lemma bounded_function_bdd_above:
  fixes f :: "real \<Rightarrow> real"
  shows "bounded_function f \<longleftrightarrow> bdd_above (range (\<lambda>x. \<bar>f x\<bar>))"
  unfolding bounded_function_def bounded_iff bdd_above_def by simp

subsection \<open>The Heaviside function\<close>

(* Section 6: Heaviside example (unnumbered). *)
definition heaviside :: "real \<Rightarrow> real" where
  "heaviside x = (if x < 0 then 0 else 1)"

(* Auxiliary for the Heaviside example of Section 6; not separately numbered. *)
lemma heaviside_limit_neg_infinity:
  "(heaviside \<longlongrightarrow> 0) at_bot"
  by(rule tendsto_eventually, subst eventually_at_bot_dense, meson heaviside_def)

(* Auxiliary for the Heaviside example of Section 6; not separately numbered. *)
lemma heaviside_limit_pos_infinity:
  "(heaviside \<longlongrightarrow> 1) at_top"
  by(rule tendsto_eventually, subst eventually_at_top_dense, meson heaviside_def order.asym) 

(* Auxiliary for the Heaviside example of Section 6; not separately numbered. *)
lemma heaviside_is_sigmoidal: "sigmoidal heaviside"
  by (simp add: heaviside_limit_neg_infinity heaviside_limit_pos_infinity sigmoidal_def)

subsection \<open>Saturation\<close>

(* The activation with slope w is within tau of the step function outside (-h, h). *)
definition saturated :: "(real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool" where
  "saturated \<sigma> w h \<tau> \<longleftrightarrow>
     (\<forall>t. h \<le> t \<longrightarrow> \<bar>\<sigma> (w * t) - 1\<bar> \<le> \<tau>) \<and> (\<forall>t. t \<le> - h \<longrightarrow> \<bar>\<sigma> (w * t)\<bar> \<le> \<tau>)"

(* Lemma 2.1: a sigmoidal function is saturated at every distance, for every large slope. *)
lemma sigmoidal_saturated:
  assumes "sigmoidal \<sigma>" and "0 < \<tau>" and "0 < h"
  shows "\<exists>w0>0. \<forall>w\<ge>w0. saturated \<sigma> w h \<tau>"
proof -
  have "eventually (\<lambda>t. \<bar>\<sigma> t - 1\<bar> < \<tau>) at_top"
    using assms(1,2) unfolding sigmoidal_def by (auto simp: tendsto_iff dist_real_def)
  then obtain T where T: "\<And>t. T \<le> t \<Longrightarrow> \<bar>\<sigma> t - 1\<bar> < \<tau>"
    unfolding eventually_at_top_linorder by blast
  have "eventually (\<lambda>t. \<bar>\<sigma> t\<bar> < \<tau>) at_bot"
    using assms(1,2) unfolding sigmoidal_def by (auto simp: tendsto_iff dist_real_def)
  then obtain B where B: "\<And>t. t \<le> B \<Longrightarrow> \<bar>\<sigma> t\<bar> < \<tau>"
    unfolding eventually_at_bot_linorder by blast
  define w0 where "w0 = max 1 (max (T / h) (- B / h))"
  have w0: "0 < w0" unfolding w0_def by simp
  have "saturated \<sigma> w h \<tau>" if w: "w0 \<le> w" for w
  proof -
    have wpos: "0 < w" using w w0 by linarith
    have "T / h \<le> w" "- B / h \<le> w" using w unfolding w0_def by auto
    then have Tw: "T \<le> w * h" and Bw: "- B \<le> w * h"
      using assms(3) by (simp_all add: field_simps)
    show ?thesis
      unfolding saturated_def
    proof (intro conjI allI impI)
      fix t :: real assume "h \<le> t"
      then have "w * h \<le> w * t" using wpos by simp
      then show "\<bar>\<sigma> (w * t) - 1\<bar> \<le> \<tau>" using T[of "w * t"] Tw by linarith
    next
      fix t :: real assume "t \<le> - h"
      then have "w * t \<le> w * (- h)" using wpos by (intro mult_left_mono) auto
      then have "w * t \<le> B" using Bw by simp
      then show "\<bar>\<sigma> (w * t)\<bar> \<le> \<tau>" using B[of "w * t"] by linarith
    qed
  qed
  then show ?thesis using w0 by blast
qed

(* The tolerance of a saturated activation is nonnegative. *)
lemma saturated_tolerance_nonneg:
  assumes "saturated \<sigma> w h \<tau>"
  shows "0 \<le> \<tau>"
proof -
  have "\<bar>\<sigma> (w * h) - 1\<bar> \<le> \<tau>" using assms unfolding saturated_def by simp
  then show ?thesis by linarith
qed

end
