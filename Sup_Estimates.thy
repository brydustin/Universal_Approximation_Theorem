section \<open>A strict supremum bound from a halved pointwise bound\<close>

theory Sup_Estimates
  imports "HOL-Analysis.Analysis"
begin

text \<open>
  A pointwise bound \<open>< \<epsilon>\<close> does not give a supremum \<open>< \<epsilon>\<close>, so the estimates are run at
  \<open>\<epsilon>/2\<close>. Used for Theorems 2.1, 4.1, 5.1, and 5.2.
\<close>

(* Auxiliary for uniform-norm conclusions: retain a strict margin when taking a supremum. *)
lemma strict_sup_from_half_bound:
  fixes F :: "'a \<Rightarrow> real"
  assumes ne: "A \<noteq> {}" and e: "0 < e" and bound: "\<And>x. x \<in> A \<Longrightarrow> F x < e/2"
  shows "Sup (F ` A) < e"
proof -
  have "Sup (F ` A) \<le> e/2"
    by (rule cSup_least) (use ne in simp, use bound in fastforce)
  then show ?thesis using e by linarith
qed

end
