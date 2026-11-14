section \<open>Restriction, zero extension and almost-everywhere representatives\<close>

theory Lp_Restriction
  imports Lp_Inequalities
begin

text \<open>
  Lebesgue measure on a set \<open>S\<close>, \<open>lebesgue_on S = restrict_space (completion lborel) S\<close>,
  compared with \<open>lborel\<close>.  Restriction is multiplication by an indicator, completion does not
  change the integral of a Borel function, and the zero extension of an \<open>L\<^sup>p(S)\<close> function is in
  \<open>L\<^sup>p\<close> of the whole space.  A function that is measurable for \<open>lebesgue_on S\<close> agrees almost
  everywhere on \<open>S\<close> with a Borel function, and its \<open>L\<^sup>p\<close> integrability does not change.
\<close>

subsection \<open>Restriction and zero extension\<close>

(* Measurability of |h|^p restricted to S by an indicator. *)
lemma powr_indicator_measurable:
  fixes h :: "'a::euclidean_space \<Rightarrow> real" and p :: real and S :: "'a set"
  assumes p_pos: "0 < p"
  assumes S_meas: "S \<in> sets borel"
  assumes h_meas: "h \<in> borel_measurable borel"
  shows "(\<lambda>x. indicat_real S x *\<^sub>R \<bar>h x\<bar> powr p) \<in> borel_measurable lborel"
proof -
  have h_meas': "h \<in> borel_measurable lborel"
    using h_meas measurable_cong_sets[OF sets_lborel refl] by simp
  have hp: "(\<lambda>x. \<bar>h x\<bar> powr p) \<in> borel_measurable lborel"
    by (rule abs_powr_measurable[OF p_pos h_meas'])
  have S_l: "S \<in> sets lborel" using S_meas by simp
  show ?thesis using hp S_l by measurable
qed

(* Integrability of |h|^p restricted to S by an indicator. *)
lemma powr_indicator_integrable:
  fixes h :: "'a::euclidean_space \<Rightarrow> real" and p :: real and S :: "'a set"
  assumes p_pos: "0 < p"
  assumes S_meas: "S \<in> sets borel"
  assumes h_meas: "h \<in> borel_measurable borel"
  assumes h_int: "integrable lborel (\<lambda>x. \<bar>h x\<bar> powr p)"
  shows "integrable lborel (\<lambda>x. indicat_real S x *\<^sub>R \<bar>h x\<bar> powr p)"
proof -
  have meas: "(\<lambda>x. indicat_real S x *\<^sub>R \<bar>h x\<bar> powr p) \<in> borel_measurable lborel"
    by (rule powr_indicator_measurable[OF p_pos S_meas h_meas])
  show ?thesis
  proof (rule Bochner_Integration.integrable_bound[OF h_int meas])
    show "AE x in lborel. norm (indicat_real S x *\<^sub>R \<bar>h x\<bar> powr p) \<le> norm (\<bar>h x\<bar> powr p)"
      by (intro AE_I2) (simp add: indicator_def)
  qed
qed

(* Integrability on lborel gives integrability on lebesgue_on S. *)
lemma integrable_powr_restrict_gen:
  fixes h :: "'a::euclidean_space \<Rightarrow> real" and p :: real and S :: "'a set"
  assumes p_pos: "0 < p"
  assumes S_meas: "S \<in> sets borel"
  assumes h_meas: "h \<in> borel_measurable borel"
  assumes h_int: "integrable lborel (\<lambda>x. \<bar>h x\<bar> powr p)"
  shows "integrable (lebesgue_on S) (\<lambda>x. \<bar>h x\<bar> powr p)"
proof -
  have meas: "(\<lambda>x. indicat_real S x *\<^sub>R \<bar>h x\<bar> powr p) \<in> borel_measurable lborel"
    by (rule powr_indicator_measurable[OF p_pos S_meas h_meas])
  have i1: "integrable lborel (\<lambda>x. indicat_real S x *\<^sub>R \<bar>h x\<bar> powr p)"
    by (rule powr_indicator_integrable[OF p_pos S_meas h_meas h_int])
  have i2: "integrable lebesgue (\<lambda>x. indicat_real S x *\<^sub>R \<bar>h x\<bar> powr p)"
    using i1 meas by (simp only: integrable_completion)
  have S_leb: "S \<inter> space lebesgue \<in> sets lebesgue"
    using S_meas by simp
  show ?thesis using i2 S_leb by (simp only: integrable_restrict_space)
qed

(* The seminorm on S is at most the seminorm on the whole space. *)
lemma Lp_seminorm_restrict_le:
  fixes h :: "'a::euclidean_space \<Rightarrow> real" and p :: real and S :: "'a set"
  assumes p_pos: "0 < p"
  assumes S_meas: "S \<in> sets borel"
  assumes h_meas: "h \<in> borel_measurable borel"
  assumes h_int: "integrable lborel (\<lambda>x. \<bar>h x\<bar> powr p)"
  shows "Lp_seminorm p (lebesgue_on S) h \<le> Lp_seminorm p lborel h"
proof -
  have meas: "(\<lambda>x. indicat_real S x *\<^sub>R \<bar>h x\<bar> powr p) \<in> borel_measurable lborel"
    by (rule powr_indicator_measurable[OF p_pos S_meas h_meas])
  have i1: "integrable lborel (\<lambda>x. indicat_real S x *\<^sub>R \<bar>h x\<bar> powr p)"
    by (rule powr_indicator_integrable[OF p_pos S_meas h_meas h_int])
  have S_leb: "S \<inter> space lebesgue \<in> sets lebesgue"
    using S_meas by simp
  have restr: "(\<integral>x. \<bar>h x\<bar> powr p \<partial>(lebesgue_on S))
             = (\<integral>x. indicat_real S x *\<^sub>R \<bar>h x\<bar> powr p \<partial>lborel)"
  proof -
    have "(\<integral>x. \<bar>h x\<bar> powr p \<partial>(lebesgue_on S))
        = (\<integral>x. indicat_real S x *\<^sub>R \<bar>h x\<bar> powr p \<partial>lebesgue)"
      by (rule integral_restrict_space) (rule S_leb)
    also have "\<dots> = (\<integral>x. indicat_real S x *\<^sub>R \<bar>h x\<bar> powr p \<partial>lborel)"
      by (rule integral_completion[OF meas])
    finally show ?thesis .
  qed
  have le_int: "(\<integral>x. indicat_real S x *\<^sub>R \<bar>h x\<bar> powr p \<partial>lborel)
              \<le> (\<integral>x. \<bar>h x\<bar> powr p \<partial>lborel)"
  proof (rule integral_mono_AE[OF i1 h_int])
    show "AE x in lborel. indicat_real S x *\<^sub>R \<bar>h x\<bar> powr p \<le> \<bar>h x\<bar> powr p"
      by (intro AE_I2) (simp add: indicator_def)
  qed
  have nonneg: "0 \<le> (\<integral>x. indicat_real S x *\<^sub>R \<bar>h x\<bar> powr p \<partial>lborel)"
    by (rule integral_nonneg_AE) (simp add: indicator_def)
  show ?thesis
    unfolding Lp_seminorm_def restr
    using nonneg le_int p_pos by (intro powr_mono2) auto
qed

(* The zero extension of an L^p(S) function is in L^p of the whole space. *)
lemma integrable_powr_zero_extension_gen:
  fixes f :: "'a::euclidean_space \<Rightarrow> real" and p :: real and S :: "'a set"
  assumes p_pos: "0 < p"
  assumes S_meas: "S \<in> sets borel"
  assumes f_meas: "f \<in> borel_measurable borel"
  assumes f_int: "integrable (lebesgue_on S) (\<lambda>x. \<bar>f x\<bar> powr p)"
  shows "integrable lborel (\<lambda>x. \<bar>(if x \<in> S then f x else 0)\<bar> powr p)"
proof -
  have meas: "(\<lambda>x. indicat_real S x *\<^sub>R \<bar>f x\<bar> powr p) \<in> borel_measurable lborel"
    by (rule powr_indicator_measurable[OF p_pos S_meas f_meas])
  have S_leb: "S \<inter> space lebesgue \<in> sets lebesgue"
    using S_meas by simp
  have i1: "integrable lebesgue (\<lambda>x. indicat_real S x *\<^sub>R \<bar>f x\<bar> powr p)"
    using f_int S_leb by (simp only: integrable_restrict_space)
  have i2: "integrable lborel (\<lambda>x. indicat_real S x *\<^sub>R \<bar>f x\<bar> powr p)"
    using i1 meas by (simp only: integrable_completion)
  have eq: "(\<lambda>x. \<bar>(if x \<in> S then f x else 0)\<bar> powr p)
          = (\<lambda>x. indicat_real S x *\<^sub>R \<bar>f x\<bar> powr p)"
    using p_pos by (simp add: fun_eq_iff indicator_def)
  show ?thesis using i2 eq by simp
qed

(* A Borel representative, almost everywhere on S. *)
lemma Lp_borel_representative_on:
  fixes f :: "'a::euclidean_space \<Rightarrow> real"
  assumes S: "S \<in> sets borel"
  assumes meas: "f \<in> borel_measurable (lebesgue_on S)"
  obtains g where "g \<in> borel_measurable borel"
    "AE x in lebesgue_on S. f x = g x"
proof -
  have S_leb: "S \<inter> space lebesgue \<in> sets lebesgue"
    using S by simp
  have F_meas: "(\<lambda>x. indicator S x *\<^sub>R f x) \<in> borel_measurable lebesgue"
    using meas borel_measurable_restrict_space_iff[OF S_leb, of f] by simp
  obtain g where g_meas: "g \<in> borel_measurable lborel"
    and eq: "AE x in lborel. indicator S x *\<^sub>R f x = g x"
    using completion_ex_borel_measurable_real[OF F_meas] by blast
  have g_borel: "g \<in> borel_measurable borel"
    using g_meas by (simp only: measurable_cong_sets[OF sets_lborel refl])
  have eq_leb: "AE x in lebesgue. indicator S x *\<^sub>R f x = g x"
    using eq by (rule AE_completion)
  have eq_S: "AE x in lebesgue_on S. f x = g x"
    unfolding AE_restrict_space_iff[OF S_leb]
    using eq_leb by eventually_elim (auto simp: indicator_def)
  show thesis using that[OF g_borel eq_S] .
qed

(* L^p integrability passes to a function equal almost everywhere. *)
lemma Lp_representative_integrable:
  fixes f g :: "'a \<Rightarrow> real"
  assumes int: "integrable M (\<lambda>x. \<bar>f x\<bar> powr p)"
    and gm: "g \<in> borel_measurable M"
    and eq: "AE x in M. f x = g x"
  shows "integrable M (\<lambda>x. \<bar>g x\<bar> powr p)"
  by (rule integrable_cong_AE_imp[OF int])
     (use gm in measurable, use eq in eventually_elim, simp)

end
