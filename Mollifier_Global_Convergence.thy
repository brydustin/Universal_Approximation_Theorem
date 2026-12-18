section \<open>Convergence of the mollified target in \<open>L\<^sup>p(\<real>\<^sup>d)\<close>\<close>

theory Mollifier_Global_Convergence
  imports "Mollifiers_Lp.Mollifiers"
begin

text \<open>
  \<^bold>\<open>A side theory.\<close> No approximation theorem depends on it, and only the capstone
  theory \<open>Sigmoid_Universal_Approximation\<close> imports it. It can be skipped.

  The approximation theorems use the convergence of the mollified target in \<open>L\<^sup>p\<close> of the
  domain, @{thm [source] mollified_target_Lp}. Here the convergence is shown in \<open>L\<^sup>p\<close> of the
  whole space, for the extension of the target by zero.
\<close>

(* Auxiliary: the smoothed zero extension remains compactly supported. *)
lemma mollified_support:
  fixes f :: "'a::euclidean_space \<Rightarrow> real" and x :: 'a
  assumes k: "0 < k" and fs: "\<And>y. R < norm y \<Longrightarrow> f y = 0"
    and far: "R+1 < norm x"
  shows "convolution (mollifier k) f x = 0"
proof -
  have zero: "\<And>y. mollifier k (x-y)*f y = 0"
  proof -
    fix y::'a
    show "mollifier k (x-y)*f y = 0"
    proof (cases "R < norm y")
      case True then show ?thesis by (simp add: fs)
    next
      case False
      have tri: "norm x \<le> norm (x-y)+norm y"
        using norm_triangle_ineq[of "x-y" y] by simp
      have kd: "1 / real k \<le> 1" using k by simp
      have "1 / real k \<le> norm (x-y)" using tri far False kd by linarith
      then have "mollifier k (x-y) = 0" by (rule mollifier_support[OF k])
      then show ?thesis by simp
    qed
  qed
  show ?thesis unfolding convolution_def by (simp only: zero integral_zero)
qed

(* Auxiliary: a supported function has the same local and global Lp seminorm. *)
lemma Lp_seminorm_supported:
  fixes h :: "'a::euclidean_space \<Rightarrow> real" and S :: "'a set"
  assumes p: "0 < p" and Sm: "S \<in> sets borel"
    and hm: "h \<in> borel_measurable borel" and hs: "\<And>x. x \<notin> S \<Longrightarrow> h x = 0"
  shows "Lp_seminorm p (lebesgue_on S) h = Lp_seminorm p lborel h"
proof -
  have SL: "S \<inter> space lebesgue \<in> sets lebesgue" using Sm by simp
  have hp: "(\<lambda>x. \<bar>h x\<bar> powr p) \<in> borel_measurable lborel" using hm by measurable
  have eq: "(\<lambda>x. indicator S x *\<^sub>R (\<bar>h x\<bar> powr p)) = (\<lambda>x. \<bar>h x\<bar> powr p)"
    by (rule ext) (use p hs in \<open>auto simp: indicator_def\<close>)
  have "(\<integral>x. \<bar>h x\<bar> powr p \<partial>(lebesgue_on S)) =
      (\<integral>x. indicator S x *\<^sub>R (\<bar>h x\<bar> powr p) \<partial>lebesgue)"
    by (rule integral_restrict_space[OF SL])
  also have "\<dots> = (\<integral>x. \<bar>h x\<bar> powr p \<partial>lborel)"
    unfolding eq by (rule integral_completion[OF hp])
  finally show ?thesis unfolding Lp_seminorm_def by simp
qed

(* Convergence of the mollified zero extension in Lp of the whole ambient space. *)
theorem mollifier_global_Lp_convergence:
  fixes f :: "'a::euclidean_space \<Rightarrow> real"
  assumes p: "1 \<le> p" and fm: "f \<in> borel_measurable borel"
    and fi: "integrable lborel f" and fpi: "integrable lborel (\<lambda>x. \<bar>f x\<bar> powr p)"
    and R: "0 \<le> R" and fs: "\<And>x. R < norm x \<Longrightarrow> f x = 0"
  shows "(\<lambda>k. Lp_seminorm p lborel
    (\<lambda>x. convolution (mollifier k) f x-f x)) \<longlonglongrightarrow> 0"
proof -
  let ?S = "cball (0::'a) (R+1)"
  have pp: "0 < p" using p by simp
  have Sm: "?S \<in> sets borel" by simp
  have lim: "(\<lambda>k. Lp_seminorm p (lebesgue_on ?S)
      (\<lambda>x. convolution (mollifier k) f x-f x)) \<longlonglongrightarrow> 0"
    by (rule mollifier_Lp_convergence[OF p fm fi fpi R fs bounded_cball Sm])
  have same: "\<forall>\<^sub>F k in sequentially.
      Lp_seminorm p (lebesgue_on ?S) (\<lambda>x. convolution (mollifier k) f x-f x) =
      Lp_seminorm p lborel (\<lambda>x. convolution (mollifier k) f x-f x)"
    using eventually_gt_at_top[of 0]
  proof eventually_elim
    fix k::nat assume k: "0 < k"
    have cm: "convolution (mollifier k) f \<in> borel_measurable borel"
      by (rule borel_measurable_continuous_onI[OF mollified_continuous[OF fi]])
    have hm: "(\<lambda>x. convolution (mollifier k) f x-f x) \<in> borel_measurable borel"
      using cm fm by measurable
    have hs: "\<And>x. x \<notin> ?S \<Longrightarrow> convolution (mollifier k) f x-f x = 0"
    proof -
      fix x assume x: "x \<notin> ?S"
      have far: "R+1 < norm x" using x by simp
      have fx: "f x = 0" by (rule fs) (use far in linarith)
      show "convolution (mollifier k) f x-f x = 0"
        by (simp add: mollified_support[OF k fs far] fx)
    qed
    show "Lp_seminorm p (lebesgue_on ?S) (\<lambda>x. convolution (mollifier k) f x-f x) =
      Lp_seminorm p lborel (\<lambda>x. convolution (mollifier k) f x-f x)"
      by (rule Lp_seminorm_supported[OF pp Sm hm hs])
  qed
  show ?thesis by (rule Lim_transform_eventually[OF lim same])
qed

(* Whole-space Lp convergence to the original completed-Lebesgue zero extension. *)
theorem mollified_target_global_Lp:
  fixes S :: "'a::euclidean_space set" and f :: "'a \<Rightarrow> real"
  assumes p: "1 \<le> p" and Sb: "bounded S" and Sm: "S \<in> sets borel"
    and fm: "f \<in> borel_measurable (lebesgue_on S)"
    and fpi: "integrable (lebesgue_on S) (\<lambda>x. \<bar>f x\<bar> powr p)"
  shows "\<And>k. 0 < k \<Longrightarrow> integrable lebesgue
      (\<lambda>x. \<bar>mollified_target S f k x-zero_extension S f x\<bar> powr p)"
    "(\<lambda>k. Lp_seminorm p lebesgue
      (\<lambda>x. mollified_target S f k x-zero_extension S f x)) \<longlonglongrightarrow> 0"
proof -
  obtain F R where Fm: "F \<in> borel_measurable borel" and Fi: "integrable lborel F"
    and Fpi: "integrable lborel (\<lambda>x. \<bar>F x\<bar> powr p)"
    and R: "0 \<le> R" and Fs: "\<And>x. R < norm x \<Longrightarrow> F x = 0"
    and conv: "\<And>k. mollified_target S f k = convolution (mollifier k) F"
    and Zm: "zero_extension S f \<in> borel_measurable lebesgue"
    and Zeq: "AE x in lebesgue. zero_extension S f x = F x"
    using zero_extension_representative[OF p Sb Sm fm fpi] by blast
  have cm: "\<And>k. convolution (mollifier k) F \<in> borel_measurable borel"
    by (rule borel_measurable_continuous_onI[OF mollified_continuous[OF Fi]])
  have cmL: "\<And>k. convolution (mollifier k) F \<in> borel_measurable lebesgue"
    by (rule measurable_completion) (use cm in measurable)
  have FmL: "F \<in> borel_measurable lebesgue"
    by (rule measurable_completion) (use Fm in measurable)
  show "\<And>k. 0 < k \<Longrightarrow> integrable lebesgue
      (\<lambda>x. \<bar>mollified_target S f k x-zero_extension S f x\<bar> powr p)"
  proof -
    fix k::nat assume k: "0 < k"
    have ci: "integrable lborel (\<lambda>x. \<bar>convolution (mollifier k) F x\<bar> powr p)"
      by (rule mollified_Lp_bounds(1)[OF k p Fi Fpi])
    have di: "integrable lborel (\<lambda>x. \<bar>convolution (mollifier k) F x-F x\<bar> powr p)"
      by (rule Lp_diff_integrable[OF p _ _ ci Fpi]) (use cm Fm in measurable)
    have dm: "(\<lambda>x. \<bar>convolution (mollifier k) F x-F x\<bar> powr p)
        \<in> borel_measurable lborel" using cm Fm by measurable
    have diL: "integrable lebesgue (\<lambda>x. \<bar>convolution (mollifier k) F x-F x\<bar> powr p)"
      using di by (simp only: integrable_completion[OF dm])
    show "integrable lebesgue (\<lambda>x. \<bar>mollified_target S f k x-zero_extension S f x\<bar> powr p)"
      unfolding conv by (rule integrable_cong_AE_imp[OF diL])
        (use cmL Zm in measurable, use Zeq in eventually_elim, simp)
  qed
  have same: "\<And>k. Lp_seminorm p lebesgue
      (\<lambda>x. mollified_target S f k x-zero_extension S f x) =
      Lp_seminorm p lborel (\<lambda>x. convolution (mollifier k) F x-F x)"
  proof -
    fix k::nat
    have eq: "(\<integral>x. \<bar>convolution (mollifier k) F x-zero_extension S f x\<bar> powr p \<partial>lebesgue) =
      (\<integral>x. \<bar>convolution (mollifier k) F x-F x\<bar> powr p \<partial>lebesgue)"
      by (rule Bochner_Integration.integral_cong_AE)
         (use cmL Zm in measurable, use cmL FmL in measurable,
          use Zeq in eventually_elim, simp)
    have dm: "(\<lambda>x. \<bar>convolution (mollifier k) F x-F x\<bar> powr p)
        \<in> borel_measurable lborel" using cm Fm by measurable
    show "Lp_seminorm p lebesgue (\<lambda>x. mollified_target S f k x-zero_extension S f x) =
      Lp_seminorm p lborel (\<lambda>x. convolution (mollifier k) F x-F x)"
      unfolding conv Lp_seminorm_def by (simp only: eq integral_completion[OF dm])
  qed
  show "(\<lambda>k. Lp_seminorm p lebesgue
      (\<lambda>x. mollified_target S f k x-zero_extension S f x)) \<longlonglongrightarrow> 0"
    unfolding same by (rule mollifier_global_Lp_convergence[OF p Fm Fi Fpi R Fs])
qed

end
