section \<open>Density of continuous functions in \<open>L\<^sup>p\<close>\<close>

theory Lp_Density
  imports Lp_Inequalities
begin

text \<open>
  Continuous functions are dense in \<open>L\<^sup>p\<close> of a Euclidean space (\<open>continuous_dense_Lp\<close>).  The
  proof reduces the statement to the case \<open>p = 1\<close>, which \<open>HOL-Analysis\<close> provides as
  \<open>absolutely_integrable_approximate_continuous\<close>.  A function in \<open>L\<^sup>p\<close> is first truncated to a
  bounded function with compact support, by dominated convergence.  The \<open>L\<^sup>1\<close> approximation of
  the truncation, clipped to the same bound, is close in \<open>L\<^sup>p\<close> as well, because
  \<open>t\<^sup>p \<le> C\<^sup>p\<^sup>-\<^sup>1 t\<close> for \<open>0 \<le> t \<le> C\<close>.

  The theory also defines a continuous tent function that is one on a compact set and vanishes
  away from it.  The proof of convergence of mollifiers in \<^file>\<open>Mollifiers.thy\<close> uses it to
  give the continuous approximants compact support.
\<close>

subsection \<open>A continuous tent function\<close>

(* A continuous function that is one on K and vanishes at distance d from K. *)
definition tent :: "'a::euclidean_space set \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" where
  "tent K d x = max 0 (1 - setdist {x} K / d)"

(* The tent function is nonnegative. *)
lemma tent_nonneg: "0 \<le> tent K d x"
  unfolding tent_def by simp

(* The tent function is at most one. *)
lemma tent_le_one:
  assumes d_pos: "0 < d"
  shows "tent K d x \<le> 1"
proof -
  have "0 \<le> setdist {x} K / d" using d_pos by simp
  then show ?thesis unfolding tent_def by simp
qed

(* The tent function is continuous. *)
lemma tent_continuous:
  assumes d_pos: "0 < d"
  shows "continuous_on UNIV (tent K d)"
  unfolding tent_def
  by (intro continuous_intros continuous_on_setdist) (use d_pos in auto)

(* The tent function is one on K. *)
lemma tent_eq_one:
  assumes xK: "x \<in> K"
  shows "tent K d x = 1"
proof -
  have "setdist {x} K = 0" by (rule setdist_eq_0I[OF singletonI xK])
  then show ?thesis unfolding tent_def by simp
qed

(* Where the tent function is nonzero, the point is within d of K. *)
lemma tent_near:
  fixes K :: "'a::euclidean_space set"
  assumes K_compact: "compact K" and K_ne: "K \<noteq> {}" and d_pos: "0 < d"
    and ne: "tent K d x \<noteq> 0"
  shows "\<exists>y\<in>K. dist x y < d"
proof -
  have pos: "0 < 1 - setdist {x} K / d"
  proof (rule ccontr)
    assume "\<not> 0 < 1 - setdist {x} K / d"
    then have "tent K d x = 0" unfolding tent_def by simp
    with ne show False by simp
  qed
  then have "setdist {x} K / d < 1" by simp
  then have lt: "setdist {x} K < d"
    using d_pos by (simp add: divide_less_eq)
  obtain y where yK: "y \<in> K" and y_eq: "setdist {x} K = infdist y {x}"
    using setdist_attains_inf[OF K_compact K_ne] by blast
  have dxy_eq: "dist x y = setdist {x} K"
    using y_eq by (simp add: dist_commute)
  show ?thesis
  proof (rule bexI[of _ y])
    show "dist x y < d" using dxy_eq lt by simp
    show "y \<in> K" using yK .
  qed
qed

(* The tent function vanishes far from a bounded K. *)
lemma tent_eq_zero_far:
  fixes K :: "'a::euclidean_space set"
  assumes K_compact: "compact K" and K_ne: "K \<noteq> {}" and d_pos: "0 < d"
    and R0: "\<And>y. y \<in> K \<Longrightarrow> norm y \<le> R0" and far: "R0 + d < norm x"
  shows "tent K d x = 0"
proof (rule ccontr)
  assume ne: "tent K d x \<noteq> 0"
  obtain y where yK: "y \<in> K" and dxy: "dist x y < d"
    using tent_near[OF K_compact K_ne d_pos ne] by blast
  have "norm x = norm (y + (x - y))" by simp
  also have "\<dots> \<le> norm y + norm (x - y)" by (rule norm_triangle_ineq)
  also have "\<dots> \<le> R0 + norm (x - y)" using R0[OF yK] by simp
  also have "\<dots> < R0 + d" using dxy by (simp add: dist_norm)
  finally show False using far by simp
qed

subsection \<open>Density\<close>

(* Auxiliary: truncating a value to [-B, B] moves it towards zero. *)
lemma clip_abs_diff_le: "0 \<le> B \<Longrightarrow> \<bar>max (- B) (min B t) - t\<bar> \<le> \<bar>t\<bar>"
  for B t :: real by (auto simp: max_def min_def)

(* Auxiliary: truncation to [-B, B] is 1-Lipschitz and fixes the values in [-B, B]. *)
lemma clip_abs_diff_le_of_bounded: "\<bar>s\<bar> \<le> B \<Longrightarrow> \<bar>s - max (- B) (min B t)\<bar> \<le> \<bar>s - t\<bar>"
  for B s t :: real by (auto simp: max_def min_def)

(* Auxiliary: for 0 <= t <= C and p >= 1, t^p <= C^(p-1) t. *)
lemma powr_le_powr_minus_one_mult:
  fixes t C p :: real
  assumes t: "0 \<le> t" "t \<le> C" and p: "1 \<le> p"
  shows "t powr p \<le> C powr (p - 1) * t"
proof (cases "t = 0")
  case True
  then show ?thesis using p by simp
next
  case False
  then have tpos: "0 < t" using t by simp
  have "t powr p = t powr (p - 1) * t" using tpos by (simp add: powr_diff powr_one_gt_zero_iff)
  also have "\<dots> \<le> C powr (p - 1) * t"
    using tpos t p by (intro mult_right_mono powr_mono2) auto
  finally show ?thesis .
qed

(* Auxiliary: a small integral of |h|^p gives a small seminorm. *)
lemma Lp_seminorm_less:
  assumes p: "1 \<le> p" and e: "0 < e" and lt: "(\<integral>x. \<bar>h x\<bar> powr p \<partial>M) < e powr p"
  shows "Lp_seminorm p M h < e"
proof -
  have nn: "0 \<le> (\<integral>x. \<bar>h x\<bar> powr p \<partial>M)" by (intro Bochner_Integration.integral_nonneg) simp
  have "Lp_seminorm p M h = (\<integral>x. \<bar>h x\<bar> powr p \<partial>M) powr (1 / p)" by (simp add: Lp_seminorm_def)
  also have "\<dots> < (e powr p) powr (1 / p)"
    using p nn lt by (intro powr_less_mono2) auto
  also have "\<dots> = e" using p e by (simp add: powr_powr)
  finally show ?thesis .
qed

(* Continuous functions are dense in L^p of a Euclidean space. *)
theorem continuous_dense_Lp:
  fixes f :: "'a::euclidean_space \<Rightarrow> real" and p e :: real
  assumes p: "1 \<le> p"
  assumes fm: "f \<in> borel_measurable borel"
  assumes fi: "integrable lborel (\<lambda>x. \<bar>f x\<bar> powr p)"
  assumes e: "0 < e"
  shows "\<exists>g. continuous_on UNIV g
       \<and> integrable lborel (\<lambda>x. \<bar>g x - f x\<bar> powr p)
       \<and> Lp_seminorm p lborel (\<lambda>x. g x - f x) < e"
proof -
  have p0: "0 < p" using p by simp
  have e2: "0 < e / 2" using e by simp
  define T where "T n x = indicator (cball 0 (real n)) x * max (- real n) (min (real n) (f x))"
    for n :: nat and x :: 'a
  have Tm: "T n \<in> borel_measurable borel" for n
  proof -
    have "cball (0::'a) (real n) \<in> sets borel" by (rule borel_closed) simp
    then have "indicator (cball (0::'a) (real n)) \<in> borel_measurable borel"
      by (rule borel_measurable_indicator)
    moreover have "(\<lambda>x. max (- real n) (min (real n) (f x))) \<in> borel_measurable borel"
      by (intro borel_measurable_max borel_measurable_min borel_measurable_const fm)
    ultimately show ?thesis unfolding T_def by (rule borel_measurable_times)
  qed
  have Tdom: "\<bar>T n x - f x\<bar> \<le> \<bar>f x\<bar>" for n x
    unfolding T_def by (cases "x \<in> cball 0 (real n)") (auto intro: clip_abs_diff_le)
  have Tlim: "(\<lambda>n. \<bar>T n x - f x\<bar> powr p) \<longlonglongrightarrow> 0" for x
  proof (rule tendsto_eventually)
    obtain n0 :: nat where n0: "max (norm x) \<bar>f x\<bar> \<le> real n0" using real_arch_simple by blast
    have "\<bar>T n x - f x\<bar> powr p = 0" if "n0 \<le> n" for n
    proof -
      have "real n0 \<le> real n" using that by simp
      then have "x \<in> cball 0 (real n)" "\<bar>f x\<bar> \<le> real n" using n0 by auto
      then have "T n x = f x" unfolding T_def by (auto simp: max_def min_def)
      then show ?thesis by simp
    qed
    then show "eventually (\<lambda>n. \<bar>T n x - f x\<bar> powr p = 0) sequentially"
      unfolding eventually_sequentially by blast
  qed
  have sm: "(\<lambda>x. \<bar>T n x - f x\<bar> powr p) \<in> borel_measurable lborel" for n
    using Tm[of n] fm by simp
  have bd: "AE x in lborel. norm (\<bar>T n x - f x\<bar> powr p) \<le> \<bar>f x\<bar> powr p" for n
    using Tdom p0 by (auto intro!: powr_mono2)
  have lim: "AE x in lborel. (\<lambda>n. \<bar>T n x - f x\<bar> powr p) \<longlonglongrightarrow> (0::real)"
    using Tlim by simp
  have zm: "(\<lambda>x. 0::real) \<in> borel_measurable lborel" by simp
  have conv: "(\<lambda>n. \<integral>x. \<bar>T n x - f x\<bar> powr p \<partial>lborel) \<longlonglongrightarrow> 0"
    using integral_dominated_convergence[OF zm sm fi lim bd] by simp
  have "eventually (\<lambda>n. (\<integral>x. \<bar>T n x - f x\<bar> powr p \<partial>lborel) < (e / 2) powr p) sequentially"
    using conv e2 by (intro order_tendstoD) auto
  then obtain n where n: "(\<integral>x. \<bar>T n x - f x\<bar> powr p \<partial>lborel) < (e / 2) powr p"
    by (auto simp: eventually_sequentially)
  define h where "h = T n"
  define B where "B = real n + 1"
  have B0: "0 < B" unfolding B_def by simp
  have hm: "h \<in> borel_measurable borel" unfolding h_def by (rule Tm)
  have hB: "\<bar>h x\<bar> \<le> B" for x
    unfolding h_def T_def B_def by (auto simp: indicator_def max_def min_def)
  have hsupp: "\<bar>h x\<bar> \<le> B * indicator (cball 0 (real n)) x" for x
    unfolding h_def T_def B_def by (auto simp: indicator_def max_def min_def)
  have hi: "integrable lborel h"
  proof (rule Bochner_Integration.integrable_bound[where f = "\<lambda>x::'a. B * indicator (cball 0 (real n)) x"])
    show "integrable lborel (\<lambda>x::'a. B * indicator (cball 0 (real n)) x)"
      using emeasure_lborel_cball_finite[of "0::'a" "real n"]
      by (intro integrable_mult_right integrable_real_indicator) auto
    show "h \<in> borel_measurable lborel" using hm by simp
    show "AE x in lborel. norm (h x) \<le> norm (B * indicator (cball 0 (real n)) x)"
      using hsupp B0 by (auto simp: indicator_def)
  qed
  have hf: "integrable lborel (\<lambda>x. \<bar>h x - f x\<bar> powr p)"
  proof (rule Bochner_Integration.integrable_bound[where f = "\<lambda>x. \<bar>f x\<bar> powr p"])
    show "integrable lborel (\<lambda>x. \<bar>f x\<bar> powr p)" by (rule fi)
    show "(\<lambda>x. \<bar>h x - f x\<bar> powr p) \<in> borel_measurable lborel" using hm fm by measurable
    show "AE x in lborel. norm (\<bar>h x - f x\<bar> powr p) \<le> norm (\<bar>f x\<bar> powr p)"
      using Tdom p0 unfolding h_def by (auto intro!: powr_mono2)
  qed
  have hf_small: "Lp_seminorm p lborel (\<lambda>x. h x - f x) < e / 2"
    by (rule Lp_seminorm_less[OF p e2]) (use n in \<open>simp add: h_def\<close>)
  define \<delta> where "\<delta> = (e / 2) powr p / (2 * B) powr (p - 1)"
  have \<delta>0: "0 < \<delta>" unfolding \<delta>_def using e2 B0 by simp
  have h_abs: "h absolutely_integrable_on UNIV"
  proof -
    have "integrable lebesgue h" using hi hm by (simp add: integrable_completion)
    then show ?thesis by (simp add: set_integrable_def)
  qed
  obtain g0 where g0i: "g0 absolutely_integrable_on UNIV" and g0c: "continuous_on UNIV g0"
    and small: "norm (integral UNIV (\<lambda>x. norm (h x - g0 x))) < \<delta>"
    using absolutely_integrable_approximate_continuous[OF _ h_abs \<delta>0] by auto
  have g0m: "g0 \<in> borel_measurable borel" using g0c by (rule borel_measurable_continuous_onI)
  have dm: "(\<lambda>x. \<bar>h x - g0 x\<bar>) \<in> borel_measurable borel" using hm g0m by measurable
  then have dml: "(\<lambda>x. \<bar>h x - g0 x\<bar>) \<in> borel_measurable lborel" by simp
  have g0_leb: "integrable lebesgue g0" using g0i by (simp add: set_integrable_def)
  have d_lborel: "integrable lborel (\<lambda>x. \<bar>h x - g0 x\<bar>)"
  proof -
    have "integrable lebesgue (\<lambda>x. \<bar>h x - g0 x\<bar>)"
      using h_abs g0_leb by (intro integrable_abs integrable_diff) (auto simp: set_integrable_def)
    then show ?thesis using integrable_completion[OF dml] by simp
  qed
  have int_eq: "integral UNIV (\<lambda>x. norm (h x - g0 x)) = (\<integral>x. \<bar>h x - g0 x\<bar> \<partial>lborel)"
  proof -
    have "integrable lebesgue (\<lambda>x. \<bar>h x - g0 x\<bar>)"
      using d_lborel integrable_completion[OF dml] by simp
    then have "integral UNIV (\<lambda>x. \<bar>h x - g0 x\<bar>) = (\<integral>x. \<bar>h x - g0 x\<bar> \<partial>lebesgue)"
      by (rule integral_lebesgue)
    also have "\<dots> = (\<integral>x. \<bar>h x - g0 x\<bar> \<partial>lborel)"
      by (rule integral_completion[OF dml])
    finally show ?thesis by simp
  qed
  have d_small: "(\<integral>x. \<bar>h x - g0 x\<bar> \<partial>lborel) < \<delta>"
  proof -
    have "0 \<le> (\<integral>x. \<bar>h x - g0 x\<bar> \<partial>lborel)" by (intro Bochner_Integration.integral_nonneg) simp
    then show ?thesis using small unfolding int_eq by simp
  qed
  define g where "g x = max (- B) (min B (g0 x))" for x
  have gc: "continuous_on UNIV g" unfolding g_def by (intro continuous_intros g0c)
  have gm: "g \<in> borel_measurable borel" using gc by (rule borel_measurable_continuous_onI)
  have gh_le: "\<bar>g x - h x\<bar> \<le> \<bar>h x - g0 x\<bar>" for x
    using clip_abs_diff_le_of_bounded[OF hB[of x], of "g0 x"] unfolding g_def by (simp add: abs_minus_commute)
  have gh_bd: "\<bar>g x - h x\<bar> \<le> 2 * B" for x
    using hB[of x] unfolding g_def by (auto simp: max_def min_def abs_le_iff)
  have pt: "\<bar>g x - h x\<bar> powr p \<le> (2 * B) powr (p - 1) * \<bar>h x - g0 x\<bar>" for x
  proof -
    have "\<bar>g x - h x\<bar> powr p \<le> (2 * B) powr (p - 1) * \<bar>g x - h x\<bar>"
      by (rule powr_le_powr_minus_one_mult[OF abs_ge_zero gh_bd p])
    also have "\<dots> \<le> (2 * B) powr (p - 1) * \<bar>h x - g0 x\<bar>"
      by (intro mult_left_mono gh_le) simp
    finally show ?thesis .
  qed
  have gh: "integrable lborel (\<lambda>x. \<bar>g x - h x\<bar> powr p)"
  proof (rule Bochner_Integration.integrable_bound[where f = "\<lambda>x. (2 * B) powr (p - 1) * \<bar>h x - g0 x\<bar>"])
    show "integrable lborel (\<lambda>x. (2 * B) powr (p - 1) * \<bar>h x - g0 x\<bar>)"
      by (intro integrable_mult_right d_lborel)
    show "(\<lambda>x. \<bar>g x - h x\<bar> powr p) \<in> borel_measurable lborel" using gm hm by measurable
    show "AE x in lborel. norm (\<bar>g x - h x\<bar> powr p) \<le> norm ((2 * B) powr (p - 1) * \<bar>h x - g0 x\<bar>)"
      using pt by (auto simp: abs_mult)
  qed
  have gh_int: "(\<integral>x. \<bar>g x - h x\<bar> powr p \<partial>lborel) < (e / 2) powr p"
  proof -
    have "(\<integral>x. \<bar>g x - h x\<bar> powr p \<partial>lborel) \<le> (\<integral>x. (2 * B) powr (p - 1) * \<bar>h x - g0 x\<bar> \<partial>lborel)"
      by (intro integral_mono gh pt integrable_mult_right d_lborel)
    also have "\<dots> = (2 * B) powr (p - 1) * (\<integral>x. \<bar>h x - g0 x\<bar> \<partial>lborel)" by simp
    also have "\<dots> < (2 * B) powr (p - 1) * \<delta>"
      using d_small B0 by (intro mult_strict_left_mono) auto
    also have "\<dots> = (e / 2) powr p" unfolding \<delta>_def using B0 by simp
    finally show ?thesis .
  qed
  have gh_small: "Lp_seminorm p lborel (\<lambda>x. g x - h x) < e / 2"
    by (rule Lp_seminorm_less[OF p e2 gh_int])
  have ghm: "(\<lambda>x. g x - h x) \<in> borel_measurable lborel" using gm hm by measurable
  have hfm: "(\<lambda>x. h x - f x) \<in> borel_measurable lborel" using hm fm by measurable
  have gf: "integrable lborel (\<lambda>x. \<bar>g x - f x\<bar> powr p)"
    using Lp_Minkowski_integrable[OF p ghm hfm gh hf] by simp
  have "Lp_seminorm p lborel (\<lambda>x. g x - f x)
      \<le> Lp_seminorm p lborel (\<lambda>x. g x - h x) + Lp_seminorm p lborel (\<lambda>x. h x - f x)"
    using Lp_Minkowski_inequality[OF p ghm hfm gh hf] by simp
  also have "\<dots> < e" using gh_small hf_small by simp
  finally show ?thesis using gc gf by blast
qed

end
