section \<open>Explicit parameters\<close>

theory Certified_Parameters
  imports Universal_Approximation_1d Asymptotic_Qualitative_Properties
begin

text \<open>
  Theorem 2.1 for the logistic function with explicit thresholds for \<open>N\<close> and \<open>w\<close>, from the
  error bound of the univariate theory. The constant \<open>M\<^sub>f\<close> does not occur in them.
\<close>

subsection \<open>An explicit network for a Lipschitz target\<close>

text \<open>
  For the logistic function the tolerance at distance \<open>h\<close> is explicit, so the error bound of
  \<open>G_network_lipschitz_error\<close> has no unknown quantity.
\<close>

(* The logistic function with slope w is within tau of the step function outside (-h, h). *)
lemma logistic_saturated:
  fixes h w \<tau> :: real
  assumes h: "0 < h" and \<tau>: "0 < \<tau>" and w: "ln (1 + 1/\<tau>) \<le> w * h"
  shows "saturated sigmoid w h \<tau>"
proof -
  have pos: "0 < 1 + 1/\<tau>" using \<tau> by (simp add: add_pos_pos)
  have lnpos: "0 < ln (1 + 1/\<tau>)" using \<tau> by (intro ln_gt_zero) simp
  have wh: "0 < w * h" using w lnpos by linarith
  have wpos: "0 < w" using wh h by (simp add: zero_less_mult_iff)
  have key: "1 - sigmoid s \<le> \<tau>" if s: "ln (1 + 1/\<tau>) \<le> s" for s :: real
  proof -
    have "1 + 1/\<tau> = exp (ln (1 + 1/\<tau>))" using pos by simp
    also have "\<dots> \<le> exp s" using s by simp
    finally have es: "1 + 1/\<tau> \<le> exp s" .
    have ne: "1 + exp s \<noteq> 0" using exp_gt_zero[of s] by linarith
    have "1 - sigmoid s = 1 / (1 + exp s)"
      unfolding sigmoid_def using ne by (simp add: field_simps)
    also have "\<dots> \<le> 1 / (1 + (1 + 1/\<tau>))"
      using es pos by (intro divide_left_mono) (auto intro!: mult_pos_pos add_pos_pos)
    also have "\<dots> = \<tau> / (2 * \<tau> + 1)" using \<tau> by (simp add: field_simps)
    also have "\<dots> \<le> \<tau> / 1" using \<tau> by (intro divide_left_mono) auto
    finally show ?thesis by simp
  qed
  show ?thesis
    unfolding saturated_def
  proof (intro conjI allI impI)
    fix t :: real assume t: "h \<le> t"
    have "w * h \<le> w * t" using t wpos by simp
    then have "ln (1 + 1/\<tau>) \<le> w * t" using w by linarith
    then have "1 - sigmoid (w * t) \<le> \<tau>" by (rule key)
    moreover have "sigmoid (w * t) < 1" by (rule sigmoid_less_1)
    ultimately show "\<bar>sigmoid (w * t) - 1\<bar> \<le> \<tau>" by linarith
  next
    fix t :: real assume t: "t \<le> - h"
    have "w * h \<le> w * (- t)" by (intro mult_left_mono) (use t wpos in auto)
    then have "ln (1 + 1/\<tau>) \<le> w * (- t)" using w by linarith
    then have "1 - sigmoid (w * (- t)) \<le> \<tau>" by (rule key)
    moreover have "sigmoid (w * t) = 1 - sigmoid (w * (- t))"
      using sigmoid_symmetry[of "w * (- t)"] by simp
    moreover have "0 < sigmoid (w * t)" by (rule sigmoid_pos)
    ultimately show "\<bar>sigmoid (w * t)\<bar> \<le> \<tau>" by linarith
  qed
qed

(* The error bound for the logistic function and a Lipschitz target; supplementary. *)
theorem logistic_lipschitz_error:
  fixes f :: "real \<Rightarrow> real" and N :: nat
  assumes ab: "a < b" and N: "0 < N" and L: "0 \<le> L"
    and lip: "\<And>u v. u \<in> {a..b} \<Longrightarrow> v \<in> {a..b} \<Longrightarrow> \<bar>f u - f v\<bar> \<le> L * \<bar>u - v\<bar>"
    and \<tau>: "0 < \<tau>" and w: "ln (1 + 1/\<tau>) \<le> w * ((b - a) / real N)"
    and x: "x \<in> {a..b}"
  shows "\<bar>G_network sigmoid f a b N w x - f x\<bar>
           \<le> \<tau> * (\<bar>f a\<bar> + L * (b - a)) + 4 * L * (b - a) / real N"
proof -
  have h: "0 < (b - a) / real N" using ab N by simp
  have sat: "saturated sigmoid w ((b - a) / real N) \<tau>" by (rule logistic_saturated[OF h \<tau> w])
  have sb: "\<bar>sigmoid t\<bar> \<le> 1" for t :: real using sigmoid_range[of t] by simp
  have "\<bar>G_network sigmoid f a b N w x - f x\<bar>
      \<le> \<tau> * (\<bar>f a\<bar> + L * (b - a)) + 2 * (1 + 1) * L * (b - a) / real N"
    by (rule G_network_lipschitz_error[OF ab N sb sat L lip x])
  then show ?thesis by simp
qed

text \<open>
  Given the accuracy \<open>\<epsilon>\<close> and a fraction \<open>\<theta>\<close> of it allotted to the saturated terms, every
  \<open>N\<close> and every slope beyond explicit thresholds give a network within \<open>\<epsilon>\<close> of the target.
\<close>
(* Theorem 2.1 for the logistic function with explicit thresholds for N and w; supplementary. *)
theorem logistic_explicit_network:
  fixes f :: "real \<Rightarrow> real" and N :: nat
  assumes ab: "a < b" and L: "0 < L"
    and lip: "\<And>u v. u \<in> {a..b} \<Longrightarrow> v \<in> {a..b} \<Longrightarrow> \<bar>f u - f v\<bar> \<le> L * \<bar>u - v\<bar>"
    and e: "0 < \<epsilon>" and \<theta>0: "0 < \<theta>" and \<theta>1: "\<theta> < 1"
    and Nbig: "4 * L * (b - a) / ((1 - \<theta>) * \<epsilon>) < real N"
    and wbig: "ln (1 + (\<bar>f a\<bar> + L * (b - a)) / (\<theta> * \<epsilon>)) \<le> w * (b - a) / real N"
  shows "\<forall>x\<in>{a..b}. \<bar>G_network sigmoid f a b N w x - f x\<bar> < \<epsilon>"
proof
  fix x assume x: "x \<in> {a..b}"
  have N0: "0 < N"
  proof (rule ccontr)
    assume "\<not> 0 < N"
    then have "real N = 0" by simp
    moreover have "0 \<le> 4 * L * (b - a) / ((1 - \<theta>) * \<epsilon>)" using L ab e \<theta>1 by simp
    ultimately show False using Nbig by linarith
  qed
  define D where "D = \<bar>f a\<bar> + L * (b - a)"
  have D0: "0 < D" unfolding D_def using L ab by (simp add: add_nonneg_pos)
  define \<tau> where "\<tau> = \<theta> * \<epsilon> / D"
  have \<tau>0: "0 < \<tau>" unfolding \<tau>_def using \<theta>0 e D0 by simp
  have inv: "1 / \<tau> = D / (\<theta> * \<epsilon>)" unfolding \<tau>_def by simp
  have wh: "ln (1 + 1/\<tau>) \<le> w * ((b - a) / real N)"
    unfolding inv D_def using wbig by simp
  have b1: "\<bar>G_network sigmoid f a b N w x - f x\<bar> \<le> \<tau> * D + 4 * L * (b - a) / real N"
    unfolding D_def by (rule logistic_lipschitz_error[OF ab N0 less_imp_le[OF L] lip \<tau>0 wh x])
  have b2: "\<tau> * D = \<theta> * \<epsilon>" unfolding \<tau>_def using D0 by simp
  have b3: "4 * L * (b - a) / real N < \<epsilon> - \<theta> * \<epsilon>"
  proof -
    have c0: "0 < (1 - \<theta>) * \<epsilon>" using \<theta>1 e by simp
    have "4 * L * (b - a) = ((1 - \<theta>) * \<epsilon>) * (4 * L * (b - a) / ((1 - \<theta>) * \<epsilon>))"
      using \<theta>1 e by simp
    also have "\<dots> < ((1 - \<theta>) * \<epsilon>) * real N"
      using Nbig c0 by (intro mult_strict_left_mono)
    finally have "4 * L * (b - a) / real N < (1 - \<theta>) * \<epsilon>"
      using N0 by (simp add: pos_divide_less_eq)
    then show ?thesis by (simp add: algebra_simps)
  qed
  show "\<bar>G_network sigmoid f a b N w x - f x\<bar> < \<epsilon>" using b1 b2 b3 by linarith
qed

end
