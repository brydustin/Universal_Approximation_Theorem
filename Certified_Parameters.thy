section \<open>Explicit parameters\<close>

theory Certified_Parameters
  imports Numerical_examples
begin

text \<open>
  The proof of Theorem 2.1 chooses \<open>\<eta>\<close> from the suprema of \<open>\<bar>f\<bar>\<close> and \<open>\<bar>\<sigma>\<bar>\<close>, a modulus \<open>\<delta>\<close>, and
  then \<open>N\<close>.  In practice one has upper bounds \<open>M\<^sub>f\<close> and \<open>M\<^sub>\<sigma>\<close> for the suprema and a Lipschitz
  constant \<open>L\<close> of \<open>f\<close>.  This theory shows that the same conclusion holds with
  \<open>\<eta> = \<epsilon> / (M\<^sub>f + 2 M\<^sub>\<sigma> + 2)\<close>, \<open>\<delta> = \<eta> / L\<close>, and any \<open>N > 3\<close> with \<open>N > 2 (b - a) / \<delta>\<close> and
  \<open>N > 1 / \<eta>\<close>, in particular with \<open>N = 1 + \<lfloor>max {3, 2 (b - a) / \<delta>, 1 / \<eta>}\<rfloor>\<close>.  For the logistic
  function the weight \<open>w = N ln N / (b - a)\<close> satisfies the saturation condition, which gives a
  network determined by \<open>\<epsilon>\<close>, \<open>a\<close>, \<open>b\<close>, \<open>M\<^sub>f\<close>, and \<open>L\<close> alone.  The second half of the
  theory gives thresholds for \<open>N\<close> and the slope from the error bound of the univariate
  theory, in which \<open>M\<^sub>f\<close> does not occur, and proves one instance with all its numbers.
  Nothing here is a numbered result of the source paper.
\<close>

subsection \<open>The subdivision parameter\<close>

(* The recipe's subdivision parameter; supplementary, not in the source. *)
definition recipe_width :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> nat" where
  "recipe_width \<epsilon> a b Mf Ms L =
     1 + nat \<lfloor>max 3 (max (2 * (b - a) * L * (Mf + 2 * Ms + 2) / \<epsilon>) ((Mf + 2 * Ms + 2) / \<epsilon>))\<rfloor>"

(* The recipe's parameter exceeds each of its three lower bounds; supplementary. *)
lemma recipe_width_props:
  shows "3 < recipe_width \<epsilon> a b Mf Ms L"
    and "2 * (b - a) * L * (Mf + 2 * Ms + 2) / \<epsilon> < real (recipe_width \<epsilon> a b Mf Ms L)"
    and "(Mf + 2 * Ms + 2) / \<epsilon> < real (recipe_width \<epsilon> a b Mf Ms L)"
proof -
  define x where "x = max 3 (max (2 * (b - a) * L * (Mf + 2 * Ms + 2) / \<epsilon>) ((Mf + 2 * Ms + 2) / \<epsilon>))"
  have x3: "3 \<le> x" unfolding x_def by simp
  then have fl: "3 \<le> \<lfloor>x\<rfloor>" by linarith
  have N: "recipe_width \<epsilon> a b Mf Ms L = 1 + nat \<lfloor>x\<rfloor>"
    unfolding recipe_width_def x_def by simp
  have gt: "x < real (recipe_width \<epsilon> a b Mf Ms L)"
  proof -
    have "real (1 + nat \<lfloor>x\<rfloor>) = 1 + of_int \<lfloor>x\<rfloor>" using fl by simp
    then show ?thesis unfolding N by linarith
  qed
  show "3 < recipe_width \<epsilon> a b Mf Ms L" unfolding N using fl by linarith
  show "2 * (b - a) * L * (Mf + 2 * Ms + 2) / \<epsilon> < real (recipe_width \<epsilon> a b Mf Ms L)"
    using gt unfolding x_def by linarith
  show "(Mf + 2 * Ms + 2) / \<epsilon> < real (recipe_width \<epsilon> a b Mf Ms L)"
    using gt unfolding x_def by linarith
qed

subsection \<open>The error bound from upper bounds and a Lipschitz constant\<close>

(* Theorem 2.1 with the parameters of the recipe; supplementary, not in the source. *)
theorem sigmoidal_approximation_recipe:
  fixes \<sigma> f :: "real \<Rightarrow> real"
  assumes bnd: "bounded_function \<sigma>" and ab: "a < b"
    and fb: "\<And>x. x \<in> {a..b} \<Longrightarrow> \<bar>f x\<bar> \<le> Mf"
    and sb: "\<And>t. \<bar>\<sigma> t\<bar> \<le> Ms"
    and L: "0 < L"
    and lip: "\<And>x y. x \<in> {a..b} \<Longrightarrow> y \<in> {a..b} \<Longrightarrow> \<bar>f x - f y\<bar> \<le> L * \<bar>x - y\<bar>"
    and e: "0 < \<epsilon>"
    and N3: "3 < N"
    and N1: "2 * (b - a) * L * (Mf + 2 * Ms + 2) / \<epsilon> < real N"
    and N2: "(Mf + 2 * Ms + 2) / \<epsilon> < real N"
    and sat: "\<forall>k < N+2.
       (\<forall>x. x - unif_part a b N ! k \<ge> (b-a)/N \<longrightarrow> \<bar>\<sigma> (w*(x-unif_part a b N ! k))-1\<bar> < 1/N) \<and>
       (\<forall>x. x - unif_part a b N ! k \<le> -((b-a)/N) \<longrightarrow> \<bar>\<sigma> (w*(x-unif_part a b N ! k))\<bar> < 1/N)"
  shows "\<forall>x\<in>{a..b}. \<bar>G_network \<sigma> f a b N w x - f x\<bar> < \<epsilon>"
proof -
  let ?Sf = "Sup ((\<lambda>x. \<bar>f x\<bar>) ` {a..b})" and ?Ss = "Sup ((\<lambda>x. \<bar>\<sigma> x\<bar>) ` UNIV)"
  have fc: "continuous_on {a..b} f"
  proof (rule continuous_onI)
    fix x and d :: real assume x: "x \<in> {a..b}" and d: "0 < d"
    show "\<exists>r>0. \<forall>x'\<in>{a..b}. dist x' x < r \<longrightarrow> dist (f x') (f x) \<le> d"
    proof (intro exI[where x = "d / L"] conjI ballI impI)
      show "0 < d / L" using d L by simp
      fix x' assume x': "x' \<in> {a..b}" and dx: "dist x' x < d / L"
      have lt: "\<bar>x' - x\<bar> < d / L" using dx by (simp add: dist_real_def)
      have "\<bar>f x' - f x\<bar> \<le> L * \<bar>x' - x\<bar>" by (rule lip[OF x' x])
      also have "\<dots> \<le> L * (d / L)" by (rule mult_left_mono) (use lt L in auto)
      also have "\<dots> = d" using L by simp
      finally show "dist (f x') (f x) \<le> d" by (simp add: dist_real_def)
    qed
  qed
  have bf: "bdd_above ((\<lambda>x. \<bar>f x\<bar>) ` {a..b})"
    by (rule bdd_aboveI[where M = Mf]) (use fb in auto)
  have bs: "bdd_above ((\<lambda>x. \<bar>\<sigma> x\<bar>) ` UNIV)"
    by (rule bdd_aboveI[where M = Ms]) (use sb in auto)
  have Sf_le: "?Sf \<le> Mf" by (rule cSup_least) (use ab fb in auto)
  have Ss_le: "?Ss \<le> Ms" by (rule cSup_least) (use sb in auto)
  have Sf0: "0 \<le> ?Sf"
  proof -
    have "\<bar>f a\<bar> \<le> ?Sf" by (rule cSup_upper[OF _ bf]) (use ab in auto)
    then show ?thesis by linarith
  qed
  have Ss0: "0 \<le> ?Ss"
  proof -
    have "\<bar>\<sigma> 0\<bar> \<le> ?Ss" by (rule cSup_upper[OF _ bs]) auto
    then show ?thesis by linarith
  qed
  define \<eta>0 where "\<eta>0 = \<epsilon> / (?Sf + 2 * ?Ss + 2)"
  define \<eta> where "\<eta> = \<epsilon> / (Mf + 2 * Ms + 2)"
  define \<delta> where "\<delta> = \<eta> / L"
  have den0: "0 < ?Sf + 2 * ?Ss + 2" using Sf0 Ss0 by linarith
  have den_le: "?Sf + 2 * ?Ss + 2 \<le> Mf + 2 * Ms + 2" using Sf_le Ss_le by linarith
  have den: "0 < Mf + 2 * Ms + 2" using den0 den_le by linarith
  have \<eta>0_pos: "0 < \<eta>0" unfolding \<eta>0_def using e den0 by simp
  have \<eta>_pos: "0 < \<eta>" unfolding \<eta>_def using e den by simp
  have \<delta>_pos: "0 < \<delta>" unfolding \<delta>_def using \<eta>_pos L by simp
  have \<eta>_le: "\<eta> \<le> \<eta>0"
    unfolding \<eta>_def \<eta>0_def using e den0 den_le by (intro divide_left_mono) (auto intro: mult_pos_pos den)
  have \<delta>_prop: "\<forall>x\<in>{a..b}. \<forall>y\<in>{a..b}. \<bar>x-y\<bar> < \<delta> \<longrightarrow> \<bar>f x-f y\<bar> < \<eta>0"
  proof (intro ballI impI)
    fix x y assume x: "x \<in> {a..b}" and y: "y \<in> {a..b}" and xy: "\<bar>x-y\<bar> < \<delta>"
    have "\<bar>f x - f y\<bar> \<le> L * \<bar>x - y\<bar>" by (rule lip[OF x y])
    also have "\<dots> < L * \<delta>" using xy L by simp
    also have "\<dots> = \<eta>" unfolding \<delta>_def using L by simp
    finally show "\<bar>f x - f y\<bar> < \<eta>0" using \<eta>_le by linarith
  qed
  have d_eq: "2 * (b - a) / \<delta> = 2 * (b - a) * L * (Mf + 2 * Ms + 2) / \<epsilon>"
    unfolding \<delta>_def \<eta>_def using L e den by (simp add: field_simps)
  have inv_le: "1 / \<eta>0 \<le> (Mf + 2 * Ms + 2) / \<epsilon>"
    unfolding \<eta>0_def using e den_le by (simp add: divide_right_mono)
  have Nprops: "real N > 2*(b-a)/\<delta> \<and> N > 3 \<and> real N > 1/\<eta>0"
    using N1 N2 N3 d_eq inv_le by linarith
  show ?thesis
    using sigmoidal_approximation_fixed_parameters[OF bnd ab fc \<eta>0_def \<eta>0_pos \<delta>_pos \<delta>_prop Nprops sat]
    unfolding G_network_def by simp
qed

subsection \<open>The logistic function\<close>

text \<open>
  The values of the logistic tail at the two weights discussed in the paper: at the
  threshold \<open>w h = ln (N - 1)\<close> of the source the tail equals \<open>1/N\<close> exactly, and at
  \<open>w h = ln N\<close> it equals \<open>1/(N+1)\<close>.
\<close>
(* Section 6 of the source, logistic threshold: the tail equals 1/N there. *)
lemma logistic_threshold_value:
  assumes "2 < N"
  shows "1 - sigmoid (ln (real N - 1)) = 1 / real N"
proof -
  have "exp (ln (real N - 1)) = real N - 1" using assms by simp
  then show ?thesis unfolding sigmoid_def using assms by (simp add: field_simps)
qed

(* The tail at the weight used in the numerical section; supplementary. *)
lemma logistic_ln_value:
  assumes "0 < N"
  shows "1 - sigmoid (ln (real N)) = 1 / (real N + 1)"
proof -
  have "exp (ln (real N)) = real N" using assms by simp
  then show ?thesis unfolding sigmoid_def using assms by (simp add: field_simps)
qed

(* The weight N ln N / (b - a) satisfies the saturation condition; supplementary. *)
lemma logistic_ln_weight_saturation:
  fixes a b :: real and N :: nat
  assumes ab: "a < b" and N: "2 < N"
  shows "\<forall>k < N+2.
       (\<forall>x. x - unif_part a b N ! k \<ge> (b-a)/N \<longrightarrow>
          \<bar>sigmoid (real N * ln (real N) / (b - a) * (x-unif_part a b N ! k))-1\<bar> < 1/N) \<and>
       (\<forall>x. x - unif_part a b N ! k \<le> -((b-a)/N) \<longrightarrow>
          \<bar>sigmoid (real N * ln (real N) / (b - a) * (x-unif_part a b N ! k))\<bar> < 1/N)"
proof -
  have h: "0 < (b-a)/real N" using ab N by simp
  have "ln (real N - 1) < ln (real N)" using N by simp
  then have "real N / (b - a) * ln (real N - 1) < real N / (b - a) * ln (real N)"
    using ab N by (intro mult_strict_left_mono) auto
  then have w: "(1 / ((b-a)/real N)) * ln (real N - 1) < real N * ln (real N) / (b - a)"
    by (simp add: field_simps)
  show ?thesis
    using logistic_step_saturation[OF N h w] by blast
qed

(* Theorem 2.1 for the logistic function with every parameter explicit; supplementary. *)
theorem logistic_recipe:
  fixes f :: "real \<Rightarrow> real"
  assumes ab: "a < b"
    and fb: "\<And>x. x \<in> {a..b} \<Longrightarrow> \<bar>f x\<bar> \<le> Mf"
    and L: "0 < L"
    and lip: "\<And>x y. x \<in> {a..b} \<Longrightarrow> y \<in> {a..b} \<Longrightarrow> \<bar>f x - f y\<bar> \<le> L * \<bar>x - y\<bar>"
    and e: "0 < \<epsilon>"
    and N3: "3 < N"
    and N1: "2 * (b - a) * L * (Mf + 4) / \<epsilon> < real N"
    and N2: "(Mf + 4) / \<epsilon> < real N"
  shows "\<forall>x\<in>{a..b}. \<bar>G_network sigmoid f a b N (real N * ln (real N) / (b - a)) x - f x\<bar> < \<epsilon>"
proof (rule sigmoidal_approximation_recipe[where Ms = 1 and Mf = Mf and L = L,
        OF sigmoid_is_bounded_function ab fb _ L lip e N3])
  fix t :: real
  show "\<bar>sigmoid t\<bar> \<le> 1" using sigmoid_range[of t] by simp
next
  have four: "Mf + 2 * 1 + 2 = Mf + 4" by simp
  show "2 * (b - a) * L * (Mf + 2 * 1 + 2) / \<epsilon> < real N" unfolding four by (rule N1)
  show "(Mf + 2 * 1 + 2) / \<epsilon> < real N" unfolding four by (rule N2)
  show "\<forall>k < N+2.
       (\<forall>x. x - unif_part a b N ! k \<ge> (b-a)/N \<longrightarrow>
          \<bar>sigmoid (real N * ln (real N) / (b - a) * (x-unif_part a b N ! k))-1\<bar> < 1/N) \<and>
       (\<forall>x. x - unif_part a b N ! k \<le> -((b-a)/N) \<longrightarrow>
          \<bar>sigmoid (real N * ln (real N) / (b - a) * (x-unif_part a b N ! k))\<bar> < 1/N)"
    by (rule logistic_ln_weight_saturation[OF ab]) (use N3 in simp)
qed

(* The same with the recipe's own subdivision parameter; supplementary. *)
corollary logistic_recipe_width:
  fixes f :: "real \<Rightarrow> real"
  assumes ab: "a < b"
    and fb: "\<And>x. x \<in> {a..b} \<Longrightarrow> \<bar>f x\<bar> \<le> Mf"
    and L: "0 < L"
    and lip: "\<And>x y. x \<in> {a..b} \<Longrightarrow> y \<in> {a..b} \<Longrightarrow> \<bar>f x - f y\<bar> \<le> L * \<bar>x - y\<bar>"
    and e: "0 < \<epsilon>"
  defines "N \<equiv> recipe_width \<epsilon> a b Mf 1 L"
  shows "\<forall>x\<in>{a..b}. \<bar>G_network sigmoid f a b N (real N * ln (real N) / (b - a)) x - f x\<bar> < \<epsilon>"
proof (rule logistic_recipe[OF ab fb L lip e])
  show "3 < N" unfolding N_def by (rule recipe_width_props(1))
  have four: "Mf + 2 * 1 + 2 = Mf + 4" by simp
  show "2 * (b - a) * L * (Mf + 4) / \<epsilon> < real N"
    using recipe_width_props(2)[of b a L Mf 1 \<epsilon>] unfolding N_def four .
  show "(Mf + 4) / \<epsilon> < real N"
    using recipe_width_props(3)[of Mf 1 \<epsilon> a b L] unfolding N_def four .
qed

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

subsection \<open>A worked example\<close>

text \<open>
  A target on \<open>[0,1]\<close> that is not differentiable and oscillates.  Its Lipschitz constant
  \<open>6/5 + 9\<pi>/5\<close> is read off the formula.  For the accuracy \<open>1/100\<close> and \<open>\<theta> = 1/10\<close> the
  thresholds of \<open>logistic_explicit_network\<close> are met by \<open>N = 3047\<close> and the slope below.
\<close>

(* The target of the worked example; supplementary. *)
definition oscillating_target :: "real \<Rightarrow> real" where
  "oscillating_target x = \<bar>x - 3/10\<bar> + 3/10 * sin (6 * pi * x) + 1/5 * (x * (1 - x))"

(* The worked example's target is Lipschitz on the unit interval. *)
lemma oscillating_target_lipschitz:
  assumes u: "u \<in> {0..1}" and v: "v \<in> {0..1}"
  shows "\<bar>oscillating_target u - oscillating_target v\<bar> \<le> (6/5 + 9/5 * pi) * \<bar>u - v\<bar>"
proof -
  have s: "\<bar>sin (6 * pi * u) - sin (6 * pi * v)\<bar> \<le> 6 * pi * \<bar>u - v\<bar>"
  proof -
    have half: "(6 * pi * u - 6 * pi * v) / 2 = 3 * pi * (u - v)" by (simp add: field_simps)
    have "\<bar>sin (6 * pi * u) - sin (6 * pi * v)\<bar>
        = 2 * \<bar>sin (3 * pi * (u - v))\<bar> * \<bar>cos ((6 * pi * u + 6 * pi * v) / 2)\<bar>"
      unfolding sin_diff_sin[of "6 * pi * u" "6 * pi * v"] half by (simp add: abs_mult)
    also have "\<dots> \<le> 2 * \<bar>3 * pi * (u - v)\<bar> * 1"
      by (intro mult_mono mult_left_mono abs_sin_x_le_abs_x) auto
    also have "\<dots> = 6 * pi * \<bar>u - v\<bar>" by (simp add: abs_mult)
    finally show ?thesis .
  qed
  have q: "\<bar>u * (1 - u) - v * (1 - v)\<bar> \<le> \<bar>u - v\<bar>"
  proof -
    have eq: "u * (1 - u) - v * (1 - v) = (u - v) * (1 - u - v)" by (simp add: algebra_simps)
    have b: "\<bar>1 - u - v\<bar> \<le> 1" using u v by (auto simp: abs_le_iff)
    have "\<bar>(u - v) * (1 - u - v)\<bar> = \<bar>u - v\<bar> * \<bar>1 - u - v\<bar>" by (rule abs_mult)
    also have "\<dots> \<le> \<bar>u - v\<bar> * 1" by (intro mult_left_mono) (use b in auto)
    finally show ?thesis unfolding eq by simp
  qed
  define A where "A = \<bar>u - 3/10\<bar> - \<bar>v - 3/10\<bar>"
  define S where "S = sin (6 * pi * u) - sin (6 * pi * v)"
  define Q where "Q = u * (1 - u) - v * (1 - v)"
  define d where "d = \<bar>u - v\<bar>"
  define P where "P = pi * d"
  have a: "\<bar>A\<bar> \<le> d" unfolding A_def d_def by linarith
  have s': "\<bar>S\<bar> \<le> 6 * P" using s unfolding S_def P_def d_def by (simp add: mult.assoc)
  have q': "\<bar>Q\<bar> \<le> d" using q unfolding Q_def d_def .
  have eq: "oscillating_target u - oscillating_target v = A + 3/10 * S + 1/5 * Q"
    unfolding oscillating_target_def A_def S_def Q_def by (simp add: field_simps)
  have "\<bar>A + 3/10 * S + 1/5 * Q\<bar> \<le> \<bar>A\<bar> + 3/10 * \<bar>S\<bar> + 1/5 * \<bar>Q\<bar>" by linarith
  also have "\<dots> \<le> d + 3/10 * (6 * P) + 1/5 * d" using a s' q' by linarith
  also have "\<dots> = (6/5 + 9/5 * pi) * d" unfolding P_def by (simp add: algebra_simps)
  finally show ?thesis unfolding eq d_def .
qed

(* The worked example for every accuracy. *)
theorem oscillating_target_explicit_parameters:
  fixes N :: nat
  assumes e: "0 < \<epsilon>"
    and N: "(16/3 + 8 * pi) / \<epsilon> < real N"
    and w: "ln (1 + (15 + 18 * pi) / \<epsilon>) \<le> w / real N"
  shows "\<forall>x\<in>{0..1}. \<bar>G_network sigmoid oscillating_target 0 1 N w x - oscillating_target x\<bar> < \<epsilon>"
proof -
  define L where "L = 6/5 + 9/5 * pi"
  have L0: "0 < L" unfolding L_def using pi_gt_zero by (simp add: add_pos_pos)
  have lip: "\<And>u v. u \<in> {0..1} \<Longrightarrow> v \<in> {0..1}
      \<Longrightarrow> \<bar>oscillating_target u - oscillating_target v\<bar> \<le> L * \<bar>u - v\<bar>"
    unfolding L_def by (rule oscillating_target_lipschitz)
  have g0: "oscillating_target 0 = 3/10" unfolding oscillating_target_def by simp
  have arg: "1 + (\<bar>oscillating_target 0\<bar> + L * (1 - 0)) / (1/10 * \<epsilon>) = 1 + (15 + 18 * pi) / \<epsilon>"
    unfolding g0 L_def using e by (simp add: field_simps)
  show ?thesis
  proof (rule logistic_explicit_network[where L = L and \<theta> = "1/10", OF _ L0 lip e])
    show "(0::real) < 1" by simp
    show "(0::real) < 1/10" by simp
    show "(1/10::real) < 1" by simp
    show "4 * L * (1 - 0) / ((1 - 1/10) * \<epsilon>) < real N"
      using N e unfolding L_def by (simp add: field_simps)
    show "ln (1 + (\<bar>oscillating_target 0\<bar> + L * (1 - 0)) / (1/10 * \<epsilon>)) \<le> w * (1 - 0) / real N"
      unfolding arg using w by simp
  qed
qed

(* The worked example: an explicit logistic network within 1/100 of the target. *)
corollary oscillating_target_explicit_network:
  "\<forall>x\<in>{0..1}. \<bar>G_network sigmoid oscillating_target 0 1 3047
       (3047 * ln (1501 + 1800 * pi)) x - oscillating_target x\<bar> < 1/100"
proof (rule oscillating_target_explicit_parameters)
  show "(0::real) < 1/100" by simp
  have piub: "pi \<le> 3142/1000" using pi_approx(2) by simp
  have "1600/3 + 800 * pi < 3047" using piub by linarith
  then show "(16/3 + 8 * pi) / (1/100) < real (3047::nat)" by simp
  show "ln (1 + (15 + 18 * pi) / (1/100)) \<le> 3047 * ln (1501 + 1800 * pi) / real (3047::nat)"
    by (simp add: algebra_simps)
qed

subsection \<open>Example 7.1 of the source\<close>

(* Auxiliary for Example 7.1: a bound for the cosine away from the origin. *)
lemma cos_le_three_quarters:
  fixes x :: real
  assumes "1 \<le> x" and "x \<le> 5"
  shows "cos x \<le> 3/4"
proof -
  have s: "sqrt 2 / 2 \<le> 3/4"
  proof -
    have "sqrt 2 \<le> 3/2" by (rule real_le_lsqrt) (simp_all add: power2_eq_square)
    then show ?thesis by simp
  qed
  have p3: "3 < pi" by (rule pi_gt3)
  have p4: "pi < 4" by (rule pi_less_4)
  have "cos x \<le> cos (pi / 4)"
  proof (cases "x \<le> pi")
    case True
    show ?thesis by (rule cos_monotone_0_pi_le) (use assms True p4 in auto)
  next
    case False
    have "cos (2 * pi - x) \<le> cos (pi / 4)"
      by (rule cos_monotone_0_pi_le) (use assms False p3 in auto)
    then show ?thesis by simp
  qed
  then show ?thesis using s unfolding cos_45 by linarith
qed

(* Example 7.1: a bound for the derivative of the target on [-5,5]. *)
lemma example_f'_bound:
  fixes x :: real
  assumes x: "x \<in> {-5..5}"
  shows "\<bar>example_f' x\<bar> \<le> 21/4"
proof -
  have "\<bar>cos x\<bar> ^ 3 \<le> 1" by (rule power_le_one) simp_all
  then have c1: "cos x ^ 3 \<le> 1" and c2: "-1 \<le> cos x ^ 3"
    by (simp_all add: power_abs[symmetric] abs_le_iff)
  have up: "3 * cos x ^ 3 + x / 4 \<le> 13/4"
  proof (cases "x \<le> 1")
    case True
    then show ?thesis using c1 by linarith
  next
    case False
    then have c: "cos x \<le> 3/4" using cos_le_three_quarters[of x] x by simp
    have "cos x ^ 3 \<le> 27/64"
    proof (cases "0 \<le> cos x")
      case True
      then have "cos x ^ 3 \<le> (3/4) ^ 3" using c by (intro power_mono)
      then show ?thesis by (simp add: power3_eq_cube)
    next
      case False
      have "cos x ^ 3 = cos x * (cos x * cos x)" by (simp add: power3_eq_cube)
      also have "\<dots> \<le> 0" by (intro mult_nonpos_nonneg) (use False in auto)
      finally show ?thesis by linarith
    qed
    then show ?thesis using x by simp
  qed
  have lo: "- 17/4 \<le> 3 * cos x ^ 3 + x / 4" using c2 x by simp
  show ?thesis unfolding example_f'_alt using up lo by linarith
qed

(* Example 7.1: the target is Lipschitz on [-5,5] with the constant 21/4. *)
lemma example_f_lipschitz:
  assumes u: "u \<in> {-5..5}" and v: "v \<in> {-5..5}"
  shows "\<bar>example_f u - example_f v\<bar> \<le> 21/4 * \<bar>u - v\<bar>"
proof -
  have key: "\<bar>example_f q - example_f p\<bar> \<le> 21/4 * (q - p)"
    if p: "p \<in> {-5..5}" and q: "q \<in> {-5..5}" and pq: "p < q" for p q
  proof -
    have der: "DERIV example_f t :> example_f' t" if "p \<le> t" "t \<le> q" for t
      by (rule example_f_has_derivative)
    obtain z where z: "p < z" "z < q"
      and eq: "example_f q - example_f p = (q - p) * example_f' z"
      using MVT2[OF pq der] by blast
    have "z \<in> {-5..5}" using z p q by auto
    then have "\<bar>example_f' z\<bar> \<le> 21/4" by (rule example_f'_bound)
    then have "(q - p) * \<bar>example_f' z\<bar> \<le> (q - p) * (21/4)"
      using pq by (intro mult_left_mono) auto
    then show ?thesis unfolding eq using pq by (simp add: abs_mult)
  qed
  consider "u < v" | "v < u" | "u = v" by linarith
  then show ?thesis
  proof cases
    case 1
    then show ?thesis using key[OF u v] by (simp add: abs_minus_commute)
  next
    case 2
    then show ?thesis using key[OF v u] by simp
  next
    case 3
    then show ?thesis by simp
  qed
qed

(* Example 7.1: a bound for the target at the left endpoint. *)
lemma example_f_left_endpoint: "\<bar>example_f (-5)\<bar> \<le> 23/8"
proof -
  have s0: "sin (5::real) \<le> 0" by (rule sin_le_zero) (use pi_gt3 pi_less_4 in auto)
  have s1: "-1 \<le> sin (5::real)" by simp
  define c where "c = cos (5::real) ^ 2 + 2"
  have c2: "2 \<le> c" unfolding c_def by simp
  have c3: "c \<le> 3"
  proof -
    have "\<bar>cos (5::real)\<bar> ^ 2 \<le> 1" by (rule power_le_one) simp_all
    then show ?thesis unfolding c_def by simp
  qed
  have p0: "0 \<le> c * (- sin 5)" using c2 s0 by (intro mult_nonneg_nonneg) auto
  have p1: "c * (- sin 5) \<le> 3 * 1" using c2 c3 s0 s1 by (intro mult_mono) auto
  have "example_f (-5) = c * (- sin 5) - 23/8"
    unfolding example_f_def c_def by (simp add: algebra_simps)
  then show ?thesis using p0 p1 by linarith
qed

(* Example 7.1: explicit parameters for the target (7.1), for every accuracy. *)
theorem example_71_explicit_parameters:
  fixes N :: nat
  assumes e: "0 < \<epsilon>"
    and N: "700 / (3 * \<epsilon>) < real N"
    and w: "ln (1 + 2215 / (4 * \<epsilon>)) \<le> w * 10 / real N"
  shows "\<forall>x\<in>{-5..5}. \<bar>G_network sigmoid example_f (-5) 5 N w x - example_f x\<bar> < \<epsilon>"
proof (rule logistic_explicit_network[where L = "21/4" and \<theta> = "1/10", OF _ _ example_f_lipschitz e])
  show "(-5::real) < 5" by simp
  show "(0::real) < 21/4" by simp
  show "(0::real) < 1/10" by simp
  show "(1/10::real) < 1" by simp
  show "4 * (21/4) * (5 - - 5) / ((1 - 1/10) * \<epsilon>) < real N" using N e by (simp add: field_simps)
  have le: "(\<bar>example_f (-5)\<bar> + 21/4 * (5 - - 5)) / (1/10 * \<epsilon>) \<le> 2215 / (4 * \<epsilon>)"
    using example_f_left_endpoint e by (simp add: field_simps)
  have nn: "0 \<le> (\<bar>example_f (-5)\<bar> + 21/4 * (5 - - 5)) / (1/10 * \<epsilon>)" using e by simp
  have "ln (1 + (\<bar>example_f (-5)\<bar> + 21/4 * (5 - - 5)) / (1/10 * \<epsilon>)) \<le> ln (1 + 2215 / (4 * \<epsilon>))"
    using le nn by (subst ln_le_cancel_iff) auto
  then show "ln (1 + (\<bar>example_f (-5)\<bar> + 21/4 * (5 - - 5)) / (1/10 * \<epsilon>)) \<le> w * (5 - - 5) / real N"
    using w by simp
qed

(* Example 7.1 with all numbers: 934 subdivisions give the accuracy 1/4. *)
corollary example_71_explicit_network:
  "\<forall>x\<in>{-5..5}. \<bar>G_network sigmoid example_f (-5) 5 934 (467/5 * ln 2216) x - example_f x\<bar> < 1/4"
  by (rule example_71_explicit_parameters) simp_all

end
