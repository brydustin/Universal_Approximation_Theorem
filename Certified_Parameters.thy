section \<open>The recipe for the subdivision parameter\<close>

theory Certified_Parameters
  imports Concrete_Sigmoidal_Examples
begin

text \<open>
  The proof of Theorem 2.1 chooses \<open>\<eta>\<close> from the suprema of \<open>\<bar>f\<bar>\<close> and \<open>\<bar>\<sigma>\<bar>\<close>, a modulus \<open>\<delta>\<close>, and
  then \<open>N\<close>.  In practice one has upper bounds \<open>M\<^sub>f\<close> and \<open>M\<^sub>\<sigma>\<close> for the suprema and a Lipschitz
  constant \<open>L\<close> of \<open>f\<close>.  This theory shows that the same conclusion holds with
  \<open>\<eta> = \<epsilon> / (M\<^sub>f + 2 M\<^sub>\<sigma> + 2)\<close>, \<open>\<delta> = \<eta> / L\<close>, and any \<open>N > 3\<close> with \<open>N > 2 (b - a) / \<delta>\<close> and
  \<open>N > 1 / \<eta>\<close>, in particular with \<open>N = 1 + \<lfloor>max {3, 2 (b - a) / \<delta>, 1 / \<eta>}\<rfloor>\<close>.  For the logistic
  function the weight \<open>w = N ln N / (b - a)\<close> satisfies the saturation condition, which gives a
  network determined by \<open>\<epsilon>\<close>, \<open>a\<close>, \<open>b\<close>, \<open>M\<^sub>f\<close>, and \<open>L\<close> alone.  Nothing here is a numbered result
  of the source paper.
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

end
