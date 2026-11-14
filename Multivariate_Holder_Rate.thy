section \<open>Theorem 5.2: a convergence rate for Hoelder-continuous targets\<close>

theory Multivariate_Holder_Rate
  imports Multivariate_Approximation
begin

text \<open>
  Theorem 5.2 of Costarelli and Spigler (p.185) gives a rate \<open>O(N\<^sup>-\<^sup>\<alpha>)\<close> for the operator of
  Theorem 5.1 and a target that is Hoelder continuous of order \<open>\<alpha>\<close> with constant \<open>L\<close>.  Its
  proof bounds the active term by \<open>2\<^sup>\<alpha>\<^sup>/\<^sup>2 h\<^sup>\<alpha> \<parallel>\<sigma>\<parallel>\<close>, where the factor \<open>L\<close> is missing.  The
  estimate below keeps it: in dimension \<open>d\<close> the local error is at most
  \<open>L h\<^sup>\<alpha> (d\<^sup>\<alpha>\<^sup>/\<^sup>2 + \<parallel>\<sigma>\<parallel>)\<close>.  It follows that the printed bound holds whenever
  \<open>\<parallel>\<sigma>\<parallel> \<le> 2\<^sup>\<alpha>\<^sup>/\<^sup>2\<close>, in particular for every activation with values in \<open>[0,1]\<close>.  The theory
  \<open>Theorem_5_2_Counterexample\<close> shows that it fails for an activation with a larger supremum.
\<close>

(* Auxiliary for Theorem 5.2; not separately numbered. *)
lemma sample_point_adjacent_dist:
  fixes r0 :: "'n::finite"
  assumes ab: "a < b" and N: "N > 0"
    and h: "h = (b-a)/N" and xs: "xs = unif_part a b N"
    and j: "j \<in> {1..N}"
  shows "norm (sample_point r0 xs k j - sample_point r0 xs k (j-1)) \<le> h"
  using sample_point_step[OF h xs j, of r0 k] h_pos[OF ab N h] by simp

(* Auxiliary for Theorem 5.2: the Euclidean norm of a vector with small coordinates. *)
lemma norm_le_sqrt_card:
  fixes v :: "(real, 'n::finite) vec"
  assumes "\<And>r. \<bar>v $ r\<bar> \<le> c"
  shows "norm v \<le> sqrt (real CARD('n)) * c"
proof -
  have c0: "0 \<le> c" using assms[of undefined] by linarith
  have sq: "(v $ r)\<^sup>2 \<le> c\<^sup>2" for r
    using power_mono[OF assms[of r] abs_ge_zero, of 2] by simp
  have "norm v = sqrt (\<Sum>r\<in>UNIV. (v $ r)\<^sup>2)"
    by (simp add: norm_vec_def L2_set_def)
  also have "\<dots> \<le> sqrt (\<Sum>r\<in>(UNIV::'n set). c\<^sup>2)"
    by (intro real_sqrt_le_mono sum_mono sq)
  also have "\<dots> = sqrt (real CARD('n)) * c"
    using c0 by (simp add: real_sqrt_mult)
  finally show ?thesis .
qed

(* Auxiliary for Theorem 5.2: a cell point is within sqrt(d) h of its preceding sample. *)
lemma z_to_sample_dist_sqrt:
  fixes r0 :: "'n::finite" and z :: "(real, 'n) vec"
  assumes ab: "a < b" and N: "N > 0"
    and h: "h = (b-a)/N" and xs: "xs = unif_part a b N"
    and j: "j \<in> {1..N}" and k: "k \<in> column_index r0 N"
    and col: "in_column r0 xs k z"
    and height: "z $ r0 \<in> {xs ! j .. xs ! (j+1)}"
  shows "norm (z - sample_point r0 xs k (j-1)) \<le> sqrt (real CARD('n)) * h"
proof (rule norm_le_sqrt_card)
  fix r
  show "\<bar>(z - sample_point r0 xs k (j-1)) $ r\<bar> \<le> h"
    by (rule z_to_sample_coord_bound[OF ab N h xs j k col height])
qed

(* Auxiliary for Theorem 5.2: the supremum of a bounded sigmoidal activation is positive. *)
lemma sigmoidal_sup_pos:
  assumes sig: "sigmoidal \<sigma>" and bnd: "bounded_function \<sigma>"
  shows "0 < Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV)"
proof -
  have "eventually (\<lambda>t. dist (\<sigma> t) 1 < 1/2) at_top"
    using sig unfolding sigmoidal_def by (auto dest: tendstoD[where e = "1/2"])
  then obtain T where T: "\<forall>t\<ge>T. dist (\<sigma> t) 1 < 1/2"
    unfolding eventually_at_top_linorder by blast
  have "\<bar>\<sigma> T - 1\<bar> < 1/2" using T by (simp add: dist_real_def)
  then have "1/2 < \<bar>\<sigma> T\<bar>" by linarith
  moreover have "\<bar>\<sigma> T\<bar> \<le> Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV)"
    using bnd unfolding bounded_function_bdd_above by (intro cSUP_upper) auto
  ultimately show ?thesis by linarith
qed

text \<open>The local estimate, with the Hoelder constant in both terms.\<close>
(* Proof estimate of Theorem 5.2: the active-cell proxy against the target. *)
lemma multivariate_H2_holder_bound:
  fixes r0 :: "'n::finite" and f :: "(real, 'n) vec \<Rightarrow> real" and \<sigma> :: "real \<Rightarrow> real"
  assumes ab: "a < b" and N: "N > 0"
    and h: "h = (b - a) / N" and xs: "xs = unif_part a b N"
    and bnd: "bounded_function \<sigma>"
    and L: "0 < L" and \<alpha>: "0 < \<alpha>"
    and holder: "\<And>p q. (\<forall>r. p $ r \<in> {a..b}) \<Longrightarrow> (\<forall>r. q $ r \<in> {a..b}) \<Longrightarrow>
        \<bar>f p - f q\<bar> \<le> L * norm (p - q) powr \<alpha>"
    and j: "j \<in> {1..N}" and k: "k \<in> column_index r0 N"
    and col: "in_column r0 xs k z" and height: "z $ r0 \<in> {xs ! j .. xs ! (j + 1)}"
    and box: "\<forall>r. z $ r \<in> {a..b}"
  defines "S \<equiv> Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV)"
  shows "\<bar>local_proxy r0 xs k j \<sigma> f w z - f z\<bar>
           \<le> L * h powr \<alpha> * (real CARD('n) powr (\<alpha>/2) + S)"
proof -
  have hpos: "h > 0" using h_pos[OF ab N h] .
  have S_bound: "\<bar>\<sigma> t\<bar> \<le> S" for t
    unfolding S_def using bnd unfolding bounded_function_bdd_above by (intro cSUP_upper) auto
  have S0: "0 \<le> S" using S_bound[of 0] by linarith
  have jm1: "j - 1 \<in> {0..N}" and j0: "j \<in> {0..N}" using j by auto
  have b1: "\<forall>r. sample_point r0 xs k (j - 1) $ r \<in> {a..b}"
    using sample_point_in_box[OF ab N h xs jm1 k] .
  have b2: "\<forall>r. sample_point r0 xs k j $ r \<in> {a..b}"
    using sample_point_in_box[OF ab N h xs j0 k] .
  have pw: "(sqrt (real CARD('n)) * h) powr \<alpha> = real CARD('n) powr (\<alpha>/2) * h powr \<alpha>"
  proof -
    have "sqrt (real CARD('n)) = real CARD('n) powr (1/2)" by (simp add: powr_half_sqrt)
    then have "sqrt (real CARD('n)) powr \<alpha> = real CARD('n) powr (\<alpha>/2)"
      by (simp add: powr_powr)
    then show ?thesis using hpos by (simp add: powr_mult)
  qed
  define A where "A = f (sample_point r0 xs k (j - 1)) - f z"
  define B where "B = f (sample_point r0 xs k j) - f (sample_point r0 xs k (j - 1))"
  define C where "C = \<sigma> (w * column_sign r0 xs k j z * norm (z - grid_point r0 xs k j))"
  have t1: "\<bar>A\<bar> \<le> L * h powr \<alpha> * real CARD('n) powr (\<alpha>/2)"
  proof -
    have d1: "norm (sample_point r0 xs k (j - 1) - z) \<le> sqrt (real CARD('n)) * h"
      using z_to_sample_dist_sqrt[OF ab N h xs j k col height] by (simp add: norm_minus_commute)
    have "\<bar>A\<bar> \<le> L * norm (sample_point r0 xs k (j - 1) - z) powr \<alpha>"
      unfolding A_def by (rule holder[OF b1 box])
    also have "\<dots> \<le> L * (sqrt (real CARD('n)) * h) powr \<alpha>"
      using d1 L \<alpha> by (intro mult_left_mono powr_mono2) auto
    also have "\<dots> = L * h powr \<alpha> * real CARD('n) powr (\<alpha>/2)" unfolding pw by simp
    finally show ?thesis .
  qed
  have t2: "\<bar>B\<bar> \<le> L * h powr \<alpha>"
  proof -
    have d2: "norm (sample_point r0 xs k j - sample_point r0 xs k (j - 1)) \<le> h"
      by (rule sample_point_adjacent_dist[OF ab N h xs j])
    have "\<bar>B\<bar> \<le> L * norm (sample_point r0 xs k j - sample_point r0 xs k (j - 1)) powr \<alpha>"
      unfolding B_def by (rule holder[OF b2 b1])
    also have "\<dots> \<le> L * h powr \<alpha>"
      using d2 L \<alpha> by (intro mult_left_mono powr_mono2) auto
    finally show ?thesis .
  qed
  have t3: "\<bar>C\<bar> \<le> S" unfolding C_def by (rule S_bound)
  have Lh0: "0 \<le> L * h powr \<alpha>" using L by simp
  have eq: "local_proxy r0 xs k j \<sigma> f w z - f z = A + B * C"
    unfolding local_proxy_def A_def B_def C_def by simp
  have "\<bar>A + B * C\<bar> \<le> \<bar>A\<bar> + \<bar>B\<bar> * \<bar>C\<bar>"
    using abs_triangle_ineq[of A "B * C"] by (simp add: abs_mult)
  also have "\<dots> \<le> L * h powr \<alpha> * real CARD('n) powr (\<alpha>/2) + (L * h powr \<alpha>) * S"
    by (intro add_mono mult_mono t1 t2 t3 Lh0 abs_ge_zero)
  also have "\<dots> = L * h powr \<alpha> * (real CARD('n) powr (\<alpha>/2) + S)"
    by (simp add: algebra_simps)
  finally show ?thesis unfolding eq .
qed

text \<open>
  The rate.  The additive constant \<open>c\<close> is the room left for the saturated terms, and can be
  taken as small as desired at the price of a larger weight threshold.
\<close>
(* Theorem 5.2 with the constant L h^alpha (d^(alpha/2) + sup|sigma|), in every dimension. *)
theorem multivariate_holder_rate:
  fixes a b :: real and f :: "(real, 'n::finite) vec \<Rightarrow> real" and r0 :: "'n::finite"
  fixes \<sigma> :: "real \<Rightarrow> real" and L \<alpha> c :: real and N :: nat
  assumes sigmoidal_function: "sigmoidal \<sigma>"
  assumes bounded_sigmoidal: "bounded_function \<sigma>"
  assumes a_lt_b: "a < b"
  assumes N_pos: "N > 0"
  assumes L_pos: "L > 0"
  assumes \<alpha>_pos: "0 < \<alpha>" and \<alpha>_le1: "\<alpha> \<le> 1"
  assumes f_cont_on: "continuous_on {z. \<forall>r. z $ r \<in> {a..b}} f"
  assumes f_holder: "\<And>p q. (\<forall>r. p $ r \<in> {a..b}) \<Longrightarrow> (\<forall>r. q $ r \<in> {a..b}) \<Longrightarrow>
      \<bar>f p - f q\<bar> \<le> L * norm (p - q) powr \<alpha>"
  assumes c_pos: "0 < c"
  shows "\<exists>w0>0. \<forall>w\<ge>w0. \<forall>z. (\<forall>r. z $ r \<in> {a..b}) \<longrightarrow>
      \<bar>multivariate_network \<sigma> f r0 (unif_part a b N) N w z - f z\<bar>
        < (c + L * (b - a) powr \<alpha>
                * (real CARD('n) powr (\<alpha>/2) + Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV))) / real N powr \<alpha>"
proof -
  define S where "S = Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV)"
  define xs where "xs = unif_part a b N"
  define h where "h = (b - a) / N"
  have hpos: "h > 0" using h_pos[OF a_lt_b N_pos h_def] .
  have Npowr_pos: "real N powr \<alpha> > 0" using N_pos by simp

  obtain M where M_prop: "\<forall>p. (\<forall>r. p $ r \<in> {a..b}) \<longrightarrow> \<bar>f p\<bar> \<le> M"
    using f_bounded_on_box[OF f_cont_on] by blast
  define z0 :: "(real, 'n) vec" where "z0 = (\<chi> r. a)"
  have z0_in_box: "\<forall>r. z0 $ r \<in> {a..b}" unfolding z0_def using a_lt_b by simp
  have M_nonneg: "M \<ge> 0" using M_prop z0_in_box by fastforce
  have f_bound: "\<And>p. (\<forall>r. p $ r \<in> {a..b}) \<Longrightarrow> \<bar>f p\<bar> \<le> M" using M_prop by blast

  define Df where "Df = L * h powr \<alpha>"
  have Df_nonneg: "0 \<le> Df" unfolding Df_def using L_pos by simp
  have df_bound: "\<And>k' j'. k' \<in> column_index r0 N \<Longrightarrow> j' \<in> {1..N} \<Longrightarrow>
      \<bar>f (sample_point r0 xs k' j') - f (sample_point r0 xs k' (j' - 1))\<bar> \<le> Df"
  proof -
    fix k' j' assume k'r: "k' \<in> column_index r0 N" and j'r: "j' \<in> {1..N}"
    have j'_box: "j' \<in> {0..N}" and jm1_box: "j' - 1 \<in> {0..N}" using j'r by auto
    have b1: "\<forall>r. sample_point r0 xs k' j' $ r \<in> {a..b}"
      using sample_point_in_box[OF a_lt_b N_pos h_def xs_def j'_box k'r] .
    have b2: "\<forall>r. sample_point r0 xs k' (j' - 1) $ r \<in> {a..b}"
      using sample_point_in_box[OF a_lt_b N_pos h_def xs_def jm1_box k'r] .
    have d: "norm (sample_point r0 xs k' j' - sample_point r0 xs k' (j' - 1)) \<le> h"
      using sample_point_adjacent_dist[OF a_lt_b N_pos h_def xs_def j'r] .
    have "\<bar>f (sample_point r0 xs k' j') - f (sample_point r0 xs k' (j' - 1))\<bar>
        \<le> L * norm (sample_point r0 xs k' j' - sample_point r0 xs k' (j' - 1)) powr \<alpha>"
      using f_holder[OF b1 b2] .
    also have "\<dots> \<le> L * h powr \<alpha>"
      using d L_pos \<alpha>_pos by (intro mult_left_mono powr_mono2) auto
    finally show "\<bar>f (sample_point r0 xs k' j') - f (sample_point r0 xs k' (j' - 1))\<bar> \<le> Df"
      unfolding Df_def .
  qed

  define Nc where "Nc = real (card (column_index r0 N))"
  have Nc_nonneg: "Nc \<ge> 0" unfolding Nc_def by simp
  define B where "B = Nc * (real N * Df) + Nc * M + (real N - 1) * Df + M"
  have N_ge_1: "real N \<ge> 1" using N_pos by simp
  have B_nonneg: "B \<ge> 0"
    unfolding B_def using Nc_nonneg Df_nonneg M_nonneg N_ge_1 by simp
  define \<epsilon>' where "\<epsilon>' = c / (real N powr \<alpha> * (B + 1))"
  have \<epsilon>'_pos: "\<epsilon>' > 0" unfolding \<epsilon>'_def using Npowr_pos B_nonneg c_pos by simp

  have hhalf_pos: "h / 2 > 0" using hpos by simp
  obtain \<omega> where \<omega>_spec: "\<omega> > 0 \<and> (\<forall>w \<ge> \<omega>. \<forall>z' q :: (real, 'n) vec. \<forall>s::real. s = 1 \<or> s = -1 \<longrightarrow>
                     norm (z' - q) \<ge> h / 2 \<longrightarrow>
                     \<bar>\<sigma> (w * s * norm (z' - q)) - (if s = 1 then 1 else 0)\<bar> < \<epsilon>')"
    using sigma_inactive_node_bound[OF sigmoidal_function \<epsilon>'_pos hhalf_pos] ..
  have \<omega>_pos: "\<omega> > 0" using \<omega>_spec by (rule conjunct1)
  have \<omega>_prop: "\<forall>w \<ge> \<omega>. \<forall>z' q :: (real, 'n) vec. \<forall>s::real. s = 1 \<or> s = -1 \<longrightarrow>
                     norm (z' - q) \<ge> h / 2 \<longrightarrow>
                     \<bar>\<sigma> (w * s * norm (z' - q)) - (if s = 1 then 1 else 0)\<bar> < \<epsilon>'"
    using \<omega>_spec by (rule conjunct2)

  have H1_lt: "B * \<epsilon>' < c / real N powr \<alpha>"
  proof -
    have "B * \<epsilon>' = (B / (B + 1)) * (c / real N powr \<alpha>)"
      unfolding \<epsilon>'_def using B_nonneg by (simp add: field_simps)
    also have "\<dots> < 1 * (c / real N powr \<alpha>)"
    proof (rule mult_strict_right_mono)
      show "B / (B + 1) < 1" using B_nonneg by (simp add: divide_less_eq)
      show "0 < c / real N powr \<alpha>" using Npowr_pos c_pos by simp
    qed
    also have "\<dots> = c / real N powr \<alpha>" by simp
    finally show ?thesis .
  qed
  have hpow: "h powr \<alpha> = (b - a) powr \<alpha> / real N powr \<alpha>"
    unfolding h_def using a_lt_b by (simp add: powr_divide)

  show ?thesis
  proof (intro exI[where x = \<omega>] conjI \<omega>_pos allI impI)
    fix w :: real and z :: "(real, 'n) vec"
    assume w_ge: "\<omega> \<le> w" and z_in_box: "\<forall>r. z $ r \<in> {a..b}"
    have step0: "\<forall>z' q :: (real, 'n) vec. \<forall>s::real. s = 1 \<or> s = -1 \<longrightarrow>
                   norm (z' - q) \<ge> h / 2 \<longrightarrow>
                   \<bar>\<sigma> (w * s * norm (z' - q)) - (if s = 1 then 1 else 0)\<bar> < \<epsilon>'"
      using \<omega>_prop w_ge by blast
    obtain k j where k_range: "k \<in> column_index r0 N" and j_range: "j \<in> {1..N}"
        and z_in_column: "in_column r0 xs k z" and z_height: "z $ r0 \<in> {xs ! j .. xs ! (j + 1)}"
      using exists_column_and_height[OF a_lt_b N_pos h_def xs_def z_in_box] by blast

    have H1: "\<bar>multivariate_network \<sigma> f r0 xs N w z - local_proxy r0 xs k j \<sigma> f w z\<bar>
        \<le> B * \<epsilon>'"
    proof -
      have raw: "\<bar>multivariate_network \<sigma> f r0 xs N w z - local_proxy r0 xs k j \<sigma> f w z\<bar>
          \<le> (real (card (column_index r0 N)) * (real N * (Df * \<epsilon>'))
                + real (card (column_index r0 N)) * (M * \<epsilon>'))
              + ((real N - 1) * (Df * \<epsilon>') + M * \<epsilon>')"
        using multivariate_network_H1_bound[OF a_lt_b N_pos h_def xs_def \<epsilon>'_pos f_bound
          Df_nonneg df_bound k_range j_range z_height z_in_column z_in_box step0] .
      show ?thesis using raw unfolding B_def Nc_def by (simp add: algebra_simps)
    qed

    have H2: "\<bar>local_proxy r0 xs k j \<sigma> f w z - f z\<bar>
        \<le> L * h powr \<alpha> * (real CARD('n) powr (\<alpha>/2) + S)"
      unfolding S_def
      by (rule multivariate_H2_holder_bound[OF a_lt_b N_pos h_def xs_def bounded_sigmoidal
            L_pos \<alpha>_pos f_holder j_range k_range z_in_column z_height z_in_box])

    have "\<bar>multivariate_network \<sigma> f r0 xs N w z - f z\<bar>
        \<le> \<bar>multivariate_network \<sigma> f r0 xs N w z - local_proxy r0 xs k j \<sigma> f w z\<bar>
          + \<bar>local_proxy r0 xs k j \<sigma> f w z - f z\<bar>"
      by linarith
    also have "\<dots> < c / real N powr \<alpha> + L * h powr \<alpha> * (real CARD('n) powr (\<alpha>/2) + S)"
      using H1 H1_lt H2 by linarith
    also have "\<dots> = (c + L * (b - a) powr \<alpha> * (real CARD('n) powr (\<alpha>/2) + S)) / real N powr \<alpha>"
      unfolding hpow by (simp add: add_divide_distrib)
    finally show "\<bar>multivariate_network \<sigma> f r0 (unif_part a b N) N w z - f z\<bar>
        < (c + L * (b - a) powr \<alpha>
                * (real CARD('n) powr (\<alpha>/2) + Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV))) / real N powr \<alpha>"
      unfolding S_def[symmetric] xs_def[symmetric] .
  qed
qed

subsection \<open>The rate in supremum form\<close>

(* Theorem 5.2, corrected constant: all sufficiently large weights, strict supremum. *)
theorem multivariate_holder_rate_sup:
  fixes f :: "(real, 'n::finite) vec \<Rightarrow> real" and r0 :: 'n
  assumes sig: "sigmoidal \<sigma>" and bnd: "bounded_function \<sigma>"
    and ab: "a < b" and N: "0 < N" and L: "0 < L"
    and alpha: "0 < alpha" and alpha1: "alpha \<le> 1"
    and fc: "continuous_on {z. \<forall>r. z$r \<in> {a..b}} f"
    and holder: "\<And>x y. (\<forall>r. x$r \<in> {a..b}) \<Longrightarrow> (\<forall>r. y$r \<in> {a..b})
      \<Longrightarrow> \<bar>f x-f y\<bar> \<le> L*norm (x-y) powr alpha"
    and c: "0 < c"
  shows "\<exists>w0>0. \<forall>w\<ge>w0.
    Sup ((\<lambda>z. \<bar>multivariate_network \<sigma> f r0 (unif_part a b N) N w z-f z\<bar>)
      ` {z. \<forall>r. z$r \<in> {a..b}}) <
    (c + L*(b-a) powr alpha*
      (real CARD('n) powr (alpha/2) + Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV))) / real N powr alpha"
proof -
  let ?A = "L*(b-a) powr alpha*(real CARD('n) powr (alpha/2) + Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV))"
  have c2: "0 < c/2" using c by simp
  obtain w0 where w0: "0 < w0" and bd: "\<forall>w\<ge>w0. \<forall>z. (\<forall>r. z$r \<in> {a..b}) \<longrightarrow>
      \<bar>multivariate_network \<sigma> f r0 (unif_part a b N) N w z-f z\<bar> <
      (c/2+?A) / real N powr alpha"
    using multivariate_holder_rate[OF sig bnd ab N L alpha alpha1 fc holder c2] by blast
  have ne: "{z :: (real, 'n) vec. \<forall>r. z$r \<in> {a..b}} \<noteq> {}"
    using ab by (auto intro!: exI[where x="\<chi> r. a"])
  show ?thesis
  proof (intro exI[where x=w0] conjI w0 allI impI)
    fix w assume w: "w0 \<le> w"
    have sup: "Sup ((\<lambda>z. \<bar>multivariate_network \<sigma> f r0 (unif_part a b N) N w z-f z\<bar>)
      ` {z. \<forall>r. z$r \<in> {a..b}}) \<le> (c/2+?A) / real N powr alpha"
      by (rule cSup_least) (use ne in simp, use bd w in fastforce)
    have "(c/2+?A) / real N powr alpha < (c+?A) / real N powr alpha"
      using N c by (intro divide_strict_right_mono) auto
    then show "Sup ((\<lambda>z. \<bar>multivariate_network \<sigma> f r0 (unif_part a b N) N w z-f z\<bar>)
      ` {z. \<forall>r. z$r \<in> {a..b}}) < (c+?A) / real N powr alpha"
      using sup by linarith
  qed
qed

subsection \<open>The bound printed in the source\<close>

text \<open>
  In two dimensions the bound printed in Theorem 5.2 of the source holds for every bounded
  sigmoidal activation whose supremum is at most \<open>2\<^sup>\<alpha>\<^sup>/\<^sup>2\<close>.
\<close>
(* Theorem 5.2 as printed, under the additional hypothesis sup|sigma| <= 2^(alpha/2). *)
theorem holder_rate_printed_bound:
  fixes f :: "(real, 'n::finite) vec \<Rightarrow> real" and r0 :: 'n
  assumes two: "CARD('n) = 2"
    and sig: "sigmoidal \<sigma>" and bnd: "bounded_function \<sigma>"
    and ab: "a < b" and N: "0 < N" and L: "0 < L"
    and alpha: "0 < alpha" and alpha1: "alpha \<le> 1"
    and fc: "continuous_on {z. \<forall>r. z$r \<in> {a..b}} f"
    and holder: "\<And>x y. (\<forall>r. x$r \<in> {a..b}) \<Longrightarrow> (\<forall>r. y$r \<in> {a..b})
      \<Longrightarrow> \<bar>f x-f y\<bar> \<le> L*norm (x-y) powr alpha"
    and small: "Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV) \<le> 2 powr (alpha/2)"
  shows "\<exists>w0>0. \<forall>w\<ge>w0.
    Sup ((\<lambda>z. \<bar>multivariate_network \<sigma> f r0 (unif_part a b N) N w z-f z\<bar>)
      ` {z. \<forall>r. z$r \<in> {a..b}}) <
    (L * 2 powr (alpha/2+1) * (b-a) powr alpha
      + 2 powr (alpha/2) * (b-a) powr alpha * Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV)
      + Sup ((\<lambda>z. \<bar>f z\<bar>) ` {z. \<forall>r. z$r \<in> {a..b}})) / real N powr alpha"
proof -
  define S where "S = Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV)"
  define T where "T = (2::real) powr (alpha/2)"
  define P where "P = (b - a) powr alpha"
  define F where "F = Sup ((\<lambda>z. \<bar>f z\<bar>) ` {z :: (real, 'n) vec. \<forall>r. z$r \<in> {a..b}})"
  have S0: "0 < S" unfolding S_def by (rule sigmoidal_sup_pos[OF sig bnd])
  have T0: "0 < T" unfolding T_def by simp
  have P0: "0 < P" unfolding P_def using ab by simp
  have ST: "S \<le> T" using small unfolding S_def T_def .
  have F0: "0 \<le> F"
  proof -
    obtain M where M: "\<forall>p. (\<forall>r. p $ r \<in> {a..b}) \<longrightarrow> \<bar>f p\<bar> \<le> M"
      using f_bounded_on_box[OF fc] by blast
    have bdd: "bdd_above ((\<lambda>z. \<bar>f z\<bar>) ` {z :: (real, 'n) vec. \<forall>r. z$r \<in> {a..b}})"
      by (rule bdd_aboveI[where M = M]) (use M in auto)
    have mem: "(\<chi> r. a) \<in> {z :: (real, 'n) vec. \<forall>r. z$r \<in> {a..b}}" using ab by simp
    have "\<bar>f (\<chi> r. a)\<bar> \<le> F" unfolding F_def by (rule cSUP_upper[OF mem bdd])
    then show ?thesis by linarith
  qed
  define c where "c = T * P * S / 2"
  have c0: "0 < c" unfolding c_def using T0 P0 S0 by simp
  have card: "real CARD('n) powr (alpha/2) = T" unfolding T_def using two by simp
  obtain w0 where w0: "0 < w0" and bd: "\<forall>w\<ge>w0.
      Sup ((\<lambda>z. \<bar>multivariate_network \<sigma> f r0 (unif_part a b N) N w z-f z\<bar>)
        ` {z. \<forall>r. z$r \<in> {a..b}}) < (c + L * P * (T + S)) / real N powr alpha"
    using multivariate_holder_rate_sup[OF sig bnd ab N L alpha alpha1 fc holder c0, of r0]
    unfolding card S_def[symmetric] P_def[symmetric] by blast
  define X where "X = L * P * T"
  define Y where "Y = L * P * S"
  define Z where "Z = T * P * S"
  have YX: "Y \<le> X" unfolding X_def Y_def using ST L P0 by (intro mult_left_mono) auto
  have Z0: "0 < Z" unfolding Z_def using T0 P0 S0 by simp
  have T2: "(2::real) powr (alpha/2+1) = 2 * T" unfolding T_def by (simp add: powr_add)
  have n1: "L * 2 powr (alpha/2+1) * P + T * P * S + F = 2 * X + Z + F"
    unfolding T2 X_def Z_def by (simp add: algebra_simps)
  have n2: "c + L * P * (T + S) = Z / 2 + X + Y"
    unfolding c_def X_def Y_def Z_def by (simp add: algebra_simps)
  have le: "(c + L * P * (T + S)) / real N powr alpha
      \<le> (L * 2 powr (alpha/2+1) * P + T * P * S + F) / real N powr alpha"
    unfolding n1 n2 using YX Z0 F0 by (intro divide_right_mono) auto
  show ?thesis
  proof (intro exI[where x=w0] conjI w0 allI impI)
    fix w assume w: "w0 \<le> w"
    show "Sup ((\<lambda>z. \<bar>multivariate_network \<sigma> f r0 (unif_part a b N) N w z-f z\<bar>)
        ` {z. \<forall>r. z$r \<in> {a..b}}) <
      (L * 2 powr (alpha/2+1) * (b-a) powr alpha
        + 2 powr (alpha/2) * (b-a) powr alpha * Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV)
        + Sup ((\<lambda>z. \<bar>f z\<bar>) ` {z. \<forall>r. z$r \<in> {a..b}})) / real N powr alpha"
      using bd w le unfolding S_def T_def P_def F_def by fastforce
  qed
qed

(* Theorem 5.2 as printed, for activations with values in the unit interval. *)
corollary holder_rate_printed_bound_unit_range:
  fixes f :: "(real, 'n::finite) vec \<Rightarrow> real" and r0 :: 'n
  assumes two: "CARD('n) = 2"
    and sig: "sigmoidal \<sigma>" and range: "\<And>t. 0 \<le> \<sigma> t \<and> \<sigma> t \<le> 1"
    and ab: "a < b" and N: "0 < N" and L: "0 < L"
    and alpha: "0 < alpha" and alpha1: "alpha \<le> 1"
    and fc: "continuous_on {z. \<forall>r. z$r \<in> {a..b}} f"
    and holder: "\<And>x y. (\<forall>r. x$r \<in> {a..b}) \<Longrightarrow> (\<forall>r. y$r \<in> {a..b})
      \<Longrightarrow> \<bar>f x-f y\<bar> \<le> L*norm (x-y) powr alpha"
  shows "\<exists>w0>0. \<forall>w\<ge>w0.
    Sup ((\<lambda>z. \<bar>multivariate_network \<sigma> f r0 (unif_part a b N) N w z-f z\<bar>)
      ` {z. \<forall>r. z$r \<in> {a..b}}) <
    (L * 2 powr (alpha/2+1) * (b-a) powr alpha
      + 2 powr (alpha/2) * (b-a) powr alpha * Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV)
      + Sup ((\<lambda>z. \<bar>f z\<bar>) ` {z. \<forall>r. z$r \<in> {a..b}})) / real N powr alpha"
proof -
  have bnd: "bounded_function \<sigma>"
    unfolding bounded_function_bdd_above by (rule bdd_aboveI[where M = 1]) (use range in auto)
  have "Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV) \<le> 1" by (rule cSUP_least) (use range in auto)
  moreover have "(1::real) \<le> 2 powr (alpha/2)"
    using alpha by (intro ge_one_powr_ge_zero) auto
  ultimately have small: "Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV) \<le> 2 powr (alpha/2)" by linarith
  show ?thesis
    by (rule holder_rate_printed_bound[OF two sig bnd ab N L alpha alpha1 fc holder small])
qed

end
