section \<open>A counterexample to the printed bound of Theorem 5.2\<close>

theory Theorem_5_2_Counterexample
  imports Multivariate_Approximation
begin

(* Audit of Theorem 5.2: a bounded Borel sigmoidal activation allowed by its hypotheses. *)
definition spike_activation :: "real \<Rightarrow> real" where
  "spike_activation t = (if t = 0 then 10 else if t < 0 then 0 else 1)"

(* Audit of Theorem 5.2: the exceptional value at zero does not change the sigmoidal limits. *)
lemma spike_activation_sigmoidal: "sigmoidal spike_activation"
proof -
  have bot: "(spike_activation \<longlongrightarrow> 0) at_bot"
    by (rule tendsto_eventually, subst eventually_at_bot_dense)
       (rule exI[where x=0], auto simp: spike_activation_def)
  have top: "(spike_activation \<longlongrightarrow> 1) at_top"
    by (rule tendsto_eventually, subst eventually_at_top_dense)
       (rule exI[where x=0], auto simp: spike_activation_def)
  show ?thesis unfolding sigmoidal_def using bot top by simp
qed

(* Audit of Theorem 5.2: boundedness and exact activation supremum. *)
lemma spike_activation_bounded: "bounded_function spike_activation"
  unfolding bounded_function_bdd_above
  by (rule bdd_aboveI[of _ 10]) (auto simp: spike_activation_def)

(* Audit of Theorem 5.2: the activation is measurable, so nonmeasurability is not the issue. *)
lemma spike_activation_measurable: "spike_activation \<in> borel_measurable borel"
  unfolding spike_activation_def by measurable

(* Audit of Theorem 5.2: its activation-norm parameter equals ten. *)
lemma spike_activation_sup:
  "Sup ((\<lambda>t. \<bar>spike_activation t\<bar>) ` UNIV) = 10"
proof (rule antisym)
  show "Sup ((\<lambda>t. \<bar>spike_activation t\<bar>) ` UNIV) \<le> 10"
    by (rule cSup_least) (auto simp: spike_activation_def)
  show "10 \<le> Sup ((\<lambda>t. \<bar>spike_activation t\<bar>) ` UNIV)"
    using cSUP_upper[OF UNIV_I, of "\<lambda>t. \<bar>spike_activation t\<bar>" 0]
      spike_activation_bounded unfolding bounded_function_bdd_above spike_activation_def by simp
qed

(* Auxiliary for the Theorem 5.2 counterexample: exact activation of a negative radial argument. *)
lemma spike_activation_negative_norm:
  fixes v :: "'a::real_normed_vector"
  assumes w: "0 < w"
  shows "spike_activation (-(w * norm v)) = (if v = 0 then 10 else 0)"
  using w unfolding spike_activation_def by auto

(* Auxiliary for the Theorem 5.2 counterexample: the three columns of its two-dimensional grid. *)
lemma bool_three_columns:
  "column_index True 3 =
    {(\<lambda>r. if r then undefined else 1), (\<lambda>r. if r then undefined else 2),
     (\<lambda>r. if r then undefined else 3)}"
proof -
  have mem: "\<And>k. k \<in> column_index True 3 \<longleftrightarrow> k True = undefined \<and> k False \<in> {1..3}"
    unfolding column_index_def PiE_def extensional_def by auto
  have rep: "\<And>k :: bool \<Rightarrow> nat. k True = undefined \<Longrightarrow> k = (\<lambda>r. if r then undefined else k False)"
    by (rule ext) auto
  show ?thesis
    unfolding set_eq_iff mem
    using rep by (auto simp: fun_eq_iff atLeastAtMostSuc_conv numeral_3_eq_3)
qed

(* Audit of Theorem 5.2: equation (5.1) has error 95/3 for every positive weight. *)
lemma paper_5_2_counterexample_error:
  assumes w: "0 < w"
  shows "\<bar>multivariate_network spike_activation (\<lambda>z :: (real,bool) vec. 10 * z$True)
      True (unif_part 0 1 3) 3 w (\<chi> r. 1/6) - 10 * (1/6)\<bar> = 95/3"
  using w
  unfolding multivariate_network_def bool_three_columns
  by (simp add: unif_part_def sample_point_def grid_point_def column_sign_def
      spike_activation_negative_norm vec_eq_iff atLeastAtMostSuc_conv numeral_3_eq_3
      fun_eq_iff all_bool_eq)

(* Audit of Theorem 5.2: the target is continuous on the paper's square. *)
lemma paper_5_2_target_continuous:
  "continuous_on {z :: (real,bool) vec. \<forall>r. z$r \<in> {0..1}} (\<lambda>z. 10*z$True)"
  by (intro continuous_intros)

(* Audit of Theorem 5.2: the target is Hoelder of order one with constant L = 10. *)
lemma paper_5_2_target_holder:
  fixes x y :: "(real,bool) vec"
  shows "\<bar>10*x$True - 10*y$True\<bar> \<le> 10 * norm (x-y) powr 1"
proof -
  have bd: "\<bar>(x-y)$True\<bar> \<le> norm (x-y)" by (rule component_le_norm_cart)
  have eq: "10*x$True - 10*y$True = 10*((x-y)$True)" by (simp add: algebra_simps)
  show ?thesis unfolding eq
    using mult_left_mono[OF bd, of 10] by (simp add: abs_mult)
qed

(* Audit of Theorem 5.2: the target's supremum norm equals ten. *)
lemma paper_5_2_target_sup:
  "Sup ((\<lambda>z :: (real,bool) vec. \<bar>10*z$True\<bar>) ` {z. \<forall>r. z$r \<in> {0..1}}) = 10"
proof (rule antisym)
  have ne: "{z :: (real,bool) vec. \<forall>r. z$r \<in> {0..1}} \<noteq> {}"
    by (auto intro!: exI[where x=0])
  have bd: "\<And>z :: (real,bool) vec. (\<forall>r. z$r \<in> {0..1}) \<Longrightarrow> \<bar>10*z$True\<bar> \<le> 10"
    by (auto simp: abs_mult)
  show "Sup ((\<lambda>z :: (real,bool) vec. \<bar>10*z$True\<bar>) ` {z. \<forall>r. z$r \<in> {0..1}}) \<le> 10"
    by (rule cSup_least) (use ne in simp, use bd in blast)
  have mem: "(10::real) \<in> (\<lambda>z :: (real,bool) vec. \<bar>10*z$True\<bar>) ` {z. \<forall>r. z$r \<in> {0..1}}"
    by (rule image_eqI[where x="\<chi> r. 1"]) auto
  have bdd: "bdd_above ((\<lambda>z :: (real,bool) vec. \<bar>10*z$True\<bar>) ` {z. \<forall>r. z$r \<in> {0..1}})"
    by (rule bdd_aboveI[of _ 10]) (use bd in blast)
  show "10 \<le> Sup ((\<lambda>z :: (real,bool) vec. \<bar>10*z$True\<bar>) ` {z. \<forall>r. z$r \<in> {0..1}})"
    by (rule cSup_upper[OF mem bdd])
qed

(* Audit of Theorem 5.2: the printed bound at alpha = 1, L = S = M = 10 is too small. *)
lemma paper_5_2_printed_bound_too_small:
  "(10 * (2::real) powr (1/2+1) + 2 powr (1/2) * 10 + 10) / 3 < 95/3"
proof -
  have rt: "sqrt (2::real) < 2"
    using real_sqrt_less_iff[of 2 4] by simp
  have eq: "(2::real) powr (1/2+1) = sqrt 2 * 2"
    by (simp only: powr_add, simp add: powr_half_sqrt)
  show ?thesis unfolding eq using rt by (simp add: powr_half_sqrt; linarith)
qed

(* Audit of Theorem 5.2: no positive weight can satisfy its printed uniform error bound. *)
theorem paper_5_2_counterexample:
  assumes w: "0 < w"
  shows "\<not> (\<forall>z :: (real,bool) vec. (\<forall>r. z$r \<in> {0..1}) \<longrightarrow>
    \<bar>multivariate_network spike_activation (\<lambda>z. 10*z$True) True (unif_part 0 1 3) 3 w z
       - 10*z$True\<bar> <
       (10 * (2::real) powr (1/2+1) + 2 powr (1/2) * 10 + 10) / 3)"
proof
  assume bd: "\<forall>z :: (real,bool) vec. (\<forall>r. z$r \<in> {0..1}) \<longrightarrow>
    \<bar>multivariate_network spike_activation (\<lambda>z. 10*z$True) True (unif_part 0 1 3) 3 w z
       - 10*z$True\<bar> <
       (10 * (2::real) powr (1/2+1) + 2 powr (1/2) * 10 + 10) / 3"
  have point: "\<forall>r. (\<chi> r. 1/6 :: (real,bool) vec)$r \<in> {0..1}" by simp
  note at_point = bd[rule_format, OF point[rule_format]]
  show False
    using at_point paper_5_2_counterexample_error[OF w] paper_5_2_printed_bound_too_small
    by (simp only: vec_lambda_beta; linarith)
qed

subsection \<open>Continuous activations\<close>

(* Audit of Theorem 5.2: with a nonnegative activation and nonnegative coefficients, the
   network is at least any one of its terms. *)
lemma multivariate_network_ge_term:
  fixes f :: "(real, 'n::finite) vec \<Rightarrow> real"
  assumes s0: "\<And>t. 0 \<le> \<sigma> t"
    and inc: "\<And>k j. k \<in> column_index r0 N \<Longrightarrow> j \<in> {1..N}
        \<Longrightarrow> f (sample_point r0 xs k (j - 1)) \<le> f (sample_point r0 xs k j)"
    and bdry: "\<And>k. k \<in> column_index r0 N \<Longrightarrow> 0 \<le> f (sample_point r0 xs k 0)"
    and k: "k \<in> column_index r0 N" and j: "j \<in> {1..N}"
  shows "(f (sample_point r0 xs k j) - f (sample_point r0 xs k (j - 1)))
           * \<sigma> (w * column_sign r0 xs k j z * norm (z - grid_point r0 xs k j))
         \<le> multivariate_network \<sigma> f r0 xs N w z"
proof -
  define T where "T k j = (f (sample_point r0 xs k j) - f (sample_point r0 xs k (j - 1)))
      * \<sigma> (w * column_sign r0 xs k j z * norm (z - grid_point r0 xs k j))" for k j
  have T0: "0 \<le> T k j" if "k \<in> column_index r0 N" "j \<in> {1..N}" for k j
    unfolding T_def using inc[OF that] s0 by (intro mult_nonneg_nonneg) auto
  have "T k j \<le> (\<Sum>j\<in>{1..N}. T k j)"
    by (rule member_le_sum[OF j]) (use T0 k in auto)
  also have "\<dots> \<le> (\<Sum>k\<in>column_index r0 N. \<Sum>j\<in>{1..N}. T k j)"
    by (rule member_le_sum[OF k]) (auto intro!: sum_nonneg T0 simp: finite_column_index)
  finally have main: "T k j \<le> (\<Sum>k\<in>column_index r0 N. \<Sum>j\<in>{1..N}. T k j)" .
  have "0 \<le> (\<Sum>k\<in>column_index r0 N. f (sample_point r0 xs k 0)
      * \<sigma> (w * column_sign r0 xs k 0 z * norm (z - sigma_anchor r0 xs k 0)))"
    by (intro sum_nonneg mult_nonneg_nonneg bdry s0)
  then show ?thesis using main unfolding multivariate_network_def T_def by linarith
qed

(* Audit of Theorem 5.2: at the first centre the network is at least (10/3) sigma(0). *)
lemma paper_5_2_network_lower_bound:
  assumes s0: "\<And>t. 0 \<le> \<sigma> t"
  shows "10 / 3 * \<sigma> 0
    \<le> multivariate_network \<sigma> (\<lambda>z :: (real,bool) vec. 10 * z$True) True (unif_part 0 1 3) 3 w
        (\<chi> r. 1/6)"
proof -
  define k :: "bool \<Rightarrow> nat" where "k = (\<lambda>r. if r then undefined else 1)"
  have kin: "k \<in> column_index True 3" unfolding bool_three_columns k_def by simp
  have j: "(1::nat) \<in> {1..3}" by simp
  have inc: "10 * sample_point True (unif_part 0 1 3) k' (j - 1) $ True
      \<le> 10 * sample_point True (unif_part 0 1 3) k' j $ True" if "j \<in> {1..3}" for k' :: "bool \<Rightarrow> nat" and j
    using that by (auto simp: sample_point_def unif_part_def atLeastAtMostSuc_conv numeral_3_eq_3)
  have bdry: "0 \<le> 10 * sample_point True (unif_part 0 1 3) k' 0 $ True" for k' :: "bool \<Rightarrow> nat"
    by (simp add: sample_point_def unif_part_def)
  have t: "(10 * sample_point True (unif_part 0 1 3) k 1 $ True
          - 10 * sample_point True (unif_part 0 1 3) k (1 - 1) $ True)
        * \<sigma> (w * column_sign True (unif_part 0 1 3) k 1 (\<chi> r. 1/6)
             * norm ((\<chi> r. 1/6) - grid_point True (unif_part 0 1 3) k 1))
      \<le> multivariate_network \<sigma> (\<lambda>z :: (real,bool) vec. 10 * z$True) True (unif_part 0 1 3) 3 w
          (\<chi> r. 1/6)"
    by (rule multivariate_network_ge_term[where f = "\<lambda>z :: (real,bool) vec. 10 * z$True",
          OF s0 inc bdry kin j])
  have z0: "(\<chi> r. 1/6) - grid_point True (unif_part 0 1 3) k 1 = (0 :: (real,bool) vec)"
    unfolding k_def by (simp add: grid_point_def unif_part_def vec_eq_iff)
  have c: "10 * sample_point True (unif_part 0 1 3) k 1 $ True
      - 10 * sample_point True (unif_part 0 1 3) k (1 - 1) $ True = 10 / 3"
    by (simp add: sample_point_def unif_part_def)
  show ?thesis using t unfolding z0 c by simp
qed

(* Audit of Theorem 5.2: the printed bound fails for every nonnegative activation that takes
   the value 10 at zero. *)
theorem paper_5_2_counterexample_general:
  assumes s0: "\<And>t. 0 \<le> \<sigma> t" and s10: "\<sigma> 0 = 10"
  shows "\<not> (\<forall>z :: (real,bool) vec. (\<forall>r. z$r \<in> {0..1}) \<longrightarrow>
    \<bar>multivariate_network \<sigma> (\<lambda>z. 10*z$True) True (unif_part 0 1 3) 3 w z - 10*z$True\<bar> <
       (10 * (2::real) powr (1/2+1) + 2 powr (1/2) * 10 + 10) / 3)"
proof
  assume bd: "\<forall>z :: (real,bool) vec. (\<forall>r. z$r \<in> {0..1}) \<longrightarrow>
    \<bar>multivariate_network \<sigma> (\<lambda>z. 10*z$True) True (unif_part 0 1 3) 3 w z - 10*z$True\<bar> <
       (10 * (2::real) powr (1/2+1) + 2 powr (1/2) * 10 + 10) / 3"
  have point: "\<forall>r. (\<chi> r. 1/6 :: (real,bool) vec)$r \<in> {0..1}" by simp
  note at_point = bd[rule_format, OF point[rule_format]]
  have "100 / 3 \<le> multivariate_network \<sigma> (\<lambda>z :: (real,bool) vec. 10 * z$True) True
      (unif_part 0 1 3) 3 w (\<chi> r. 1/6)"
    using paper_5_2_network_lower_bound[where \<sigma> = \<sigma> and w = w, OF s0] unfolding s10 by simp
  then show False
    using at_point paper_5_2_printed_bound_too_small
    by (simp only: vec_lambda_beta; linarith)
qed

(* Audit of Theorem 5.2: a continuous activation with values in [0,10] and value 10 at zero. *)
definition tent_activation :: "real \<Rightarrow> real" where
  "tent_activation t = 10 * max 0 (1 - \<bar>t\<bar>) + max 0 (min 1 (t - 1))"

(* Audit of Theorem 5.2: the activation is continuous. *)
lemma tent_activation_continuous: "continuous_on UNIV tent_activation"
  unfolding tent_activation_def by (intro continuous_intros)

(* Audit of Theorem 5.2: its values lie in [0,10]. *)
lemma tent_activation_range: "0 \<le> tent_activation t \<and> tent_activation t \<le> 10"
  unfolding tent_activation_def by (auto simp: max_def min_def abs_if)

(* Audit of Theorem 5.2: its value at zero. *)
lemma tent_activation_zero: "tent_activation 0 = 10"
  unfolding tent_activation_def by simp

(* Audit of Theorem 5.2: it is sigmoidal. *)
lemma tent_activation_sigmoidal: "sigmoidal tent_activation"
proof -
  have bot: "(tent_activation \<longlongrightarrow> 0) at_bot"
    by (rule tendsto_eventually, subst eventually_at_bot_dense)
       (rule exI[where x="-1"], auto simp: tent_activation_def)
  have top: "(tent_activation \<longlongrightarrow> 1) at_top"
    by (rule tendsto_eventually, subst eventually_at_top_dense)
       (rule exI[where x=2], auto simp: tent_activation_def)
  show ?thesis unfolding sigmoidal_def using bot top by simp
qed

(* Audit of Theorem 5.2: it is bounded. *)
lemma tent_activation_bounded: "bounded_function tent_activation"
  unfolding bounded_function_bdd_above
  by (rule bdd_aboveI[of _ 10]) (use tent_activation_range in \<open>auto simp: abs_le_iff intro: order_trans\<close>)

(* Audit of Theorem 5.2: its activation-norm parameter equals ten. *)
lemma tent_activation_sup: "Sup ((\<lambda>t. \<bar>tent_activation t\<bar>) ` UNIV) = 10"
proof (rule antisym)
  show "Sup ((\<lambda>t. \<bar>tent_activation t\<bar>) ` UNIV) \<le> 10"
    by (rule cSup_least) (use tent_activation_range in \<open>auto simp: abs_le_iff intro: order_trans\<close>)
  show "10 \<le> Sup ((\<lambda>t. \<bar>tent_activation t\<bar>) ` UNIV)"
    using cSUP_upper[OF UNIV_I, of "\<lambda>t. \<bar>tent_activation t\<bar>" 0]
      tent_activation_bounded unfolding bounded_function_bdd_above tent_activation_zero by simp
qed

(* Audit of Theorem 5.2: the printed bound fails for a continuous activation as well. *)
corollary paper_5_2_counterexample_continuous:
  "\<not> (\<forall>z :: (real,bool) vec. (\<forall>r. z$r \<in> {0..1}) \<longrightarrow>
    \<bar>multivariate_network tent_activation (\<lambda>z. 10*z$True) True (unif_part 0 1 3) 3 w z
       - 10*z$True\<bar> <
       (10 * (2::real) powr (1/2+1) + 2 powr (1/2) * 10 + 10) / 3)"
  by (rule paper_5_2_counterexample_general) (use tent_activation_range tent_activation_zero in auto)

end
