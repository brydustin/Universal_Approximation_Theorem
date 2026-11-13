section \<open>Real analyticity of the logistic function\<close>

theory Sigmoid_Analytic
  imports Sigmoid_Definition "HOL-Complex_Analysis.Complex_Analytic"
begin

text \<open>
  The logistic function is real-analytic on the whole line.  Because \<^const>\<open>sigmoid\<close> is
  defined at an arbitrary \<open>real_normed_field\<close> that is also a Banach space, the holomorphic
  extension required by \<^const>\<open>has_holo_extension_at\<close> is \<^emph>\<open>the same constant\<close> read at type
  \<^typ>\<open>complex\<close>; no separate complex version is introduced.

  The extension is holomorphic on the disc of radius \<open>\<pi>\<close> about every real centre, which is
  what the criterion needs.  The radius \<open>\<pi>\<close> is uniform in the centre, but it is the largest
  possible only for the centre \<open>0\<close>: the poles of \<open>exp z / (1 + exp z)\<close> are the points where
  \<open>exp z = -1\<close>, i.e. \<open>z = i\<pi>(2k+1)\<close>, so the poles nearest to a real centre \<open>c\<close> are \<open>i\<pi>\<close> and
  \<open>-i\<pi>\<close>, at distance \<open>sqrt (c\<^sup>2 + \<pi>\<^sup>2)\<close>.  The last subsection proves that the function is
  holomorphic on the disc of that radius and has no holomorphic extension to a larger one.

  Smoothness (\<open>smooth_sigmoid\<close> in theory \<open>Derivative_Identities_Smoothness\<close>) is obtained there
  from the derivative formula; the route below is independent and also yields it.
\<close>

(* Auxiliary: the denominator of the logistic function has no zero in the strip |Im z| < pi. *)
lemma sigmoid_denom_nonzero:
  fixes z :: complex
  assumes "\<bar>Im z\<bar> < pi"
  shows "1 + exp z \<noteq> 0"
proof
  assume "1 + exp z = 0"
  hence e: "exp z = -1" by (simp add: add.commute eq_neg_iff_add_eq_0)
  have "exp (Re z) * sin (Im z) = Im (exp z)" by (simp add: Im_exp)
  also have "\<dots> = 0" using e by simp
  finally have "sin (Im z) = 0" by simp
  hence "Im z = 0" using assms by (simp add: sin_eq_0_pi abs_less_iff)
  hence "Re (exp z) = exp (Re z)" by (simp add: Re_exp)
  with e have "exp (Re z) = -1" by simp
  thus False using exp_gt_zero [of "Re z"] by simp
qed

(* Auxiliary: every point of the pi-ball about a real centre lies in that strip. *)
lemma Im_small_in_ball:
  fixes z :: complex
  assumes "z \<in> ball (complex_of_real c) pi"
  shows "\<bar>Im z\<bar> < pi"
proof -
  have "\<bar>Im z\<bar> = \<bar>Im (z - complex_of_real c)\<bar>" by simp
  also have "\<dots> \<le> cmod (z - complex_of_real c)" by (rule abs_Im_le_cmod)
  also have "\<dots> < pi" using assms by (simp add: dist_norm norm_minus_commute)
  finally show ?thesis .
qed

(* The logistic function, read at type complex, is holomorphic on every pi-ball about a real point. *)
lemma sigmoid_holomorphic:
  "(sigmoid :: complex \<Rightarrow> complex) holomorphic_on ball (complex_of_real c) pi"
  unfolding sigmoid_def
  by (intro holomorphic_intros)
     (auto simp: sigmoid_denom_nonzero Im_small_in_ball)

(* The complex reading restricts to the real one along the embedding. *)
lemma sigmoid_of_real:
  "sigmoid (complex_of_real x) = complex_of_real (sigmoid x)"
  by (simp add: sigmoid_def exp_of_real)

(* The real logistic function extends holomorphically about every real point. *)
lemma sigmoid_has_holo_extension: "has_holo_extension_at sigmoid c"
  unfolding has_holo_extension_at_def
  using sigmoid_holomorphic sigmoid_of_real pi_gt_zero by blast

(* The logistic function is real-analytic on the whole line. *)
theorem sigmoid_real_analytic: "real_analytic_on (sigmoid::real \<Rightarrow> real) UNIV"
  by (simp add: real_analytic_on_1d_iff real_analytic_at_1d_iff_holo_extension
                sigmoid_has_holo_extension)

(* Analyticity recovers smoothness, independently of the derivative formula. *)
corollary sigmoid_Cinfinity: "Cinfinity_on (sigmoid::real \<Rightarrow> real) UNIV"
  by (rule real_analytic_imp_Cinfinity [OF sigmoid_real_analytic])

(* Analyticity also returns the C^k predicate the rest of the development is stated with. *)
corollary sigmoid_C_k_on: "C_k_on k (sigmoid::real \<Rightarrow> real) UNIV"
proof -
  have "Ck_on k (sigmoid::real \<Rightarrow> real) UNIV"
    using sigmoid_Cinfinity by (rule Cinfinity_on_imp_Ck_on)
  thus ?thesis by (simp add: Ck_on_real_iff)
qed

subsection \<open>The largest disc of holomorphy about a real centre\<close>

(* Auxiliary: the zeros of the denominator are purely imaginary, with imaginary part of modulus at least pi. *)
lemma sigmoid_denom_zero:
  fixes z :: complex
  assumes "1 + exp z = 0"
  shows "Re z = 0" and "pi \<le> \<bar>Im z\<bar>"
proof -
  have e: "exp z = -1" using assms by (simp add: add_eq_0_iff)
  have "exp (Re z) = cmod (exp z)" by simp
  also have "\<dots> = 1" using e by simp
  finally show "Re z = 0" by simp
  show "pi \<le> \<bar>Im z\<bar>"
  proof (rule ccontr)
    assume "\<not> pi \<le> \<bar>Im z\<bar>"
    then have "\<bar>Im z\<bar> < pi" by simp
    then show False using sigmoid_denom_nonzero[of z] assms by simp
  qed
qed

(* Auxiliary: the denominator has no zero in the open disc of radius sqrt (c^2 + pi^2) about c. *)
lemma sigmoid_denom_nonzero_disc:
  fixes z :: complex
  assumes z: "z \<in> ball (complex_of_real c) (sqrt (c\<^sup>2 + pi\<^sup>2))"
  shows "1 + exp z \<noteq> 0"
proof
  assume zero: "1 + exp z = 0"
  have re: "Re z = 0" and im: "pi \<le> \<bar>Im z\<bar>" using sigmoid_denom_zero[OF zero] by auto
  have "c\<^sup>2 + pi\<^sup>2 \<le> c\<^sup>2 + (Im z)\<^sup>2"
    using im pi_ge_zero by (simp add: abs_le_square_iff[symmetric] power2_abs)
  also have "\<dots> = (cmod (z - complex_of_real c))\<^sup>2"
    using re by (simp add: cmod_power2)
  finally have "sqrt (c\<^sup>2 + pi\<^sup>2) \<le> cmod (z - complex_of_real c)"
    by (simp add: real_le_lsqrt)
  then show False using z by (simp add: dist_norm norm_minus_commute)
qed

(* The logistic function, read at type complex, is holomorphic on the disc of radius sqrt (c^2 + pi^2) about c. *)
lemma sigmoid_holomorphic_disc:
  "(sigmoid :: complex \<Rightarrow> complex) holomorphic_on ball (complex_of_real c) (sqrt (c\<^sup>2 + pi\<^sup>2))"
  unfolding sigmoid_def
  by (intro holomorphic_intros) (auto simp: sigmoid_denom_nonzero_disc)

(* That disc is the largest: no holomorphic function on a larger disc about c agrees with the logistic function. *)
theorem sigmoid_no_holomorphic_extension:
  assumes r: "sqrt (c\<^sup>2 + pi\<^sup>2) < r"
  shows "\<not> (\<exists>g. g holomorphic_on ball (complex_of_real c) r \<and>
            (\<forall>z \<in> ball (complex_of_real c) (sqrt (c\<^sup>2 + pi\<^sup>2)). g z = sigmoid z))"
proof
  assume "\<exists>g. g holomorphic_on ball (complex_of_real c) r \<and>
            (\<forall>z \<in> ball (complex_of_real c) (sqrt (c\<^sup>2 + pi\<^sup>2)). g z = sigmoid z)"
  then obtain g where g: "g holomorphic_on ball (complex_of_real c) r"
    and eq: "\<And>z. z \<in> ball (complex_of_real c) (sqrt (c\<^sup>2 + pi\<^sup>2)) \<Longrightarrow> g z = sigmoid z" by blast
  define R where "R = sqrt (c\<^sup>2 + pi\<^sup>2)"
  define p :: complex where "p = \<i> * complex_of_real pi"
  have R_pos: "0 < R" unfolding R_def using pi_gt_zero by (simp add: add_nonneg_pos)
  have dist_p: "dist p (complex_of_real c) = R"
    unfolding R_def p_def dist_norm cmod_def by (simp add: power2_eq_square)
  have p_in: "p \<in> cball (complex_of_real c) R" using dist_p by (simp add: dist_commute)
  have sub: "cball (complex_of_real c) R \<subseteq> ball (complex_of_real c) r"
    using r unfolding R_def by auto
  define F where "F = (\<lambda>z. g z * (1 + exp z) - exp z)"
  have contF: "continuous_on (cball (complex_of_real c) R) F"
    unfolding F_def
    by (intro continuous_intros continuous_on_subset[OF holomorphic_on_imp_continuous_on[OF g] sub])
  have zeroF: "F z = 0" if z: "z \<in> ball (complex_of_real c) R" for z
  proof -
    have nz: "1 + exp z \<noteq> 0" using sigmoid_denom_nonzero_disc z unfolding R_def by blast
    have "g z = sigmoid z" using eq z unfolding R_def by blast
    then show ?thesis unfolding F_def sigmoid_def using nz by simp
  qed
  have "F p = 0"
  proof (rule continuous_constant_on_closure[OF _ zeroF])
    show "continuous_on (closure (ball (complex_of_real c) R)) F" using contF R_pos by simp
    show "p \<in> closure (ball (complex_of_real c) R)" using p_in R_pos by simp
  qed
  moreover have "exp p = -1" unfolding p_def by (simp add: exp_Euler)
  ultimately show False unfolding F_def by simp
qed

end
