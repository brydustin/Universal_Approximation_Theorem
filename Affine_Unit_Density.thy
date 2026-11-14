section \<open>Affine units in several variables\<close>

theory Affine_Unit_Density
  imports Sigmoidal_Span_Density
begin

text \<open>
  The networks with one hidden layer of affine units on a real inner product space are the
  finite sums of terms \<open>c \<sigma>(\<langle>v, x\<rangle> + \<theta>)\<close>.  For a bounded sigmoidal \<open>\<sigma>\<close> they approximate
  every continuous function uniformly on every compact set.  This is Cybenko's theorem
  without the hypothesis that \<open>\<sigma>\<close> is continuous.  The proof applies Theorem 2.1 to the
  exponential function and uses the Stone--Weierstrass theorem.  It is not a result of the
  source.
\<close>

(* Networks with one hidden layer of affine units; supplementary. *)
definition affine_unit_span :: "(real \<Rightarrow> real) \<Rightarrow> ('a::real_inner \<Rightarrow> real) set" where
  "affine_unit_span \<sigma> =
     {g. \<exists>(n::nat) c v \<theta>. \<forall>x. g x = (\<Sum>k<n. c k * \<sigma> (inner (v k) x + \<theta> k))}"

(* Auxiliary: two sums over initial segments as one sum. *)
lemma sum_lessThan_append:
  fixes F G :: "nat \<Rightarrow> real"
  shows "(\<Sum>k<n. F k) + (\<Sum>k<m. G k) = (\<Sum>k<n+m. if k < n then F k else G (k - n))"
proof (induction m)
  case 0
  show ?case by (auto intro: sum.cong)
next
  case (Suc m)
  have "(\<Sum>k<n + Suc m. if k < n then F k else G (k - n))
      = (\<Sum>k<n + m. if k < n then F k else G (k - n)) + G m"
    by simp
  then show ?case using Suc.IH by simp
qed

(* Auxiliary: the zero function is a network. *)
lemma affine_unit_span_zero: "(\<lambda>x. 0) \<in> affine_unit_span \<sigma>"
  unfolding affine_unit_span_def mem_Collect_eq
  by (intro exI[where x="0::nat"]) simp

(* Auxiliary: the sum of two networks is a network. *)
lemma affine_unit_span_add:
  assumes "g1 \<in> affine_unit_span \<sigma>" and "g2 \<in> affine_unit_span \<sigma>"
  shows "(\<lambda>x. g1 x + g2 x) \<in> affine_unit_span \<sigma>"
proof -
  have "\<exists>(n::nat) c v \<theta>. \<forall>x. g1 x = (\<Sum>k<n. c k * \<sigma> (inner (v k) x + \<theta> k))"
    using assms(1) unfolding affine_unit_span_def by simp
  then obtain n :: nat and c v \<theta> where g1: "\<And>x. g1 x = (\<Sum>k<n. c k * \<sigma> (inner (v k) x + \<theta> k))"
    by blast
  have "\<exists>(m::nat) d u \<eta>. \<forall>x. g2 x = (\<Sum>k<m. d k * \<sigma> (inner (u k) x + \<eta> k))"
    using assms(2) unfolding affine_unit_span_def by simp
  then obtain m :: nat and d u \<eta> where g2: "\<And>x. g2 x = (\<Sum>k<m. d k * \<sigma> (inner (u k) x + \<eta> k))"
    by blast
  define c' where "c' k = (if k < n then c k else d (k - n))" for k
  define v' where "v' k = (if k < n then v k else u (k - n))" for k
  define \<theta>' where "\<theta>' k = (if k < n then \<theta> k else \<eta> (k - n))" for k
  have "g1 x + g2 x = (\<Sum>k<n+m. c' k * \<sigma> (inner (v' k) x + \<theta>' k))" for x
  proof -
    have "g1 x + g2 x = (\<Sum>k<n+m. if k < n then c k * \<sigma> (inner (v k) x + \<theta> k)
                                   else d (k - n) * \<sigma> (inner (u (k - n)) x + \<eta> (k - n)))"
      unfolding g1 g2 by (rule sum_lessThan_append)
    also have "\<dots> = (\<Sum>k<n+m. c' k * \<sigma> (inner (v' k) x + \<theta>' k))"
      by (rule sum.cong) (auto simp: c'_def v'_def \<theta>'_def)
    finally show ?thesis .
  qed
  then show ?thesis
    unfolding affine_unit_span_def mem_Collect_eq
    by (intro exI[where x="n+m"] exI[where x=c'] exI[where x=v'] exI[where x=\<theta>']) simp
qed

(* Auxiliary: a univariate network applied to a linear functional is a network. *)
lemma sigmoidal_span_inner:
  fixes v :: "'a::real_inner"
  assumes "g \<in> sigmoidal_span \<sigma>"
  shows "(\<lambda>x. g (inner v x)) \<in> affine_unit_span \<sigma>"
proof -
  have "\<exists>(n::nat) c w \<theta>. \<forall>t. g t = (\<Sum>k<n. c k * \<sigma> (w k * t + \<theta> k))"
    using assms unfolding sigmoidal_span_def by simp
  then obtain n :: nat and c w \<theta> where g: "\<And>t. g t = (\<Sum>k<n. c k * \<sigma> (w k * t + \<theta> k))"
    by blast
  show ?thesis
    unfolding affine_unit_span_def mem_Collect_eq
    by (intro exI[where x=n] exI[where x=c] exI[where x="\<lambda>k. w k *\<^sub>R v"] exI[where x=\<theta>])
       (simp add: g)
qed

subsection \<open>Sums of exponentials\<close>

text \<open>
  The finite sums of the functions \<open>x \<mapsto> c exp \<langle>v, x\<rangle>\<close> contain the constants, are closed under
  addition and multiplication, and separate points.
\<close>

(* Auxiliary: finite sums of exponentials of linear functionals. *)
definition exponential_sums :: "('a::real_inner \<Rightarrow> real) set" where
  "exponential_sums = {g. \<exists>(n::nat) c v. \<forall>x. g x = (\<Sum>k<n. c k * exp (inner (v k) x))}"

(* Auxiliary: introduction rule for sums of exponentials. *)
lemma exponential_sumsI:
  fixes g :: "'a::real_inner \<Rightarrow> real" and n :: nat
  assumes "\<And>x. g x = (\<Sum>k<n. c k * exp (inner (v k) x))"
  shows "g \<in> exponential_sums"
  unfolding exponential_sums_def mem_Collect_eq
  by (intro exI[where x=n] exI[where x=c] exI[where x=v]) (simp add: assms)

(* Auxiliary: elimination rule for sums of exponentials. *)
lemma exponential_sumsE:
  fixes g :: "'a::real_inner \<Rightarrow> real"
  assumes "g \<in> exponential_sums"
  obtains n :: nat and c v where "\<And>x. g x = (\<Sum>k<n. c k * exp (inner (v k) x))"
proof -
  have "\<exists>(n::nat) c v. \<forall>x. g x = (\<Sum>k<n. c k * exp (inner (v k) x))"
    using assms unfolding exponential_sums_def by simp
  then show ?thesis using that by blast
qed

(* Auxiliary: constants are sums of exponentials. *)
lemma exponential_sums_const: "(\<lambda>x::'a::real_inner. c) \<in> exponential_sums"
  by (rule exponential_sumsI[where n = 1 and c = "\<lambda>_. c" and v = "\<lambda>_. 0"]) simp

(* Auxiliary: sums of exponentials are continuous. *)
lemma exponential_sums_continuous:
  assumes "f \<in> exponential_sums"
  shows "continuous_on S f"
proof -
  obtain n :: nat and c v where f: "\<And>x. f x = (\<Sum>k<n. c k * exp (inner (v k) x))"
    using assms by (rule exponential_sumsE) (rule that)
  have "f = (\<lambda>x. \<Sum>k<n. c k * exp (inner (v k) x))" by (rule ext) (rule f)
  then show ?thesis by (simp add: continuous_intros)
qed

(* Auxiliary: sums of exponentials are closed under addition. *)
lemma exponential_sums_add:
  assumes "f \<in> exponential_sums" and "g \<in> exponential_sums"
  shows "(\<lambda>x. f x + g x) \<in> exponential_sums"
proof -
  obtain n :: nat and c v where f: "\<And>x. f x = (\<Sum>k<n. c k * exp (inner (v k) x))"
    using assms(1) by (rule exponential_sumsE) (rule that)
  obtain m :: nat and d u where g: "\<And>x. g x = (\<Sum>k<m. d k * exp (inner (u k) x))"
    using assms(2) by (rule exponential_sumsE) (rule that)
  define c' where "c' k = (if k < n then c k else d (k - n))" for k
  define v' where "v' k = (if k < n then v k else u (k - n))" for k
  show ?thesis
  proof (rule exponential_sumsI[where n = "n + m" and c = c' and v = v'])
    fix x
    have "f x + g x = (\<Sum>k<n+m. if k < n then c k * exp (inner (v k) x)
                                 else d (k - n) * exp (inner (u (k - n)) x))"
      unfolding f g by (rule sum_lessThan_append)
    also have "\<dots> = (\<Sum>k<n+m. c' k * exp (inner (v' k) x))"
      by (rule sum.cong) (auto simp: c'_def v'_def)
    finally show "f x + g x = (\<Sum>k<n+m. c' k * exp (inner (v' k) x))" .
  qed
qed

(* Auxiliary: the product of one exponential and a sum of exponentials. *)
lemma exponential_sums_scale:
  assumes "g \<in> exponential_sums"
  shows "(\<lambda>x. a * exp (inner u x) * g x) \<in> exponential_sums"
proof -
  obtain n :: nat and c v where g: "\<And>x. g x = (\<Sum>k<n. c k * exp (inner (v k) x))"
    using assms by (rule exponential_sumsE) (rule that)
  show ?thesis
  proof (rule exponential_sumsI[where n = n and c = "\<lambda>k. a * c k" and v = "\<lambda>k. u + v k"])
    fix x
    have "a * exp (inner u x) * g x = (\<Sum>k<n. a * exp (inner u x) * (c k * exp (inner (v k) x)))"
      unfolding g by (rule sum_distrib_left)
    also have "\<dots> = (\<Sum>k<n. (a * c k) * exp (inner (u + v k) x))"
      by (rule sum.cong) (auto simp: inner_add_left exp_add)
    finally show "a * exp (inner u x) * g x = (\<Sum>k<n. (a * c k) * exp (inner (u + v k) x))" .
  qed
qed

(* Auxiliary: sums of exponentials are closed under multiplication. *)
lemma exponential_sums_mult:
  assumes "f \<in> exponential_sums" and "g \<in> exponential_sums"
  shows "(\<lambda>x. f x * g x) \<in> exponential_sums"
proof -
  obtain n :: nat and c v where f: "\<And>x. f x = (\<Sum>k<n. c k * exp (inner (v k) x))"
    using assms(1) by (rule exponential_sumsE) (rule that)
  have step: "(\<lambda>x. (\<Sum>k<m. c k * exp (inner (v k) x)) * g x) \<in> exponential_sums" for m
  proof (induction m)
    case 0
    show ?case using exponential_sums_const[of 0] by simp
  next
    case (Suc m)
    have eq: "(\<lambda>x. (\<Sum>k<Suc m. c k * exp (inner (v k) x)) * g x)
        = (\<lambda>x. (\<Sum>k<m. c k * exp (inner (v k) x)) * g x + c m * exp (inner (v m) x) * g x)"
      by (rule ext) (simp add: algebra_simps)
    show ?case
      unfolding eq by (rule exponential_sums_add[OF Suc.IH exponential_sums_scale[OF assms(2)]])
  qed
  have "(\<lambda>x. f x * g x) = (\<lambda>x. (\<Sum>k<n. c k * exp (inner (v k) x)) * g x)"
    by (rule ext) (simp add: f)
  then show ?thesis using step[of n] by simp
qed

(* Auxiliary: sums of exponentials separate points. *)
lemma exponential_sums_separates:
  fixes x y :: "'a::real_inner"
  assumes "x \<noteq> y"
  shows "\<exists>f. f \<in> exponential_sums \<and> f x \<noteq> f y"
proof -
  have "inner (x - y) x - inner (x - y) y = inner (x - y) (x - y)"
    by (simp add: inner_diff_right)
  moreover have "inner (x - y) (x - y) > 0" using assms by simp
  ultimately have ne: "inner (x - y) x \<noteq> inner (x - y) y" by linarith
  define f where "f z = exp (inner (x - y) z)" for z
  have "f \<in> exponential_sums"
    by (rule exponential_sumsI[where n = 1 and c = "\<lambda>_. 1" and v = "\<lambda>_. x - y"])
       (simp add: f_def)
  moreover have "f x \<noteq> f y" unfolding f_def using ne by simp
  ultimately show ?thesis by blast
qed

subsection \<open>Approximation of sums of exponentials by networks\<close>

(* Auxiliary: on a compact set, a network approximates one exponential. *)
lemma exponential_unit_approximation:
  fixes K :: "'a::real_inner set"
  assumes sig: "sigmoidal \<sigma>" and bnd: "bounded_function \<sigma>" and K: "compact K"
    and e: "0 < e"
  shows "\<exists>s \<in> affine_unit_span \<sigma>. \<forall>x\<in>K. \<bar>c * exp (inner v x) - s x\<bar> < e"
proof -
  have "bounded ((\<lambda>x. inner v x) ` K)"
    using K by (intro compact_imp_bounded compact_continuous_image continuous_intros)
  then obtain B where B: "\<And>x. x \<in> K \<Longrightarrow> \<bar>inner v x\<bar> \<le> B"
    unfolding bounded_iff by auto
  define a where "a = - \<bar>B\<bar> - 1"
  define b where "b = \<bar>B\<bar> + 1"
  have ab: "a < b" unfolding a_def b_def by simp
  have mem: "inner v x \<in> {a..b}" if "x \<in> K" for x
    using B[OF that] unfolding a_def b_def by (auto simp: abs_le_iff)
  have cont: "continuous_on {a..b} (\<lambda>t. c * exp t)" by (intro continuous_intros)
  obtain N w where bd: "\<forall>t\<in>{a..b}. \<bar>G_network \<sigma> (\<lambda>t. c * exp t) a b N w t - c * exp t\<bar> < e"
    using sigmoidal_approximation_theorem[OF sig bnd ab cont e]
    unfolding G_network_def by blast
  define s where "s x = G_network \<sigma> (\<lambda>t. c * exp t) a b N w (inner v x)" for x :: 'a
  have "s \<in> affine_unit_span \<sigma>"
    unfolding s_def by (rule sigmoidal_span_inner[OF G_network_in_span])
  moreover have "\<forall>x\<in>K. \<bar>c * exp (inner v x) - s x\<bar> < e"
    using bd mem unfolding s_def by (simp add: abs_minus_commute)
  ultimately show ?thesis by blast
qed

(* Auxiliary: on a compact set, networks approximate every sum of exponentials. *)
lemma exponential_sums_approximation:
  fixes K :: "'a::real_inner set"
  assumes sig: "sigmoidal \<sigma>" and bnd: "bounded_function \<sigma>" and K: "compact K"
    and g: "g \<in> exponential_sums" and e: "0 < e"
  shows "\<exists>s \<in> affine_unit_span \<sigma>. \<forall>x\<in>K. \<bar>g x - s x\<bar> < e"
proof -
  obtain n :: nat and c v where gx: "\<And>x. g x = (\<Sum>k<n. c k * exp (inner (v k) x))"
    using g by (rule exponential_sumsE) (rule that)
  have step: "\<exists>s \<in> affine_unit_span \<sigma>.
      \<forall>x\<in>K. \<bar>(\<Sum>k<m. c k * exp (inner (v k) x)) - s x\<bar> < d" if "0 < d" for m and d :: real
    using that
  proof (induction m arbitrary: d)
    case 0
    show ?case by (rule bexI[OF _ affine_unit_span_zero]) (use 0 in simp)
  next
    case (Suc m)
    have d2: "0 < d/2" using Suc.prems by simp
    obtain s1 where s1: "s1 \<in> affine_unit_span \<sigma>"
      and b1: "\<forall>x\<in>K. \<bar>(\<Sum>k<m. c k * exp (inner (v k) x)) - s1 x\<bar> < d/2"
      using Suc.IH[OF d2] by blast
    obtain s2 where s2: "s2 \<in> affine_unit_span \<sigma>"
      and b2: "\<forall>x\<in>K. \<bar>c m * exp (inner (v m) x) - s2 x\<bar> < d/2"
      using exponential_unit_approximation[OF sig bnd K d2, of "c m" "v m"] by blast
    have mem: "(\<lambda>x. s1 x + s2 x) \<in> affine_unit_span \<sigma>"
      by (rule affine_unit_span_add[OF s1 s2])
    have bd: "\<forall>x\<in>K. \<bar>(\<Sum>k<Suc m. c k * exp (inner (v k) x)) - (s1 x + s2 x)\<bar> < d"
    proof
      fix x assume x: "x \<in> K"
      have "\<bar>(\<Sum>k<Suc m. c k * exp (inner (v k) x)) - (s1 x + s2 x)\<bar>
          \<le> \<bar>(\<Sum>k<m. c k * exp (inner (v k) x)) - s1 x\<bar> + \<bar>c m * exp (inner (v m) x) - s2 x\<bar>"
        by simp
      also have "\<dots> < d" using b1 b2 x by fastforce
      finally show "\<bar>(\<Sum>k<Suc m. c k * exp (inner (v k) x)) - (s1 x + s2 x)\<bar> < d" .
    qed
    show ?case by (rule bexI[OF _ mem]) (use bd in simp)
  qed
  show ?thesis using step[OF e, of n] unfolding gx[symmetric] .
qed

subsection \<open>The theorem\<close>

text \<open>
  The set \<open>K\<close> is any compact subset of a real inner product space, and \<open>\<sigma>\<close> need not be
  continuous or measurable.
\<close>
(* Cybenko's theorem for a bounded sigmoidal activation; supplementary, not in the source. *)
theorem affine_unit_span_dense:
  fixes K :: "'a::real_inner set" and f :: "'a \<Rightarrow> real"
  assumes sig: "sigmoidal \<sigma>" and bnd: "bounded_function \<sigma>"
    and K: "compact K" and fc: "continuous_on K f" and e: "0 < e"
  shows "\<exists>g \<in> affine_unit_span \<sigma>. \<forall>x\<in>K. \<bar>g x - f x\<bar> < e"
proof -
  have e2: "0 < e/2" using e by simp
  have "\<exists>p. p \<in> exponential_sums \<and> (\<forall>x\<in>K. \<bar>f x - p x\<bar> < e/2)"
  proof (rule Stone_Weierstrass_HOL[where P = "\<lambda>g. g \<in> exponential_sums", OF K _ _ _ _ _ fc e2])
    show "(\<lambda>x::'a. c) \<in> exponential_sums" for c :: real by (rule exponential_sums_const)
    show "continuous_on K g" if "g \<in> exponential_sums" for g :: "'a \<Rightarrow> real"
      by (rule exponential_sums_continuous[OF that])
    show "(\<lambda>x. g x + h x) \<in> exponential_sums"
      if "g \<in> exponential_sums \<and> h \<in> exponential_sums" for g h :: "'a \<Rightarrow> real"
      using that exponential_sums_add by blast
    show "(\<lambda>x. g x * h x) \<in> exponential_sums"
      if "g \<in> exponential_sums \<and> h \<in> exponential_sums" for g h :: "'a \<Rightarrow> real"
      using that exponential_sums_mult by blast
    show "\<exists>g. g \<in> exponential_sums \<and> g x \<noteq> g y" if "x \<in> K \<and> y \<in> K \<and> x \<noteq> y" for x y :: 'a
      using that exponential_sums_separates by blast
  qed
  then obtain p where p: "p \<in> exponential_sums" and fp: "\<forall>x\<in>K. \<bar>f x - p x\<bar> < e/2" by blast
  obtain s where s: "s \<in> affine_unit_span \<sigma>" and ps: "\<forall>x\<in>K. \<bar>p x - s x\<bar> < e/2"
    using exponential_sums_approximation[OF sig bnd K p e2] by blast
  have "\<forall>x\<in>K. \<bar>s x - f x\<bar> < e"
  proof
    fix x assume x: "x \<in> K"
    have "\<bar>s x - f x\<bar> \<le> \<bar>f x - p x\<bar> + \<bar>p x - s x\<bar>" by linarith
    also have "\<dots> < e" using fp ps x by fastforce
    finally show "\<bar>s x - f x\<bar> < e" .
  qed
  then show ?thesis using s by blast
qed

end
