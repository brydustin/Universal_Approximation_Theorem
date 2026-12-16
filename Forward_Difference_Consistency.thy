section \<open>Consistency of the forward difference operator: equation (4.4) for general \<open>j\<close>\<close>

theory Forward_Difference_Consistency
  imports Derivative_Approximation
begin

text \<open>
  Estimate (4.4) of the source, which the source cites without proof:
  \<open>\<bar>\<Delta>\<^sup>j\<^sub>k f - f\<^sup>(\<^sup>j\<^sup>)(x\<^sub>k)\<bar> \<le> j M h\<close>, where \<open>M\<close> bounds \<open>\<bar>f\<^sup>(\<^sup>j\<^sup>+\<^sup>1\<^sup>)\<bar>\<close>. The forward difference is the
  \<open>j\<close>-th iterate of \<open>D\<^sub>h g x = (g(x+h) - g(x))/h\<close>, \<open>D\<^sub>h\<close> commutes with \<^const>\<open>deriv\<close>, and the
  induction on \<open>j\<close> is applied to \<open>D\<^sub>h f\<close>.
\<close>

subsection \<open>The one-step difference quotient\<close>

definition Dh :: "real \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real" where
  "Dh h g x = (g (x + h) - g x) / h"

subsection \<open>The Pascal step\<close>

text \<open>The binomial identity behind the recurrence of (4.2).\<close>
(* Auxiliary for estimate (4.4) in the proof of Theorem 4.1; not separately numbered. *)
lemma binom_pascal_sum:
  fixes P :: "nat \<Rightarrow> real" and j :: nat
  shows "(\<Sum>v\<in>{0..j}. real (j choose v) * P v) + (\<Sum>v\<in>{0..j}. real (j choose v) * P (Suc v))
           = (\<Sum>v\<in>{0..Suc j}. real (Suc j choose v) * P v)"
proof -
  have key: "(\<Sum>u\<in>{0..j}. real (j choose Suc u) * P (Suc u))
               = (\<Sum>v\<in>{0..j}. real (j choose v) * P v) - P 0"
  proof -
    have top_zero: "real (j choose Suc j) * P (Suc j) = 0"
      by simp
    have split_bot: "(\<Sum>v\<in>{0..Suc j}. real (j choose v) * P v)
                       = real (j choose 0) * P 0
                         + (\<Sum>u\<in>{0..j}. real (j choose Suc u) * P (Suc u))"
      by (subst sum.atLeast0_atMost_Suc_shift) (simp add: o_def)
    have split_top: "(\<Sum>v\<in>{0..Suc j}. real (j choose v) * P v)
                       = (\<Sum>v\<in>{0..j}. real (j choose v) * P v)"
      by (subst sum.atLeast0_atMost_Suc) (simp add: top_zero)
    from split_bot split_top show ?thesis by simp
  qed
  have "(\<Sum>v\<in>{0..Suc j}. real (Suc j choose v) * P v)
          = real (Suc j choose 0) * P 0
            + (\<Sum>u\<in>{0..j}. real (Suc j choose Suc u) * P (Suc u))"
    by (subst sum.atLeast0_atMost_Suc_shift) (simp add: o_def)
  also have "\<dots> = P 0
                  + (\<Sum>u\<in>{0..j}. (real (j choose u) + real (j choose Suc u)) * P (Suc u))"
    by simp
  also have "\<dots> = P 0 + ((\<Sum>u\<in>{0..j}. real (j choose u) * P (Suc u))
                          + (\<Sum>u\<in>{0..j}. real (j choose Suc u) * P (Suc u)))"
    by (simp add: distrib_right sum.distrib)
  also have "\<dots> = P 0 + ((\<Sum>u\<in>{0..j}. real (j choose u) * P (Suc u))
                          + ((\<Sum>v\<in>{0..j}. real (j choose v) * P v) - P 0))"
    using key by simp
  also have "\<dots> = (\<Sum>v\<in>{0..j}. real (j choose v) * P v)
                    + (\<Sum>v\<in>{0..j}. real (j choose v) * P (Suc v))"
    by simp
  finally show ?thesis by (rule sym)
qed

subsection \<open>The forward difference is an iterated difference quotient\<close>

text \<open>The forward difference of (4.2) as an iterate of \<^const>\<open>Dh\<close>.\<close>
(* Auxiliary for estimate (4.4) in the proof of Theorem 4.1; not separately numbered. *)
lemma Dh_iterate_sum:
  fixes h :: real and g :: "real \<Rightarrow> real" and j :: nat
  assumes h_pos: "0 < h"
  shows "\<forall>x. (Dh h ^^ j) g x
               = (1 / h ^ j)
                 * (\<Sum>v\<in>{0..j}. real (j choose v) * (- 1) ^ v * g (x + (real j - real v) * h))"
proof (induction j)
  case 0
  show ?case by simp
next
  case (Suc j)
  show ?case
  proof (rule allI)
    fix x :: real
    define P where "P = (\<lambda>v::nat. (- 1) ^ v * g (x + (real (Suc j) - real v) * h))"
    have h_nz: "h \<noteq> 0" using h_pos by simp

    have decomp: "(Dh h ^^ Suc j) g x = ((Dh h ^^ j) g (x + h) - (Dh h ^^ j) g x) / h"
      by (simp add: Dh_def)

    have upper: "(Dh h ^^ j) g (x + h)
                   = (1 / h ^ j) * (\<Sum>v\<in>{0..j}. real (j choose v) * P v)"
    proof -
      have ih: "(Dh h ^^ j) g (x + h)
                  = (1 / h ^ j)
                    * (\<Sum>v\<in>{0..j}. real (j choose v) * (- 1) ^ v
                                     * g (x + h + (real j - real v) * h))"
        using Suc.IH by blast
      have "(\<Sum>v\<in>{0..j}. real (j choose v) * (- 1) ^ v * g (x + h + (real j - real v) * h))
              = (\<Sum>v\<in>{0..j}. real (j choose v) * P v)"
        by (rule sum.cong[OF refl]) (simp add: P_def algebra_simps)
      with ih show ?thesis by simp
    qed

    have lower: "(Dh h ^^ j) g x
                   = - ((1 / h ^ j) * (\<Sum>v\<in>{0..j}. real (j choose v) * P (Suc v)))"
    proof -
      have ih: "(Dh h ^^ j) g x
                  = (1 / h ^ j)
                    * (\<Sum>v\<in>{0..j}. real (j choose v) * (- 1) ^ v
                                     * g (x + (real j - real v) * h))"
        using Suc.IH by blast
      have "(\<Sum>v\<in>{0..j}. real (j choose v) * (- 1) ^ v * g (x + (real j - real v) * h))
              = (\<Sum>v\<in>{0..j}. - (real (j choose v) * P (Suc v)))"
        by (rule sum.cong[OF refl]) (simp add: P_def algebra_simps)
      also have "\<dots> = - (\<Sum>v\<in>{0..j}. real (j choose v) * P (Suc v))"
        by (simp add: sum_negf)
      finally show ?thesis using ih by simp
    qed

    have "(Dh h ^^ Suc j) g x
            = ((1 / h ^ j) * ((\<Sum>v\<in>{0..j}. real (j choose v) * P v)
                              + (\<Sum>v\<in>{0..j}. real (j choose v) * P (Suc v)))) / h"
      unfolding decomp upper lower by (simp add: algebra_simps)
    also have "\<dots> = (1 / h ^ Suc j) * (\<Sum>v\<in>{0..Suc j}. real (Suc j choose v) * P v)"
      using binom_pascal_sum[of j P] h_nz by (simp add: field_simps)
    finally show "(Dh h ^^ Suc j) g x
                    = (1 / h ^ Suc j)
                      * (\<Sum>v\<in>{0..Suc j}. real (Suc j choose v) * (- 1) ^ v
                                           * g (x + (real (Suc j) - real v) * h))"
      by (simp add: P_def mult.assoc)
  qed
qed

subsection \<open>\<open>D\<^sub>h\<close> commutes with differentiation\<close>

text \<open>
  \<open>D\<^sub>h g\<close> is differentiable where \<open>g\<close> is differentiable at \<open>t\<close> and \<open>t + h\<close>, so its domain
  is \<open>U \<inter> (U - h)\<close>, which is open.
\<close>
definition Ush :: "real \<Rightarrow> real set \<Rightarrow> real set" where
  "Ush h U = U \<inter> {t. t + h \<in> U}"

(* Auxiliary for estimate (4.4) in the proof of Theorem 4.1; not separately numbered. *)
lemma Ush_mem: "t \<in> Ush h U \<Longrightarrow> t \<in> U"
  unfolding Ush_def by blast

(* Auxiliary for estimate (4.4) in the proof of Theorem 4.1; not separately numbered. *)
lemma Ush_shift: "t \<in> Ush h U \<Longrightarrow> t + h \<in> U"
  unfolding Ush_def by blast

(* Auxiliary for estimate (4.4) in the proof of Theorem 4.1; not separately numbered. *)
lemma Ush_open:
  assumes U_open: "open U"
  shows "open (Ush h U)"
proof -
  have "{t. t + h \<in> U} = (\<lambda>x. x - h) ` U"
    by force
  then have "open {t. t + h \<in> U}"
    using U_open open_translation_subtract by metis
  then show ?thesis
    unfolding Ush_def using U_open by blast
qed

text \<open>\<open>(D\<^sub>h g)' = D\<^sub>h (g')\<close>.\<close>
(* Auxiliary for estimate (4.4) in the proof of Theorem 4.1; not separately numbered. *)
lemma Dh_has_derivative:
  fixes g g' :: "real \<Rightarrow> real" and h t :: real
  assumes h_nz: "h \<noteq> 0"
  assumes dt:  "(g has_real_derivative g' t) (at t)"
  assumes dth: "(g has_real_derivative g' (t + h)) (at (t + h))"
  shows "(Dh h g has_real_derivative Dh h g' t) (at t)"
proof -
  have shift: "((\<lambda>s. g (s + h)) has_real_derivative g' (t + h)) (at t)"
    using dth by (simp add: DERIV_shift)
  have diff: "((\<lambda>s. g (s + h) - g s) has_real_derivative (g' (t + h) - g' t)) (at t)"
    using shift dt by (rule DERIV_diff)
  have quot: "((\<lambda>s. (g (s + h) - g s) / h) has_real_derivative ((g' (t + h) - g' t) / h)) (at t)"
    using diff by (rule DERIV_cdivide)
  have fun_eq: "Dh h g = (\<lambda>s. (g (s + h) - g s) / h)"
    by (rule ext) (simp add: Dh_def)
  from quot show ?thesis
    unfolding fun_eq Dh_def by simp
qed

(* Auxiliary for estimate (4.4) in the proof of Theorem 4.1; not separately numbered. *)
lemma deriv_Dh:
  fixes g :: "real \<Rightarrow> real" and h t :: real
  assumes h_nz: "h \<noteq> 0"
  assumes dt:  "(g has_real_derivative deriv g t) (at t)"
  assumes dth: "(g has_real_derivative deriv g (t + h)) (at (t + h))"
  shows "deriv (Dh h g) t = Dh h (deriv g) t"
  by (rule DERIV_imp_deriv[OF Dh_has_derivative[OF h_nz dt dth]])

text \<open>
  The iterated form. The hypothesis is the chain of derivatives rather than
  \<^const>\<open>C_k_on\<close>, because the chain for \<open>D\<^sub>h f\<close> follows from the chain for \<open>f\<close>.
\<close>
(* Auxiliary for estimate (4.4) in the proof of Theorem 4.1; not separately numbered. *)
lemma higher_deriv_Dh:
  fixes g :: "real \<Rightarrow> real" and h :: real and k m :: nat
  assumes h_nz: "h \<noteq> 0"
  assumes U_open: "open U"
  assumes chain: "\<And>i t. i < k \<Longrightarrow> t \<in> U
                    \<Longrightarrow> ((deriv ^^ i) g has_real_derivative (deriv ^^ Suc i) g t) (at t)"
  assumes mk: "m \<le> k"
  shows "\<forall>t \<in> Ush h U. (deriv ^^ m) (Dh h g) t = Dh h ((deriv ^^ m) g) t"
  using mk
proof (induction m)
  case 0
  show ?case by simp
next
  case (Suc m)
  have m_lt: "m < k" using Suc.prems by simp
  have IH: "\<forall>t \<in> Ush h U. (deriv ^^ m) (Dh h g) t = Dh h ((deriv ^^ m) g) t"
    using Suc.IH m_lt by simp
  show ?case
  proof
    fix t assume t_in: "t \<in> Ush h U"
    have ev: "eventually (\<lambda>s. (deriv ^^ m) (Dh h g) s = Dh h ((deriv ^^ m) g) s) (nhds t)"
      using eventually_nhds_in_open[OF Ush_open[OF U_open] t_in] IH
      by (elim eventually_mono) blast
    have dt: "((deriv ^^ m) g has_real_derivative deriv ((deriv ^^ m) g) t) (at t)"
      using chain[OF m_lt Ush_mem[OF t_in]] by simp
    have dth: "((deriv ^^ m) g has_real_derivative deriv ((deriv ^^ m) g) (t + h)) (at (t + h))"
      using chain[OF m_lt Ush_shift[OF t_in]] by simp
    have "(deriv ^^ Suc m) (Dh h g) t = deriv ((deriv ^^ m) (Dh h g)) t"
      by simp
    also have "\<dots> = deriv (Dh h ((deriv ^^ m) g)) t"
      by (rule deriv_cong_ev[OF ev refl])
    also have "\<dots> = Dh h (deriv ((deriv ^^ m) g)) t"
      by (rule deriv_Dh[OF h_nz dt dth])
    finally show "(deriv ^^ Suc m) (Dh h g) t = Dh h ((deriv ^^ Suc m) g) t"
      by simp
  qed
qed

subsection \<open>The mean value theorem for the one-step quotient\<close>

(* Auxiliary for estimate (4.4) in the proof of Theorem 4.1; not separately numbered. *)
lemma Dh_mvt:
  fixes g g' :: "real \<Rightarrow> real" and h x :: real
  assumes h_pos: "0 < h"
  assumes der: "\<And>s. \<lbrakk>x \<le> s; s \<le> x + h\<rbrakk> \<Longrightarrow> (g has_real_derivative g' s) (at s)"
  shows "\<exists>\<eta>. x < \<eta> \<and> \<eta> < x + h \<and> Dh h g x = g' \<eta>"
proof -
  have x_lt: "x < x + h" using h_pos by simp
  obtain z where z_lo: "x < z" and z_hi: "z < x + h"
    and eq: "g (x + h) - g x = (x + h - x) * g' z"
    using MVT2[OF x_lt der] by blast
  have "Dh h g x = (g (x + h) - g x) / h"
    by (simp add: Dh_def)
  also have "\<dots> = ((x + h - x) * g' z) / h"
    using eq by simp
  also have "\<dots> = g' z"
    using h_pos by simp
  finally show ?thesis using z_lo z_hi by blast
qed

(* Auxiliary for estimate (4.4) in the proof of Theorem 4.1; not separately numbered. *)
lemma Dh_abs_bound:
  fixes g g' :: "real \<Rightarrow> real" and h x M :: real
  assumes h_pos: "0 < h"
  assumes der: "\<And>s. \<lbrakk>x \<le> s; s \<le> x + h\<rbrakk> \<Longrightarrow> (g has_real_derivative g' s) (at s)"
  assumes bnd: "\<And>s. \<lbrakk>x \<le> s; s \<le> x + h\<rbrakk> \<Longrightarrow> \<bar>g' s\<bar> \<le> M"
  shows "\<bar>Dh h g x\<bar> \<le> M"
proof -
  obtain \<eta> where \<eta>_lo: "x < \<eta>" and \<eta>_hi: "\<eta> < x + h" and \<eta>_eq: "Dh h g x = g' \<eta>"
    using Dh_mvt[OF h_pos der] by blast
  show ?thesis
    using \<eta>_eq bnd[of \<eta>] \<eta>_lo \<eta>_hi by simp
qed

subsection \<open>Equation (4.4) for general \<open>j\<close>\<close>

text \<open>
  The induction on \<open>j\<close>, applied to \<open>D\<^sub>h f\<close> on the domain \<^const>\<open>Ush\<close>.
\<close>
(* Auxiliary for estimate (4.4) in the proof of Theorem 4.1; not separately numbered. *)
lemma Dh_iterate_error_all:
  fixes h :: real and j :: nat
  assumes h_pos: "0 < h"
  shows "\<forall>(f :: real \<Rightarrow> real) U x M.
           open U
           \<and> (\<forall>i t. i \<le> j \<longrightarrow> t \<in> U
                \<longrightarrow> ((deriv ^^ i) f has_real_derivative (deriv ^^ Suc i) f t) (at t))
           \<and> {x..x + real j * h} \<subseteq> U
           \<and> (\<forall>t. x \<le> t \<and> t \<le> x + real j * h \<longrightarrow> \<bar>(deriv ^^ Suc j) f t\<bar> \<le> M)
           \<longrightarrow> \<bar>(Dh h ^^ j) f x - (deriv ^^ j) f x\<bar> \<le> real j * M * h"
proof (induction j)
  case 0
  show ?case by simp
next
  case (Suc j)
  show ?case
  proof (intro allI impI)
    fix f :: "real \<Rightarrow> real" and U :: "real set" and x M :: real
    assume H: "open U
               \<and> (\<forall>i t. i \<le> Suc j \<longrightarrow> t \<in> U
                    \<longrightarrow> ((deriv ^^ i) f has_real_derivative (deriv ^^ Suc i) f t) (at t))
               \<and> {x..x + real (Suc j) * h} \<subseteq> U
               \<and> (\<forall>t. x \<le> t \<and> t \<le> x + real (Suc j) * h
                     \<longrightarrow> \<bar>(deriv ^^ Suc (Suc j)) f t\<bar> \<le> M)"
    have U_open: "open U" using H by blast
    have chain: "\<And>i t. i \<le> Suc j \<Longrightarrow> t \<in> U
                   \<Longrightarrow> ((deriv ^^ i) f has_real_derivative (deriv ^^ Suc i) f t) (at t)"
      using H by blast
    have seg: "{x..x + real (Suc j) * h} \<subseteq> U" using H by blast
    have bnd: "\<And>t. \<lbrakk>x \<le> t; t \<le> x + real (Suc j) * h\<rbrakk>
                 \<Longrightarrow> \<bar>(deriv ^^ Suc (Suc j)) f t\<bar> \<le> M"
      using H by blast
    have h_nz: "h \<noteq> 0" using h_pos by simp
    have Sj: "real (Suc j) * h = real j * h + h" by (simp add: algebra_simps)
    have jh_nonneg: "0 \<le> real j * h" using h_pos by simp

    define V where "V = Ush h U"
    have V_open: "open V" unfolding V_def by (rule Ush_open[OF U_open])

    have inU: "\<And>t. \<lbrakk>x \<le> t; t \<le> x + real j * h\<rbrakk> \<Longrightarrow> t \<in> U \<and> t + h \<in> U"
    proof -
      fix t :: real
      assume t1: "x \<le> t" and t2: "t \<le> x + real j * h"
      have "t \<le> x + real (Suc j) * h" using t2 h_pos Sj by simp
      then have tU: "t \<in> U" using t1 seg by auto
      have "x \<le> t + h" using t1 h_pos by simp
      moreover have "t + h \<le> x + real (Suc j) * h" using t2 Sj by simp
      ultimately have "t + h \<in> U" using seg by auto
      then show "t \<in> U \<and> t + h \<in> U" using tU by blast
    qed
    have seg_V: "{x..x + real j * h} \<subseteq> V"
      unfolding V_def Ush_def using inU by auto

    have chain': "\<And>i t. i < Suc (Suc j) \<Longrightarrow> t \<in> U
                    \<Longrightarrow> ((deriv ^^ i) f has_real_derivative (deriv ^^ Suc i) f t) (at t)"
      using chain by simp
    have commut: "\<And>m t. \<lbrakk>m \<le> Suc (Suc j); t \<in> V\<rbrakk>
                    \<Longrightarrow> (deriv ^^ m) (Dh h f) t = Dh h ((deriv ^^ m) f) t"
    proof -
      fix m :: nat and t :: real
      assume mle: "m \<le> Suc (Suc j)" and tV: "t \<in> V"
      show "(deriv ^^ m) (Dh h f) t = Dh h ((deriv ^^ m) f) t"
        using higher_deriv_Dh[OF h_nz U_open chain' mle] tV unfolding V_def by blast
    qed

    have chain_V: "\<And>i t. \<lbrakk>i \<le> j; t \<in> V\<rbrakk>
                     \<Longrightarrow> ((deriv ^^ i) (Dh h f) has_real_derivative
                            (deriv ^^ Suc i) (Dh h f) t) (at t)"
    proof -
      fix i :: nat and t :: real
      assume ij: "i \<le> j" and tV: "t \<in> V"
      have tU: "t \<in> U" using tV unfolding V_def by (rule Ush_mem)
      have thU: "t + h \<in> U" using tV unfolding V_def by (rule Ush_shift)
      have d1: "((deriv ^^ i) f has_real_derivative (deriv ^^ Suc i) f t) (at t)"
        using chain[OF le_SucI[OF ij] tU] .
      have d2: "((deriv ^^ i) f has_real_derivative (deriv ^^ Suc i) f (t + h)) (at (t + h))"
        using chain[OF le_SucI[OF ij] thU] .
      have base: "(Dh h ((deriv ^^ i) f) has_real_derivative Dh h ((deriv ^^ Suc i) f) t) (at t)"
        by (rule Dh_has_derivative[OF h_nz d1 d2])
      have agree: "\<And>s. s \<in> V \<Longrightarrow> Dh h ((deriv ^^ i) f) s = (deriv ^^ i) (Dh h f) s"
      proof -
        fix s :: real assume sV: "s \<in> V"
        show "Dh h ((deriv ^^ i) f) s = (deriv ^^ i) (Dh h f) s"
          using commut[of i s] ij sV by simp
      qed
      have transferred: "((deriv ^^ i) (Dh h f) has_real_derivative
                            Dh h ((deriv ^^ Suc i) f) t) (at t)"
        by (rule has_field_derivative_transform_within_open[OF base V_open tV agree])
      have "Dh h ((deriv ^^ Suc i) f) t = (deriv ^^ Suc i) (Dh h f) t"
        using commut[of "Suc i" t] ij tV by simp
      then show "((deriv ^^ i) (Dh h f) has_real_derivative
                    (deriv ^^ Suc i) (Dh h f) t) (at t)"
        using transferred by simp
    qed

    have bnd_V: "\<And>t. \<lbrakk>x \<le> t; t \<le> x + real j * h\<rbrakk>
                   \<Longrightarrow> \<bar>(deriv ^^ Suc j) (Dh h f) t\<bar> \<le> M"
    proof -
      fix t :: real
      assume t1: "x \<le> t" and t2: "t \<le> x + real j * h"
      have tV: "t \<in> V" using seg_V t1 t2 by auto
      have range_s: "\<And>s. \<lbrakk>t \<le> s; s \<le> t + h\<rbrakk> \<Longrightarrow> x \<le> s \<and> s \<le> x + real (Suc j) * h"
      proof -
        fix s :: real assume s1: "t \<le> s" and s2: "s \<le> t + h"
        have "x \<le> s" using t1 s1 by simp
        moreover have "s \<le> x + real (Suc j) * h" using s2 t2 Sj by simp
        ultimately show "x \<le> s \<and> s \<le> x + real (Suc j) * h" by blast
      qed
      have der_s: "\<And>s. \<lbrakk>t \<le> s; s \<le> t + h\<rbrakk>
                     \<Longrightarrow> ((deriv ^^ Suc j) f has_real_derivative
                            (deriv ^^ Suc (Suc j)) f s) (at s)"
      proof -
        fix s :: real assume s1: "t \<le> s" and s2: "s \<le> t + h"
        have "s \<in> U" using range_s[OF s1 s2] seg by auto
        then show "((deriv ^^ Suc j) f has_real_derivative
                      (deriv ^^ Suc (Suc j)) f s) (at s)"
          using chain[of "Suc j" s] by simp
      qed
      have bnd_s: "\<And>s. \<lbrakk>t \<le> s; s \<le> t + h\<rbrakk> \<Longrightarrow> \<bar>(deriv ^^ Suc (Suc j)) f s\<bar> \<le> M"
        using range_s bnd by blast
      have "\<bar>Dh h ((deriv ^^ Suc j) f) t\<bar> \<le> M"
        by (rule Dh_abs_bound[OF h_pos der_s bnd_s])
      moreover have "(deriv ^^ Suc j) (Dh h f) t = Dh h ((deriv ^^ Suc j) f) t"
        using commut[of "Suc j" t] tV by simp
      ultimately show "\<bar>(deriv ^^ Suc j) (Dh h f) t\<bar> \<le> M" by simp
    qed

    have hyps: "open V
                \<and> (\<forall>i t. i \<le> j \<longrightarrow> t \<in> V
                     \<longrightarrow> ((deriv ^^ i) (Dh h f) has_real_derivative
                            (deriv ^^ Suc i) (Dh h f) t) (at t))
                \<and> {x..x + real j * h} \<subseteq> V
                \<and> (\<forall>t. x \<le> t \<and> t \<le> x + real j * h
                      \<longrightarrow> \<bar>(deriv ^^ Suc j) (Dh h f) t\<bar> \<le> M)"
      using V_open chain_V seg_V bnd_V by blast
    have IH_applied: "\<bar>(Dh h ^^ j) (Dh h f) x - (deriv ^^ j) (Dh h f) x\<bar> \<le> real j * M * h"
      using Suc.IH hyps by blast

    have funpow_eq: "(Dh h ^^ j) (Dh h f) x = (Dh h ^^ Suc j) f x"
      by (simp add: funpow_swap1)
    have xV: "x \<in> V" using seg_V jh_nonneg by auto
    have mid: "(deriv ^^ j) (Dh h f) x = Dh h ((deriv ^^ j) f) x"
      using commut[of j x] xV by simp
    have first: "\<bar>(Dh h ^^ Suc j) f x - Dh h ((deriv ^^ j) f) x\<bar> \<le> real j * M * h"
      using IH_applied unfolding funpow_eq mid .

    have der_j: "\<And>s. \<lbrakk>x \<le> s; s \<le> x + h\<rbrakk>
                   \<Longrightarrow> ((deriv ^^ j) f has_real_derivative (deriv ^^ Suc j) f s) (at s)"
    proof -
      fix s :: real assume s1: "x \<le> s" and s2: "s \<le> x + h"
      have "s \<le> x + real (Suc j) * h" using s2 Sj jh_nonneg by simp
      then have "s \<in> U" using s1 seg by auto
      then show "((deriv ^^ j) f has_real_derivative (deriv ^^ Suc j) f s) (at s)"
        using chain[of j s] by simp
    qed
    obtain \<eta> where \<eta>1: "x < \<eta>" and \<eta>2: "\<eta> < x + h"
      and \<eta>eq: "Dh h ((deriv ^^ j) f) x = (deriv ^^ Suc j) f \<eta>"
      using Dh_mvt[OF h_pos der_j] by blast

    have second: "\<bar>Dh h ((deriv ^^ j) f) x - (deriv ^^ Suc j) f x\<bar> \<le> M * h"
    proof -
      have der2: "\<And>s. \<lbrakk>x \<le> s; s \<le> \<eta>\<rbrakk>
                    \<Longrightarrow> ((deriv ^^ Suc j) f has_real_derivative
                           (deriv ^^ Suc (Suc j)) f s) (at s)"
      proof -
        fix s :: real assume s1: "x \<le> s" and s2: "s \<le> \<eta>"
        have "s \<le> x + real (Suc j) * h" using s2 \<eta>2 Sj jh_nonneg by simp
        then have "s \<in> U" using s1 seg by auto
        then show "((deriv ^^ Suc j) f has_real_derivative
                      (deriv ^^ Suc (Suc j)) f s) (at s)"
          using chain[of "Suc j" s] by simp
      qed
      obtain z where z1: "x < z" and z2: "z < \<eta>"
        and zeq: "(deriv ^^ Suc j) f \<eta> - (deriv ^^ Suc j) f x
                    = (\<eta> - x) * (deriv ^^ Suc (Suc j)) f z"
        using MVT2[OF \<eta>1 der2] by blast
      have zM: "\<bar>(deriv ^^ Suc (Suc j)) f z\<bar> \<le> M"
      proof -
        have "x \<le> z" using z1 by simp
        moreover have "z \<le> x + real (Suc j) * h"
          using z2 \<eta>2 Sj jh_nonneg by simp
        ultimately show ?thesis using bnd by blast
      qed
      have "\<bar>(deriv ^^ Suc j) f \<eta> - (deriv ^^ Suc j) f x\<bar>
              = \<bar>\<eta> - x\<bar> * \<bar>(deriv ^^ Suc (Suc j)) f z\<bar>"
        using zeq by (simp add: abs_mult)
      also have "\<dots> \<le> h * M"
      proof (rule mult_mono)
        show "\<bar>\<eta> - x\<bar> \<le> h" using \<eta>1 \<eta>2 by simp
        show "\<bar>(deriv ^^ Suc (Suc j)) f z\<bar> \<le> M" using zM .
        show "0 \<le> h" using h_pos by simp
        show "0 \<le> \<bar>(deriv ^^ Suc (Suc j)) f z\<bar>" by simp
      qed
      finally show ?thesis
        unfolding \<eta>eq by (simp add: mult.commute)
    qed

    have "\<bar>(Dh h ^^ Suc j) f x - (deriv ^^ Suc j) f x\<bar>
            \<le> \<bar>(Dh h ^^ Suc j) f x - Dh h ((deriv ^^ j) f) x\<bar>
              + \<bar>Dh h ((deriv ^^ j) f) x - (deriv ^^ Suc j) f x\<bar>"
      using abs_triangle_ineq[of "(Dh h ^^ Suc j) f x - Dh h ((deriv ^^ j) f) x"
                                 "Dh h ((deriv ^^ j) f) x - (deriv ^^ Suc j) f x"]
      by simp
    also have "\<dots> \<le> real j * M * h + M * h"
      using first second by simp
    also have "\<dots> = real (Suc j) * M * h"
      by (simp add: algebra_simps)
    finally show "\<bar>(Dh h ^^ Suc j) f x - (deriv ^^ Suc j) f x\<bar> \<le> real (Suc j) * M * h" .
  qed
qed

text \<open>The same estimate under \<^const>\<open>C_k_on\<close>.\<close>
(* Auxiliary for estimate (4.4) in the proof of Theorem 4.1; not separately numbered. *)
corollary Dh_iterate_error:
  fixes f :: "real \<Rightarrow> real" and h M x :: real and j :: nat and U :: "real set"
  assumes h_pos: "0 < h"
  assumes U_open: "open U"
  assumes Ck: "C_k_on (Suc j) f U"
  assumes seg: "{x..x + real j * h} \<subseteq> U"
  assumes bnd: "\<And>t. \<lbrakk>x \<le> t; t \<le> x + real j * h\<rbrakk> \<Longrightarrow> \<bar>(deriv ^^ Suc j) f t\<bar> \<le> M"
  shows "\<bar>(Dh h ^^ j) f x - (deriv ^^ j) f x\<bar> \<le> real j * M * h"
proof -
  have chain: "\<And>i t. i \<le> j \<Longrightarrow> t \<in> U
                 \<Longrightarrow> ((deriv ^^ i) f has_real_derivative (deriv ^^ Suc i) f t) (at t)"
    using Ck_on_derivative_chain[OF Ck] by simp
  show ?thesis
    using Dh_iterate_error_all[OF h_pos] U_open chain seg bnd by blast
qed

subsection \<open>Equation (4.4) in the paper's own notation\<close>

text \<open>
  On a uniform partition, \<^const>\<open>forward_diff\<close> is the iterate of \<^const>\<open>Dh\<close> at \<open>x\<^sub>k\<close>.
\<close>
(* Auxiliary for estimate (4.4) in the proof of Theorem 4.1; not separately numbered. *)
lemma forward_diff_eq_Dh:
  fixes a b h :: real and N j k :: nat and xs :: "real list" and f :: "real \<Rightarrow> real"
  assumes h_def: "h = (b - a) / real N"
  assumes xs_def: "xs = unif_part a b N"
  assumes h_pos: "0 < h"
  assumes kj: "k + j \<le> N + 1"
  shows "forward_diff f xs h j k = (Dh h ^^ j) f (xs ! k)"
proof -
  have nodes: "\<And>v. v \<in> {0..j} \<Longrightarrow> f (xs ! (k + j - v)) = f (xs ! k + (real j - real v) * h)"
  proof -
    fix v :: nat assume "v \<in> {0..j}"
    then have vj: "v \<le> j" by simp
    have node1: "xs ! (k + j - v) = a + (real (k + j - v) - 1) * h"
      using xs_els[OF h_def xs_def] kj by auto
    have node2: "xs ! k = a + (real k - 1) * h"
      using xs_els[OF h_def xs_def] kj by auto
    have realsub: "real (k + j - v) = real k + real j - real v"
      using vj by (simp only: of_nat_diff)
    have "xs ! (k + j - v) = xs ! k + (real j - real v) * h"
      unfolding node1 node2 realsub by (simp add: algebra_simps)
    then show "f (xs ! (k + j - v)) = f (xs ! k + (real j - real v) * h)" by simp
  qed
  have sums: "(\<Sum>v\<in>{0..j}. real (j choose v) * (- 1) ^ v * f (xs ! (k + j - v)))
                = (\<Sum>v\<in>{0..j}. real (j choose v) * (- 1) ^ v
                                 * f (xs ! k + (real j - real v) * h))"
    by (rule sum.cong[OF refl]) (simp add: nodes)
  have "forward_diff f xs h j k
          = (1 / h ^ j) * (\<Sum>v\<in>{0..j}. real (j choose v) * (- 1) ^ v * f (xs ! (k + j - v)))"
    unfolding forward_diff_def by simp
  also have "\<dots> = (1 / h ^ j)
                    * (\<Sum>v\<in>{0..j}. real (j choose v) * (- 1) ^ v
                                     * f (xs ! k + (real j - real v) * h))"
    unfolding sums by (rule refl)
  also have "\<dots> = (Dh h ^^ j) f (xs ! k)"
  proof -
    have "(Dh h ^^ j) f (xs ! k)
            = (1 / h ^ j) * (\<Sum>v\<in>{0..j}. real (j choose v) * (- 1) ^ v
                                            * f (xs ! k + (real j - real v) * h))"
      using Dh_iterate_sum[OF h_pos] by blast
    then show ?thesis by (rule sym)
  qed
  finally show ?thesis .
qed

text \<open>
  Estimate (4.4) with the constant \<open>j M\<close>, where \<open>M\<close> bounds \<open>\<bar>f\<^sup>(\<^sup>j\<^sup>+\<^sup>1\<^sup>)\<bar>\<close> on
  \<open>[x\<^sub>k, x\<^sub>k\<^sub>+\<^sub>j]\<close>.
\<close>
(* Equation (4.4): general-order consistency estimate. *)
theorem forward_diff_consistency:
  fixes f :: "real \<Rightarrow> real" and a b h M :: real and N j k :: nat
    and xs :: "real list" and U :: "real set"
  assumes h_def: "h = (b - a) / real N"
  assumes xs_def: "xs = unif_part a b N"
  assumes h_pos: "0 < h"
  assumes kj: "k + j \<le> N + 1"
  assumes U_open: "open U"
  assumes Ck: "C_k_on (Suc j) f U"
  assumes seg: "{xs ! k..xs ! (k + j)} \<subseteq> U"
  assumes bnd: "\<And>t. \<lbrakk>xs ! k \<le> t; t \<le> xs ! (k + j)\<rbrakk> \<Longrightarrow> \<bar>(deriv ^^ Suc j) f t\<bar> \<le> M"
  shows "\<bar>forward_diff f xs h j k - (deriv ^^ j) f (xs ! k)\<bar> \<le> real j * M * h"
proof -
  have node1: "xs ! (k + j) = a + (real (k + j) - 1) * h"
    using xs_els[OF h_def xs_def] kj by auto
  have node2: "xs ! k = a + (real k - 1) * h"
    using xs_els[OF h_def xs_def] kj by auto
  have top: "xs ! (k + j) = xs ! k + real j * h"
    unfolding node1 node2 by (simp add: algebra_simps)
  have "\<bar>(Dh h ^^ j) f (xs ! k) - (deriv ^^ j) f (xs ! k)\<bar> \<le> real j * M * h"
    using Dh_iterate_error[OF h_pos U_open Ck] seg bnd unfolding top by blast
  then show ?thesis
    unfolding forward_diff_eq_Dh[OF h_def xs_def h_pos kj] .
qed

end
