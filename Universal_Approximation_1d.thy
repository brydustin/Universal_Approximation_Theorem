section \<open>The univariate approximation theorem\<close>

theory Universal_Approximation_1d
  imports Sigmoidal_Functions Partition_Facts Sup_Estimates
begin

text \<open>
  Theorem 2.1 of Costarelli and Spigler~\cite{CostarelliSpigler}: a continuous function on
  \([a,b]\) is approximated uniformly by a finite linear combination of shifted and scaled
  copies of a bounded sigmoidal function, with coefficients that are differences of samples.
  The construction is due to Chen, Chen, and Liu, and gives Cybenko's theorem~\cite{Cybenko}
  in one variable with the approximant written down.  The source is
  \url{https://doi.org/10.4208/ata.2013.v29.n2.8}.

  The theory first proves an estimate for sums of this form with an arbitrary sequence of
  coefficients.  It holds for every \(N\) and every slope.  For the samples of a target it
  gives an error bound in terms of the tolerance of the activation at distance \(h\) and of
  the oscillation of the target at the scales \(h\) and \(2h\).  Theorem 2.1 and the
  estimate of its proof in the source are consequences.  The derivative networks of Section 4
  use the same estimate.
\<close>

(* Auxiliary for Theorem 2.1; not separately numbered. *)
lemma uniform_continuity_interval:
  fixes f :: "real \<Rightarrow> real"
  assumes "continuous_on {a..b} f"
  assumes  "\<epsilon> > 0"
  shows "\<exists>\<delta>>0. (\<forall>x y. x \<in> {a..b} \<and> y \<in> {a..b} \<and> \<bar>x - y\<bar> < \<delta> \<longrightarrow> \<bar>f x - f y\<bar> < \<epsilon>)"
  by (metis assms compact_Icc compact_uniformly_continuous dist_real_def uniformly_continuous_on_def)

(* Equation (2.2): the univariate approximation network. *)
definition G_network :: "(real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "G_network \<sigma> f a b N w x =
    (\<Sum>k\<in>{2..N+1}. (f (unif_part a b N ! k) - f (unif_part a b N ! (k - 1)))
       * \<sigma> (w * (x - unif_part a b N ! k)))
    + f a * \<sigma> (w * (x - unif_part a b N ! 0))"

subsection \<open>The error bound\<close>

(* The estimate behind Theorems 2.1, 4.1, and 4.2, for a sequence of coefficients; supplementary. *)
lemma step_sum_error_bound:
  fixes \<sigma> :: "real \<Rightarrow> real" and q :: "nat \<Rightarrow> real" and N i :: nat and a b w x \<tau> D Ms :: real
  assumes ab: "a < b" and N: "0 < N"
    and sb: "\<And>t. \<bar>\<sigma> t\<bar> \<le> Ms"
    and sat: "saturated \<sigma> w ((b - a) / real N) \<tau>"
    and Dq: "\<And>k. k \<in> {2..N+1} \<Longrightarrow> \<bar>q k - q (k - 1)\<bar> \<le> D"
    and i: "i \<in> {1..N}"
    and xi: "x \<in> {unif_part a b N ! i .. unif_part a b N ! (i + 1)}"
  shows "\<bar>(\<Sum>k\<in>{2..N+1}. (q k - q (k - 1)) * \<sigma> (w * (x - unif_part a b N ! k)))
            + q 1 * \<sigma> (w * (x - unif_part a b N ! 0)) - q (if i = 1 then 1 else i - 1)\<bar>
          \<le> \<tau> * (\<bar>q 1\<bar> + real (N - 1) * D) + 2 * Ms * D"
proof -
  define h where "h = (b - a) / real N"
  define xs where "xs = unif_part a b N"
  note hx = h_def xs_def
  have hpos: "0 < h" by (rule h_pos[OF ab N h_def])
  have x0: "xs ! 0 = a - h" by (rule zeroth_element[OF hx])
  have x1: "xs ! 1 = a" by (rule first_element[OF hx])
  have adj: "xs ! k - xs ! (k - 1) = h" if "k \<in> {1..N+1}" for k
    using difference_of_adj_terms[OF hx] that by blast
  have mono: "xs ! j \<le> xs ! k" if "j \<in> {1..N+1}" "k \<in> {1..N+1}" "j \<le> k" for j k
    using list_increasing[OF ab N hx] that by blast
  have sat1: "\<bar>\<sigma> (w * t) - 1\<bar> \<le> \<tau>" if "h \<le> t" for t
    using sat that unfolding saturated_def h_def by blast
  have sat0: "\<bar>\<sigma> (w * t)\<bar> \<le> \<tau>" if "t \<le> - h" for t
    using sat that unfolding saturated_def h_def by blast
  have Ms0: "0 \<le> Ms" using sb[of 0] by linarith
  have \<tau>0: "0 \<le> \<tau>" by (rule saturated_tolerance_nonneg[OF sat])
  have D0: "0 \<le> D"
  proof -
    have "(2::nat) \<in> {2..N+1}" using N by simp
    then have "\<bar>q 2 - q (2 - 1)\<bar> \<le> D" by (rule Dq)
    then show ?thesis by linarith
  qed
  have xlo: "xs ! i \<le> x" and xhi: "x \<le> xs ! (i + 1)" using xi unfolding xs_def by auto
  have ax: "a \<le> x"
  proof -
    have "xs ! 1 \<le> xs ! i" by (rule mono) (use i in auto)
    then show ?thesis using xlo unfolding x1 by linarith
  qed
  define r where "r = (if i = 1 then 1 else i - 1)"
  have r1: "1 \<le> r" and rN: "r \<le> N + 1" and ri: "r \<le> i" using i unfolding r_def by auto
  define \<Delta> where "\<Delta> k = q k - q (k - 1)" for k
  define S where "S k = \<sigma> (w * (x - xs ! k))" for k
  define H where "H k = (if k \<le> r then 1 else 0 :: real)" for k

  have \<Delta>k: "\<bar>\<Delta> k\<bar> \<le> D" if "k \<in> {2..N+1}" for k
    unfolding \<Delta>_def by (rule Dq[OF that])

  have tele: "(\<Sum>k\<in>{2..N+1}. \<Delta> k * H k) = q r - q 1"
  proof -
    have seteq: "{2..N+1} \<inter> {..r} = {Suc 1..r}" using rN by auto
    have "(\<Sum>k\<in>{2..N+1}. \<Delta> k * H k) = (\<Sum>k\<in>{2..N+1}. if k \<in> {..r} then \<Delta> k else 0)"
      by (rule sum.cong) (auto simp: H_def)
    also have "\<dots> = (\<Sum>k\<in>{Suc 1..r}. \<Delta> k)"
      unfolding seteq[symmetric] by (rule sum.inter_restrict[symmetric]) simp
    also have "\<dots> = (\<Sum>k\<in>{Suc 1..r}. q k - q (k - 1))"
      by (rule sum.cong) (auto simp: \<Delta>_def)
    also have "\<dots> = q r - q 1"
      by (rule sum_telescope'') (use r1 in simp)
    finally show ?thesis .
  qed

  have split: "(\<Sum>k\<in>{2..N+1}. \<Delta> k * (S k - H k)) = (\<Sum>k\<in>{2..N+1}. \<Delta> k * S k) - (q r - q 1)"
    unfolding tele[symmetric] by (simp add: right_diff_distrib sum_subtractf)
  have decomp: "(\<Sum>k\<in>{2..N+1}. \<Delta> k * S k) + q 1 * \<sigma> (w * (x - xs ! 0)) - q r
      = q 1 * (\<sigma> (w * (x - xs ! 0)) - 1) + (\<Sum>k\<in>{2..N+1}. \<Delta> k * (S k - H k))"
    unfolding split by (simp add: algebra_simps)

  have b0: "\<bar>q 1 * (\<sigma> (w * (x - xs ! 0)) - 1)\<bar> \<le> \<bar>q 1\<bar> * \<tau>"
  proof -
    have d: "h \<le> x - xs ! 0" using ax unfolding x0 by simp
    have "\<bar>\<sigma> (w * (x - xs ! 0)) - 1\<bar> \<le> \<tau>" by (rule sat1[OF d])
    then show ?thesis by (simp add: abs_mult mult_left_mono)
  qed

  have bk: "\<bar>\<Delta> k * (S k - H k)\<bar>
      \<le> D * ((if k = i + 1 then Ms else \<tau>) + (if k = i then Ms else 0))"
    if k: "k \<in> {2..N+1}" for k
  proof -
    have k1: "k \<in> {1..N+1}" using k by auto
    have SH: "\<bar>S k - H k\<bar> \<le> (if k = i + 1 then Ms else \<tau>) + (if k = i then Ms else 0)"
    proof -
      consider (lo) "k \<le> r" | (mid) "r < k" "k \<le> i + 1" | (hi) "i + 2 \<le> k" by linarith
      then show ?thesis
      proof cases
        case lo
        have i2: "2 \<le> i" using lo k i unfolding r_def by (auto split: if_splits)
        have kle: "k \<le> i - 1" using lo i2 unfolding r_def by simp
        have "xs ! k \<le> xs ! (i - 1)" by (rule mono) (use k1 i i2 kle in auto)
        moreover have "xs ! i - xs ! (i - 1) = h" by (rule adj) (use i in auto)
        ultimately have "h \<le> x - xs ! k" using xlo by linarith
        then have "\<bar>S k - 1\<bar> \<le> \<tau>" unfolding S_def by (rule sat1)
        moreover have "H k = 1" using lo unfolding H_def by simp
        moreover have "k \<noteq> i" "k \<noteq> i + 1" using kle i2 by auto
        ultimately show ?thesis by simp
      next
        case mid
        have "H k = 0" using mid unfolding H_def by simp
        moreover have "\<bar>S k\<bar> \<le> Ms" unfolding S_def by (rule sb)
        moreover have "k = i \<or> k = i + 1" using mid i unfolding r_def by (auto split: if_splits)
        ultimately show ?thesis using \<tau>0 Ms0 by auto
      next
        case hi
        have i2r: "i + 2 \<in> {1..N+1}" using hi k by auto
        have "xs ! (i + 2) \<le> xs ! k" by (rule mono[OF i2r k1 hi])
        moreover have "xs ! (i + 2) - xs ! (i + 1) = h" using adj[OF i2r] by simp
        ultimately have "x - xs ! k \<le> - h" using xhi by linarith
        then have "\<bar>S k\<bar> \<le> \<tau>" unfolding S_def by (rule sat0)
        moreover have "H k = 0" using hi ri unfolding H_def by simp
        moreover have "k \<noteq> i" "k \<noteq> i + 1" using hi by auto
        ultimately show ?thesis by simp
      qed
    qed
    have "\<bar>\<Delta> k * (S k - H k)\<bar> = \<bar>\<Delta> k\<bar> * \<bar>S k - H k\<bar>" by (rule abs_mult)
    also have "\<dots> \<le> D * ((if k = i + 1 then Ms else \<tau>) + (if k = i then Ms else 0))"
      by (rule mult_mono[OF \<Delta>k[OF k] SH D0 abs_ge_zero])
    finally show ?thesis .
  qed

  have sumb: "(\<Sum>k\<in>{2..N+1}. \<bar>\<Delta> k * (S k - H k)\<bar>) \<le> D * (real (N - 1) * \<tau> + 2 * Ms)"
  proof -
    have mem: "i + 1 \<in> {2..N+1}" using i by auto
    have e1: "(\<Sum>k\<in>{2..N+1}. if k = i + 1 then Ms else \<tau>)
        = Ms + (\<Sum>k\<in>{2..N+1} - {i + 1}. if k = i + 1 then Ms else \<tau>)"
      using sum.remove[OF _ mem, of "\<lambda>k. if k = i + 1 then Ms else \<tau>"] by simp
    have e2: "(\<Sum>k\<in>{2..N+1} - {i + 1}. if k = i + 1 then Ms else \<tau>)
        = (\<Sum>k\<in>{2..N+1} - {i + 1}. \<tau>)"
      by (rule sum.cong) auto
    have e3: "(\<Sum>k\<in>{2..N+1} - {i + 1}. \<tau>) = real (N - 1) * \<tau>"
      using mem by (simp add: card_Diff_singleton)
    have s1: "(\<Sum>k\<in>{2..N+1}. if k = i + 1 then Ms else \<tau>) = Ms + real (N - 1) * \<tau>"
      unfolding e1 e2 e3 ..
    have s2: "(\<Sum>k\<in>{2..N+1}. if k = i then Ms else 0) \<le> Ms"
      using Ms0 by (simp add: sum.delta)
    have "(\<Sum>k\<in>{2..N+1}. \<bar>\<Delta> k * (S k - H k)\<bar>)
        \<le> (\<Sum>k\<in>{2..N+1}. D * ((if k = i + 1 then Ms else \<tau>) + (if k = i then Ms else 0)))"
      by (rule sum_mono) (rule bk)
    also have "\<dots> = D * ((\<Sum>k\<in>{2..N+1}. if k = i + 1 then Ms else \<tau>)
                        + (\<Sum>k\<in>{2..N+1}. if k = i then Ms else 0))"
      by (simp only: sum.distrib[symmetric] sum_distrib_left)
    also have "\<dots> \<le> D * ((Ms + real (N - 1) * \<tau>) + Ms)"
      unfolding s1 by (intro mult_left_mono add_left_mono s2 D0)
    finally show ?thesis by (simp add: algebra_simps)
  qed

  have "\<bar>(\<Sum>k\<in>{2..N+1}. \<Delta> k * S k) + q 1 * \<sigma> (w * (x - xs ! 0)) - q r\<bar>
      \<le> \<bar>q 1 * (\<sigma> (w * (x - xs ! 0)) - 1)\<bar> + \<bar>\<Sum>k\<in>{2..N+1}. \<Delta> k * (S k - H k)\<bar>"
    unfolding decomp by linarith
  also have "\<dots> \<le> \<bar>q 1\<bar> * \<tau> + D * (real (N - 1) * \<tau> + 2 * Ms)"
    using b0 sumb sum_abs[of "\<lambda>k. \<Delta> k * (S k - H k)" "{2..N+1}"] by linarith
  also have "\<dots> = \<tau> * (\<bar>q 1\<bar> + real (N - 1) * D) + 2 * Ms * D"
    by (simp add: algebra_simps)
  finally show ?thesis unfolding \<Delta>_def S_def r_def xs_def .
qed

(* Proof estimate of Theorem 2.1 with the two tolerances kept separate; supplementary. *)
lemma G_network_error_bound:
  fixes \<sigma> f :: "real \<Rightarrow> real" and N :: nat and a b w x \<tau> \<eta>1 \<eta>2 Ms :: real
  assumes ab: "a < b" and N: "0 < N"
    and sb: "\<And>t. \<bar>\<sigma> t\<bar> \<le> Ms"
    and sat: "saturated \<sigma> w ((b - a) / real N) \<tau>"
    and m1: "\<And>u v. u \<in> {a..b} \<Longrightarrow> v \<in> {a..b} \<Longrightarrow> \<bar>u - v\<bar> \<le> (b - a) / real N
               \<Longrightarrow> \<bar>f u - f v\<bar> \<le> \<eta>1"
    and m2: "\<And>u v. u \<in> {a..b} \<Longrightarrow> v \<in> {a..b} \<Longrightarrow> \<bar>u - v\<bar> \<le> 2 * ((b - a) / real N)
               \<Longrightarrow> \<bar>f u - f v\<bar> \<le> \<eta>2"
    and x: "x \<in> {a..b}"
  shows "\<bar>G_network \<sigma> f a b N w x - f x\<bar>
           \<le> \<tau> * (\<bar>f a\<bar> + real (N - 1) * \<eta>1) + 2 * Ms * \<eta>1 + \<eta>2"
proof -
  define h where "h = (b - a) / real N"
  define xs where "xs = unif_part a b N"
  note hx = h_def xs_def
  have hpos: "0 < h" by (rule h_pos[OF ab N h_def])
  have x1: "xs ! 1 = a" by (rule first_element[OF hx])
  have adj: "xs ! k - xs ! (k - 1) = h" if "k \<in> {1..N+1}" for k
    using difference_of_adj_terms[OF hx] that by blast
  have inab: "xs ! k \<in> {a..b}" if "k \<in> {1..N+1}" for k
    using els_in_ab[OF ab N hx] that by blast
  obtain i where i: "i \<in> {1..N}" and xi: "x \<in> {xs ! i .. xs ! (i + 1)}"
    using exists_containing_interval[OF ab N hx x] by blast
  define r where "r = (if i = 1 then 1 else i - 1)"
  have Dq: "\<bar>f (xs ! k) - f (xs ! (k - 1))\<bar> \<le> \<eta>1" if k: "k \<in> {2..N+1}" for k
  proof -
    have k1: "k \<in> {1..N+1}" and k2: "k - 1 \<in> {1..N+1}" using k by auto
    have "\<bar>xs ! k - xs ! (k - 1)\<bar> \<le> (b - a) / real N"
      using adj[OF k1] hpos unfolding h_def by linarith
    then show ?thesis by (rule m1[OF inab[OF k1] inab[OF k2]])
  qed
  note est = step_sum_error_bound[where q = "\<lambda>k. f (unif_part a b N ! k)" and D = \<eta>1,
      OF ab N sb sat Dq[unfolded xs_def] i xi[unfolded xs_def]]
  have step: "\<bar>G_network \<sigma> f a b N w x - f (xs ! r)\<bar>
      \<le> \<tau> * (\<bar>f a\<bar> + real (N - 1) * \<eta>1) + 2 * Ms * \<eta>1"
    using est unfolding G_network_def r_def xs_def x1[unfolded xs_def] .
  have anchor: "\<bar>f (xs ! r) - f x\<bar> \<le> \<eta>2"
  proof -
    have rin: "r \<in> {1..N+1}" using i unfolding r_def by auto
    have xlo: "xs ! i \<le> x" and xhi: "x \<le> xs ! (i + 1)" using xi by auto
    have up: "xs ! (i + 1) - xs ! i = h" using adj[of "i + 1"] i by auto
    have dist: "\<bar>xs ! r - x\<bar> \<le> 2 * h"
    proof (cases "i = 1")
      case True
      have req: "r = 1" using True unfolding r_def by simp
      show ?thesis unfolding req using up xlo xhi True hpos by simp
    next
      case False
      have req: "r = i - 1" using False unfolding r_def by simp
      have "xs ! i - xs ! (i - 1) = h" using adj[of i] i by auto
      then show ?thesis unfolding req using up xlo xhi hpos by linarith
    qed
    show ?thesis by (rule m2[OF inab[OF rin] x dist[unfolded h_def]])
  qed
  show ?thesis using step anchor by linarith
qed

subsection \<open>Lipschitz targets\<close>

(* The error bound for a Lipschitz target: order 1/N for every N; supplementary. *)
theorem G_network_lipschitz_error:
  fixes \<sigma> f :: "real \<Rightarrow> real" and N :: nat
  assumes ab: "a < b" and N: "0 < N"
    and sb: "\<And>t. \<bar>\<sigma> t\<bar> \<le> Ms"
    and sat: "saturated \<sigma> w ((b - a) / real N) \<tau>"
    and L: "0 \<le> L"
    and lip: "\<And>u v. u \<in> {a..b} \<Longrightarrow> v \<in> {a..b} \<Longrightarrow> \<bar>f u - f v\<bar> \<le> L * \<bar>u - v\<bar>"
    and x: "x \<in> {a..b}"
  shows "\<bar>G_network \<sigma> f a b N w x - f x\<bar>
           \<le> \<tau> * (\<bar>f a\<bar> + L * (b - a)) + 2 * (1 + Ms) * L * (b - a) / real N"
proof -
  define h where "h = (b - a) / real N"
  have hpos: "0 < h" unfolding h_def using ab N by simp
  have Nh: "real N * h = b - a" unfolding h_def using N by simp
  have \<tau>0: "0 \<le> \<tau>" by (rule saturated_tolerance_nonneg[OF sat])
  have m1: "\<bar>f u - f v\<bar> \<le> L * h" if "u \<in> {a..b}" "v \<in> {a..b}" "\<bar>u - v\<bar> \<le> (b - a) / real N" for u v
  proof -
    have "\<bar>f u - f v\<bar> \<le> L * \<bar>u - v\<bar>" by (rule lip[OF that(1,2)])
    also have "\<dots> \<le> L * h" using that(3) L unfolding h_def by (intro mult_left_mono)
    finally show ?thesis .
  qed
  have m2: "\<bar>f u - f v\<bar> \<le> L * (2 * h)"
    if "u \<in> {a..b}" "v \<in> {a..b}" "\<bar>u - v\<bar> \<le> 2 * ((b - a) / real N)" for u v
  proof -
    have "\<bar>f u - f v\<bar> \<le> L * \<bar>u - v\<bar>" by (rule lip[OF that(1,2)])
    also have "\<dots> \<le> L * (2 * h)" using that(3) L unfolding h_def by (intro mult_left_mono)
    finally show ?thesis .
  qed
  have "\<bar>G_network \<sigma> f a b N w x - f x\<bar>
      \<le> \<tau> * (\<bar>f a\<bar> + real (N - 1) * (L * h)) + 2 * Ms * (L * h) + L * (2 * h)"
    by (rule G_network_error_bound[OF ab N sb sat m1 m2 x])
  also have "\<dots> \<le> \<tau> * (\<bar>f a\<bar> + L * (b - a)) + 2 * Ms * (L * h) + L * (2 * h)"
  proof -
    have "real (N - 1) * (L * h) \<le> real N * (L * h)"
      using L hpos by (intro mult_right_mono) auto
    also have "\<dots> = L * (b - a)" by (simp only: mult.left_commute[of "real N" L h] Nh)
    finally have "real (N - 1) * (L * h) \<le> L * (b - a)" .
    then have "\<tau> * (\<bar>f a\<bar> + real (N - 1) * (L * h)) \<le> \<tau> * (\<bar>f a\<bar> + L * (b - a))"
      using \<tau>0 by (intro mult_left_mono) auto
    then show ?thesis by linarith
  qed
  finally have "\<bar>G_network \<sigma> f a b N w x - f x\<bar>
      \<le> \<tau> * (\<bar>f a\<bar> + L * (b - a)) + 2 * Ms * (L * h) + L * (2 * h)" .
  moreover have "2 * Ms * (L * h) + L * (2 * h) = 2 * (1 + Ms) * L * (b - a) / real N"
    unfolding h_def using N by (simp add: field_simps)
  ultimately show ?thesis by linarith
qed

subsection \<open>Theorem 2.1 for every sufficiently large slope\<close>

(* Remark after Theorem 2.1: the bound holds for every slope beyond a threshold. *)
theorem sigmoidal_approximation_all_weights:
  fixes \<sigma> f :: "real \<Rightarrow> real"
  assumes sig: "sigmoidal \<sigma>" and bnd: "bounded_function \<sigma>"
    and ab: "a < b" and fc: "continuous_on {a..b} f" and e: "0 < e"
  shows "\<exists>N w0. 0 < N \<and> 0 < w0 \<and> (\<forall>w\<ge>w0. \<forall>x\<in>{a..b}. \<bar>G_network \<sigma> f a b N w x - f x\<bar> < e)"
proof -
  obtain Ms where sb: "\<And>t. \<bar>\<sigma> t\<bar> \<le> Ms"
    using bnd unfolding bounded_function_bdd_above bdd_above_def by auto
  have Ms0: "0 \<le> Ms" using sb[of 0] by linarith
  define c where "c = 2 * (1 + Ms)"
  have c0: "0 < c" unfolding c_def using Ms0 by simp
  define \<eta> where "\<eta> = e / c"
  have \<eta>0: "0 < \<eta>" unfolding \<eta>_def using e c0 by simp
  have c\<eta>: "c * \<eta> = e" unfolding \<eta>_def using c0 by simp
  obtain \<delta> where \<delta>0: "0 < \<delta>"
    and \<delta>: "\<forall>u v. u \<in> {a..b} \<and> v \<in> {a..b} \<and> \<bar>u - v\<bar> < \<delta> \<longrightarrow> \<bar>f u - f v\<bar> < \<eta>"
    using uniform_continuity_interval[OF fc \<eta>0] by blast
  obtain N :: nat where Nbig: "2 * (b - a) / \<delta> < real N"
    using reals_Archimedean2 by blast
  have N: "0 < N"
  proof (rule ccontr)
    assume "\<not> 0 < N"
    then have "real N = 0" by simp
    moreover have "0 < 2 * (b - a) / \<delta>" using ab \<delta>0 by simp
    ultimately show False using Nbig by linarith
  qed
  define h where "h = (b - a) / real N"
  have hpos: "0 < h" unfolding h_def using ab N by simp
  have h2: "2 * h < \<delta>"
  proof -
    have "2 * (b - a) < \<delta> * real N" using Nbig \<delta>0 by (simp add: field_simps)
    then show ?thesis unfolding h_def using N by (simp add: field_simps)
  qed
  have m1: "\<bar>f u - f v\<bar> \<le> \<eta>" if "u \<in> {a..b}" "v \<in> {a..b}" "\<bar>u - v\<bar> \<le> (b - a) / real N" for u v
  proof -
    have "\<bar>u - v\<bar> < \<delta>" using that(3) h2 hpos unfolding h_def by linarith
    then show ?thesis using \<delta> that(1,2) by (simp add: less_imp_le)
  qed
  have m2: "\<bar>f u - f v\<bar> \<le> \<eta>"
    if "u \<in> {a..b}" "v \<in> {a..b}" "\<bar>u - v\<bar> \<le> 2 * ((b - a) / real N)" for u v
  proof -
    have "\<bar>u - v\<bar> < \<delta>" using that(3) h2 unfolding h_def by linarith
    then show ?thesis using \<delta> that(1,2) by (simp add: less_imp_le)
  qed
  define \<tau> where "\<tau> = \<eta> / (\<bar>f a\<bar> + real N * \<eta> + 1)"
  have den: "0 < \<bar>f a\<bar> + real N * \<eta> + 1" using \<eta>0 by (simp add: add_nonneg_pos)
  have \<tau>0: "0 < \<tau>" unfolding \<tau>_def using \<eta>0 den by simp
  have \<tau>b: "\<tau> * (\<bar>f a\<bar> + real (N - 1) * \<eta>) < \<eta>"
  proof -
    have "\<bar>f a\<bar> + real (N - 1) * \<eta> \<le> \<bar>f a\<bar> + real N * \<eta>"
      using \<eta>0 by (simp add: mult_right_mono)
    then have "\<tau> * (\<bar>f a\<bar> + real (N - 1) * \<eta>) \<le> \<tau> * (\<bar>f a\<bar> + real N * \<eta>)"
      using \<tau>0 by (simp add: mult_left_mono)
    also have "\<dots> < \<tau> * (\<bar>f a\<bar> + real N * \<eta> + 1)" using \<tau>0 by simp
    also have "\<dots> = \<eta>" unfolding \<tau>_def using den by simp
    finally show ?thesis .
  qed
  obtain w0 where w0: "0 < w0" and sat: "\<forall>w\<ge>w0. saturated \<sigma> w h \<tau>"
    using sigmoidal_saturated[OF sig \<tau>0 hpos] by blast
  have "\<bar>G_network \<sigma> f a b N w x - f x\<bar> < e" if w: "w0 \<le> w" and x: "x \<in> {a..b}" for w x
  proof -
    have s: "saturated \<sigma> w ((b - a) / real N) \<tau>" using sat w unfolding h_def by blast
    have "\<bar>G_network \<sigma> f a b N w x - f x\<bar>
        \<le> \<tau> * (\<bar>f a\<bar> + real (N - 1) * \<eta>) + 2 * Ms * \<eta> + \<eta>"
      by (rule G_network_error_bound[OF ab N sb s m1 m2 x])
    also have "\<dots> < \<eta> + 2 * Ms * \<eta> + \<eta>" using \<tau>b by linarith
    also have "\<dots> = c * \<eta>" unfolding c_def by (simp add: algebra_simps)
    also have "\<dots> = e" by (rule c\<eta>)
    finally show ?thesis .
  qed
  then show ?thesis using N w0 by blast
qed

subsection \<open>The parameters of the source\<close>

text \<open>
  The proof of Theorem 2.1 in the source takes \<open>\<eta>\<close> as \<open>\<epsilon>\<close> divided by the sum of the
  supremum of \<open>f\<close>, twice the supremum of \<open>\<sigma>\<close>, and \<open>2\<close>.  It takes a modulus of continuity
  \<open>\<delta>\<close> for \<open>\<eta>\<close>, a number \<open>N > 3\<close> with \<open>N > 2(b-a)/\<delta>\<close> and \<open>N > 1/\<eta>\<close>, and a slope whose
  tolerance at distance \<open>h\<close> is \<open>1/N\<close>.  These choices are an instance of the error bound.
\<close>
(* Theorem 2.1, proof estimate: any sufficiently fine N and saturated weight work. *)
lemma sigmoidal_approximation_fixed_parameters:
  fixes \<sigma> f :: "real \<Rightarrow> real" and N :: nat and w \<eta> \<delta> \<epsilon> a b :: real
  assumes bounded_sigmoidal: "bounded_function \<sigma>"
    and a_lt_b: "a < b" and contin_f: "continuous_on {a..b} f"
    and eta_eq: "\<eta> = \<epsilon> / (Sup ((\<lambda>x. \<bar>f x\<bar>) ` {a..b}) + 2 * Sup ((\<lambda>x. \<bar>\<sigma> x\<bar>) ` UNIV) + 2)"
    and \<eta>_pos: "0 < \<eta>" and \<delta>_pos: "0 < \<delta>"
    and \<delta>_prop: "\<forall>x\<in>{a..b}. \<forall>y\<in>{a..b}. \<bar>x-y\<bar> < \<delta> \<longrightarrow> \<bar>f x-f y\<bar> < \<eta>"
    and N_defining_properties: "real N > 2*(b-a)/\<delta> \<and> N > 3 \<and> real N > 1/\<eta>"
    and sat: "\<forall>k < N+2.
       (\<forall>x. x - unif_part a b N ! k \<ge> (b-a)/N \<longrightarrow> \<bar>\<sigma> (w*(x-unif_part a b N ! k))-1\<bar> < 1/N) \<and>
       (\<forall>x. x - unif_part a b N ! k \<le> -((b-a)/N) \<longrightarrow> \<bar>\<sigma> (w*(x-unif_part a b N ! k))\<bar> < 1/N)"
  defines "xs \<equiv> unif_part a b"
  shows "\<forall>x\<in>{a..b}. \<bar>(\<Sum>k = 2..N + 1. (f (xs N ! k) - f (xs N ! (k - 1))) * \<sigma> (w * (x - xs N ! k))) + f a * \<sigma> (w * (x - xs N ! 0)) - f x\<bar> < \<epsilon>"
proof (intro ballI)
  fix x assume x: "x \<in> {a..b}"
  define Ms where "Ms = Sup ((\<lambda>x. \<bar>\<sigma> x\<bar>) ` UNIV)"
  define Mf where "Mf = Sup ((\<lambda>x. \<bar>f x\<bar>) ` {a..b})"
  have N3: "3 < N" and N1: "2 * (b - a) / \<delta> < real N" and N2: "1 / \<eta> < real N"
    using N_defining_properties by auto
  have N0: "0 < N" using N3 by simp
  define h where "h = (b - a) / real N"
  have hpos: "0 < h" unfolding h_def using a_lt_b N0 by simp
  have sb: "\<bar>\<sigma> t\<bar> \<le> Ms" for t
    unfolding Ms_def using bounded_sigmoidal unfolding bounded_function_bdd_above
    by (intro cSUP_upper) auto
  have Ms0: "0 \<le> Ms" using sb[of 0] by linarith
  have bddf: "bdd_above ((\<lambda>x. \<bar>f x\<bar>) ` {a..b})"
  proof -
    have "compact ((\<lambda>x. \<bar>f x\<bar>) ` {a..b})"
      by (intro compact_continuous_image continuous_intros contin_f) simp
    then show ?thesis by (intro bounded_imp_bdd_above compact_imp_bounded)
  qed
  have fa: "\<bar>f a\<bar> \<le> Mf"
    unfolding Mf_def by (rule cSUP_upper[OF _ bddf]) (use a_lt_b in simp)
  have Mf0: "0 \<le> Mf" using fa by linarith
  have den: "0 < Mf + 2 * Ms + 2" using Mf0 Ms0 by linarith
  have etaD: "\<eta> = \<epsilon> / (Mf + 2 * Ms + 2)" unfolding Mf_def Ms_def by (rule eta_eq)
  have eps: "(Mf + 2 * Ms + 2) * \<eta> = \<epsilon>" unfolding etaD using den by simp

  have x1: "unif_part a b N ! 1 = a" by (rule first_element[OF h_def refl])
  have k1: "(1::nat) < N + 2" by simp
  have A: "\<forall>y. y - unif_part a b N ! 1 \<ge> (b-a)/N
        \<longrightarrow> \<bar>\<sigma> (w*(y-unif_part a b N ! 1))-1\<bar> < 1/N"
    and B: "\<forall>y. y - unif_part a b N ! 1 \<le> -((b-a)/N)
        \<longrightarrow> \<bar>\<sigma> (w*(y-unif_part a b N ! 1))\<bar> < 1/N"
    using sat[rule_format, OF k1] by blast+
  have sat': "saturated \<sigma> w ((b - a) / real N) (1 / real N)"
    unfolding saturated_def
  proof (intro conjI allI impI)
    fix t :: real assume t: "(b - a) / real N \<le> t"
    show "\<bar>\<sigma> (w * t) - 1\<bar> \<le> 1 / real N"
      using A[rule_format, of "a + t"] t unfolding x1 by simp
  next
    fix t :: real assume t: "t \<le> - ((b - a) / real N)"
    show "\<bar>\<sigma> (w * t)\<bar> \<le> 1 / real N"
      using B[rule_format, of "a + t"] t unfolding x1 by simp
  qed

  have h2: "2 * h < \<delta>"
  proof -
    have "2 * (b - a) < \<delta> * real N" using N1 \<delta>_pos by (simp add: field_simps)
    then show ?thesis unfolding h_def using N0 by (simp add: field_simps)
  qed
  have m1: "\<bar>f u - f v\<bar> \<le> \<eta>"
    if "u \<in> {a..b}" "v \<in> {a..b}" "\<bar>u - v\<bar> \<le> (b - a) / real N" for u v
  proof -
    have "\<bar>u - v\<bar> < \<delta>" using that(3) h2 hpos unfolding h_def by linarith
    then have "\<bar>f u - f v\<bar> < \<eta>" using \<delta>_prop that(1,2) by blast
    then show ?thesis by simp
  qed
  have m2: "\<bar>f u - f v\<bar> \<le> \<eta>"
    if "u \<in> {a..b}" "v \<in> {a..b}" "\<bar>u - v\<bar> \<le> 2 * ((b - a) / real N)" for u v
  proof -
    have "\<bar>u - v\<bar> < \<delta>" using that(3) h2 unfolding h_def by linarith
    then have "\<bar>f u - f v\<bar> < \<eta>" using \<delta>_prop that(1,2) by blast
    then show ?thesis by simp
  qed
  have "\<bar>G_network \<sigma> f a b N w x - f x\<bar>
      \<le> 1 / real N * (\<bar>f a\<bar> + real (N - 1) * \<eta>) + 2 * Ms * \<eta> + \<eta>"
    by (rule G_network_error_bound[OF a_lt_b N0 sb sat' m1 m2 x])
  then have bound: "\<bar>G_network \<sigma> f a b N w x - f x\<bar>
      \<le> 1 / real N * \<bar>f a\<bar> + 1 / real N * (real (N - 1) * \<eta>) + 2 * Ms * \<eta> + \<eta>"
    by (simp add: distrib_left)
  have invN: "1 / real N < \<eta>" using N2 \<eta>_pos N0 by (simp add: field_simps)
  have t1: "1 / real N * \<bar>f a\<bar> \<le> \<eta> * Mf"
    using invN fa \<eta>_pos by (intro mult_mono) auto
  have t2: "1 / real N * (real (N - 1) * \<eta>) < \<eta>"
  proof -
    have "real (N - 1) < real N" using N0 by simp
    then have "real (N - 1) * \<eta> < real N * \<eta>" using \<eta>_pos by simp
    then show ?thesis using N0 by (simp add: field_simps)
  qed
  have "\<bar>G_network \<sigma> f a b N w x - f x\<bar> < \<eta> * Mf + \<eta> + 2 * Ms * \<eta> + \<eta>"
    using bound t1 t2 by linarith
  also have "\<dots> = \<epsilon>" unfolding eps[symmetric] by (simp add: algebra_simps)
  finally show "\<bar>(\<Sum>k = 2..N + 1. (f (xs N ! k) - f (xs N ! (k - 1))) * \<sigma> (w * (x - xs N ! k)))
      + f a * \<sigma> (w * (x - xs N ! 0)) - f x\<bar> < \<epsilon>"
    unfolding G_network_def xs_def .
qed

subsection \<open>Theorem 2.1\<close>

(* Theorem 2.1: pointwise formulation. *)
theorem sigmoidal_approximation_theorem:
  assumes sigmoidal_function: "sigmoidal \<sigma>"
  assumes bounded_sigmoidal: "bounded_function \<sigma>"
  assumes a_lt_b: "a < b"
  assumes contin_f: "continuous_on {a..b} f"
  assumes eps_pos: "0 < \<epsilon>"
  defines "xs N \<equiv> unif_part a b N"
  shows "\<exists>N::nat. \<exists>(w::real) > 0.(N > 0) \<and>
           (\<forall>x \<in> {a..b}. 
               \<bar>(\<Sum>k\<in>{2..N+1}. (f(xs N ! k) - f(xs N ! (k - 1))) * \<sigma>(w * (x - xs N ! k)))
                              + f(a) * \<sigma>(w * (x - xs N ! 0)) - f x\<bar> < \<epsilon>)"proof -
  obtain N w0 where N: "0 < N" and w0: "0 < w0"
    and bd: "\<forall>w\<ge>w0. \<forall>x\<in>{a..b}. \<bar>G_network \<sigma> f a b N w x - f x\<bar> < \<epsilon>"
    using sigmoidal_approximation_all_weights[OF sigmoidal_function bounded_sigmoidal a_lt_b
      contin_f eps_pos] by blast
  have "\<forall>x\<in>{a..b}. \<bar>G_network \<sigma> f a b N w0 x - f x\<bar> < \<epsilon>" using bd by simp
  then show ?thesis using N w0 unfolding G_network_def xs_def by blast
qed

(* Theorem 2.1: strict supremum formulation for arbitrary continuous targets. *)
theorem sigmoidal_uniform_approximation_sup:
  assumes sig: "sigmoidal \<sigma>" and bnd: "bounded_function \<sigma>"
    and ab: "a < b" and fc: "continuous_on {a..b} f" and e: "0 < e"
  shows "\<exists>N w. 0 < N \<and> 0 < w \<and>
    Sup ((\<lambda>x. \<bar>G_network \<sigma> f a b N w x-f x\<bar>) ` {a..b}) < e"
proof -
  have e2: "0 < e/2" using e by simp
  obtain N w where N: "0 < N" and w: "0 < w"
    and bd: "\<forall>x\<in>{a..b}. \<bar>G_network \<sigma> f a b N w x-f x\<bar> < e/2"
    using sigmoidal_approximation_theorem[OF sig bnd ab fc e2]
    unfolding G_network_def by blast
  have sup: "Sup ((\<lambda>x. \<bar>G_network \<sigma> f a b N w x-f x\<bar>) ` {a..b}) < e"
    by (rule strict_sup_from_half_bound) (use ab e bd in auto)
  show ?thesis by (intro exI[where x=N] exI[where x=w]) (use N w sup in simp)
qed

(* Theorem 2.1 with the remark that follows it: strict supremum for every slope beyond a threshold. *)
theorem sigmoidal_uniform_approximation_sup_all_weights:
  assumes sig: "sigmoidal \<sigma>" and bnd: "bounded_function \<sigma>"
    and ab: "a < b" and fc: "continuous_on {a..b} f" and e: "0 < e"
  shows "\<exists>N w0. 0 < N \<and> 0 < w0 \<and> (\<forall>w\<ge>w0.
    Sup ((\<lambda>x. \<bar>G_network \<sigma> f a b N w x-f x\<bar>) ` {a..b}) < e)"
proof -
  have e2: "0 < e/2" using e by simp
  obtain N w0 where N: "0 < N" and w0: "0 < w0"
    and bd: "\<forall>w\<ge>w0. \<forall>x\<in>{a..b}. \<bar>G_network \<sigma> f a b N w x-f x\<bar> < e/2"
    using sigmoidal_approximation_all_weights[OF sig bnd ab fc e2] by blast
  have "Sup ((\<lambda>x. \<bar>G_network \<sigma> f a b N w x-f x\<bar>) ` {a..b}) < e" if "w0 \<le> w" for w
    by (rule strict_sup_from_half_bound) (use ab e bd that in auto)
  then show ?thesis using N w0 by blast
qed

end
