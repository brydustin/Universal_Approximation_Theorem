section \<open>Simultaneous approximation of derivatives: Theorems 4.1 and 4.2\<close>

theory Simultaneous_Approximation
  imports Forward_Difference_Consistency
begin

text \<open>
  Theorems 4.1 and 4.2 of Costarelli and Spigler~\cite{CostarelliSpigler}.  The derivative
  network is a sum of the kind treated by \<open>step_sum_error_bound\<close>, with the forward
  differences as coefficients.  If these are within \<open>E\<close> of a Lipschitz function \<open>g\<close> at the
  nodes, the network is close to \<open>g\<close>.  For the derivative of order \<open>j\<close> and a constant of
  estimate (4.4) this is the bound printed in Theorem 4.2.  Theorem 4.1 follows because the
  bound has order \<open>1/N\<close> and the tolerance of the activation does not depend on \<open>j\<close>.
\<close>

subsection \<open>Derivatives of a function of class \<open>C\<^sup>k\<close>\<close>

(* Auxiliary: a derivative up to the order of smoothness is continuous. *)
lemma C_k_on_continuous_nth_deriv:
  assumes ck: "C_k_on k f U" and m: "m \<le> k"
  shows "continuous_on U ((deriv ^^ m) f)"
proof (cases m)
  case 0
  show ?thesis
  proof (cases "k = 0")
    case True
    then show ?thesis using ck 0 unfolding C_k_on_def by simp
  next
    case False
    then have "\<forall>n<k. (deriv ^^ n) f differentiable_on U" using ck unfolding C_k_on_def by simp
    moreover have "0 < k" using False by simp
    ultimately have "(deriv ^^ 0) f differentiable_on U" by blast
    then show ?thesis using 0 by (simp add: differentiable_imp_continuous_on)
  qed
next
  case (Suc n)
  then have "n < k" using m by simp
  then have "continuous_on U ((deriv ^^ Suc n) f)"
    using ck unfolding C_k_on_def by (auto split: if_splits)
  then show ?thesis unfolding Suc .
qed

(* Auxiliary: the derivatives are bounded on [a,b]. *)
lemma nth_deriv_bdd_above:
  assumes ck: "C_k_on k f U" and m: "m \<le> k" and sub: "{a..b} \<subseteq> U"
  shows "bdd_above ((\<lambda>t. \<bar>(deriv ^^ m) f t\<bar>) ` {a..b})"
proof -
  have c: "continuous_on {a..b} ((deriv ^^ m) f)"
    by (rule continuous_on_subset[OF C_k_on_continuous_nth_deriv[OF ck m] sub])
  have "compact ((\<lambda>t. \<bar>(deriv ^^ m) f t\<bar>) ` {a..b})"
    by (intro compact_continuous_image continuous_intros c) simp
  then show ?thesis by (intro bounded_imp_bdd_above compact_imp_bounded)
qed

(* Auxiliary: the supremum of a derivative over [a,b] bounds it there. *)
lemma nth_deriv_le_Sup:
  assumes ck: "C_k_on k f U" and m: "m \<le> k" and sub: "{a..b} \<subseteq> U" and t: "t \<in> {a..b}"
  shows "\<bar>(deriv ^^ m) f t\<bar> \<le> Sup ((\<lambda>s. \<bar>(deriv ^^ m) f s\<bar>) ` {a..b})"
  by (rule cSUP_upper[OF t nth_deriv_bdd_above[OF ck m sub]])

(* Auxiliary: that supremum is nonnegative. *)
lemma nth_deriv_Sup_nonneg:
  assumes ck: "C_k_on k f U" and m: "m \<le> k" and sub: "{a..b} \<subseteq> U" and ab: "a < b"
  shows "0 \<le> Sup ((\<lambda>s. \<bar>(deriv ^^ m) f s\<bar>) ` {a..b})"
proof -
  have "a \<in> {a..b}" using ab by simp
  from nth_deriv_le_Sup[OF ck m sub this] show ?thesis by linarith
qed

(* Auxiliary: smoothness of a positive order implies that of every smaller positive order. *)
lemma C_k_on_mono:
  assumes "C_k_on k f U" and "m \<le> k" and "m \<noteq> 0"
  shows "C_k_on m f U"
  using assms unfolding C_k_on_def by (auto split: if_splits)

(* The Lipschitz constant L_j of Theorem 4.2 is the supremum of the next derivative. *)
lemma nth_deriv_lipschitz_bound:
  fixes f :: "real \<Rightarrow> real"
  assumes ck: "C_k_on (Suc j) f U" and sub: "{a..b} \<subseteq> U"
    and x: "x \<in> {a..b}" and y: "y \<in> {a..b}"
  shows "\<bar>(deriv ^^ j) f x - (deriv ^^ j) f y\<bar>
           \<le> Sup ((\<lambda>t. \<bar>(deriv ^^ Suc j) f t\<bar>) ` {a..b}) * \<bar>x - y\<bar>"
proof -
  define L where "L = Sup ((\<lambda>t. \<bar>(deriv ^^ Suc j) f t\<bar>) ` {a..b})"
  have key: "\<bar>(deriv ^^ j) f u - (deriv ^^ j) f v\<bar> \<le> L * (v - u)"
    if u: "u \<in> {a..b}" and v: "v \<in> {a..b}" and uv: "u < v" for u v
  proof -
    have der: "DERIV ((deriv ^^ j) f) t :> (deriv ^^ Suc j) f t" if "u \<le> t" "t \<le> v" for t
    proof -
      have "t \<in> U" using that u v sub by auto
      then show ?thesis using Ck_on_derivative_chain[OF ck lessI] by simp
    qed
    obtain z where z: "u < z" "z < v"
      and zeq: "(deriv ^^ j) f v - (deriv ^^ j) f u = (v - u) * (deriv ^^ Suc j) f z"
      using MVT2[OF uv der] by blast
    have "z \<in> {a..b}" using z u v by auto
    then have zL: "\<bar>(deriv ^^ Suc j) f z\<bar> \<le> L"
      unfolding L_def by (rule nth_deriv_le_Sup[OF ck le_refl sub])
    have flip: "(deriv ^^ j) f u - (deriv ^^ j) f v = (u - v) * (deriv ^^ Suc j) f z"
      using zeq by (simp add: algebra_simps)
    have "\<bar>(deriv ^^ j) f u - (deriv ^^ j) f v\<bar> = \<bar>u - v\<bar> * \<bar>(deriv ^^ Suc j) f z\<bar>"
      unfolding flip by (rule abs_mult)
    also have "\<dots> = (v - u) * \<bar>(deriv ^^ Suc j) f z\<bar>" using uv by simp
    also have "\<dots> \<le> (v - u) * L" using zL uv by (intro mult_left_mono) auto
    finally show ?thesis by (simp add: mult.commute)
  qed
  consider "x < y" | "y < x" | "x = y" by linarith
  then show ?thesis
  proof cases
    case 1
    then show ?thesis using key[OF x y] unfolding L_def by simp
  next
    case 2
    then show ?thesis using key[OF y x] unfolding L_def by (simp add: abs_minus_commute)
  next
    case 3
    then show ?thesis by simp
  qed
qed

(* Estimate (4.4) at the nodes of the partition, with the constant j L_j. *)
lemma forward_diff_node_error:
  fixes f :: "real \<Rightarrow> real" and N j m :: nat
  assumes ab: "a < b" and N: "0 < N"
    and ck: "C_k_on (Suc j) f U" and sub: "{a..b} \<subseteq> U"
    and m: "m \<in> {1..N - j + 1}" and jN: "j \<le> N"
  shows "\<bar>forward_diff f (unif_part a b N) ((b - a) / real N) j m
            - (deriv ^^ j) f (unif_part a b N ! m)\<bar>
           \<le> real j * Sup ((\<lambda>t. \<bar>(deriv ^^ Suc j) f t\<bar>) ` {a..b}) * ((b - a) / real N)"
proof -
  define h where "h = (b - a) / real N"
  define xs where "xs = unif_part a b N"
  have hpos: "0 < h" by (rule h_pos[OF ab N h_def])
  have mj: "m + j \<le> N + 1" using m jN by auto
  have m1: "m \<in> {1..N+1}" and m2: "m + j \<in> {1..N+1}" using m jN by auto
  have "xs ! m \<in> {a..b}" "xs ! (m + j) \<in> {a..b}"
    using els_in_ab[OF ab N h_def xs_def] m1 m2 by blast+
  then have cell: "{xs ! m..xs ! (m + j)} \<subseteq> {a..b}" by auto
  have seg: "{xs ! m..xs ! (m + j)} \<subseteq> U" using cell sub by blast
  have openU: "open U" using ck unfolding C_k_on_def by simp
  have bnd: "\<bar>(deriv ^^ Suc j) f t\<bar> \<le> Sup ((\<lambda>s. \<bar>(deriv ^^ Suc j) f s\<bar>) ` {a..b})"
    if "xs ! m \<le> t" "t \<le> xs ! (m + j)" for t
    by (rule nth_deriv_le_Sup[OF ck le_refl sub]) (use that cell in auto)
  have "\<bar>forward_diff f xs h j m - (deriv ^^ j) f (xs ! m)\<bar>
      \<le> real j * Sup ((\<lambda>t. \<bar>(deriv ^^ Suc j) f t\<bar>) ` {a..b}) * h"
    by (rule forward_diff_consistency[OF h_def xs_def hpos mj openU ck seg bnd])
  then show ?thesis unfolding h_def xs_def .
qed

(* Auxiliary: the supremum of a bounded activation bounds it everywhere. *)
lemma sigma_abs_le_Sup:
  fixes \<sigma> :: "real \<Rightarrow> real"
  assumes "bounded_function \<sigma>"
  shows "\<bar>\<sigma> t\<bar> \<le> Sup ((\<lambda>s. \<bar>\<sigma> s\<bar>) ` UNIV)"
  using assms unfolding bounded_function_bdd_above by (intro cSUP_upper) auto

subsection \<open>The error bound for the derivative networks\<close>

(* Equation (4.3) as a sum over all nodes, with the coefficients continued by a constant. *)
lemma Gj_network_step_sum:
  fixes \<sigma> f :: "real \<Rightarrow> real" and xs :: "real list" and h :: real and N j :: nat
  assumes jN: "j \<le> N"
  defines "q \<equiv> \<lambda>k. forward_diff f xs h j (min k (N - j + 1))"
  shows "Gj_network \<sigma> f xs h N j w x
       = (\<Sum>k\<in>{2..N+1}. (q k - q (k - 1)) * \<sigma> (w * (x - xs ! k))) + q 1 * \<sigma> (w * (x - xs ! 0))"
proof -
  define F where "F k = (q k - q (k - 1)) * \<sigma> (w * (x - xs ! k))" for k
  have q1: "q 1 = forward_diff f xs h j 1" unfolding q_def by (simp add: min_def)
  have low: "F (k + 1) = (forward_diff f xs h j (k + 1) - forward_diff f xs h j k)
                           * \<sigma> (w * (x - xs ! (k + 1)))"
    if "k \<in> {1..N - j}" for k
  proof -
    have "min (k + 1) (N - j + 1) = k + 1" "min k (N - j + 1) = k" using that by auto
    then show ?thesis unfolding F_def q_def by simp
  qed
  have high: "F k = 0" if "k \<in> {N - j + 2..N + 1}" for k
  proof -
    have "min k (N - j + 1) = N - j + 1" "min (k - 1) (N - j + 1) = N - j + 1" using that by auto
    then show ?thesis unfolding F_def q_def by simp
  qed
  have split: "(\<Sum>k\<in>{2..N+1}. F k) = (\<Sum>k\<in>{2..N - j + 1}. F k) + (\<Sum>k\<in>{N - j + 2..N + 1}. F k)"
  proof -
    have "{2..N+1} = {2..N - j + 1} \<union> {N - j + 2..N + 1}" using jN by auto
    moreover have "{2..N - j + 1} \<inter> {N - j + 2..N + 1} = {}" by auto
    ultimately show ?thesis by (simp add: sum.union_disjoint)
  qed
  have hi0: "(\<Sum>k\<in>{N - j + 2..N + 1}. F k) = 0" by (rule sum.neutral) (use high in blast)
  have shift: "(\<Sum>k\<in>{2..N - j + 1}. F k) = (\<Sum>k\<in>{1..N - j}. F (k + 1))"
    using sum.shift_bounds_cl_nat_ivl[of F 1 1 "N - j"] by (simp only: one_add_one)
  have lowsum: "(\<Sum>k\<in>{1..N - j}. F (k + 1))
      = (\<Sum>k\<in>{1..N - j}. (forward_diff f xs h j (k + 1) - forward_diff f xs h j k)
                            * \<sigma> (w * (x - xs ! (k + 1))))"
    by (rule sum.cong[OF refl low])
  have "(\<Sum>k\<in>{2..N+1}. F k)
      = (\<Sum>k\<in>{1..N - j}. (forward_diff f xs h j (k + 1) - forward_diff f xs h j k)
                            * \<sigma> (w * (x - xs ! (k + 1))))"
    unfolding split hi0 shift lowsum by simp
  then show ?thesis unfolding Gj_network_def q1 F_def by simp
qed

(* The estimate of the proof of Theorem 4.2: forward differences within E of g at the nodes,
   and g Lipschitz. *)
lemma Gj_network_error_bound:
  fixes \<sigma> f g :: "real \<Rightarrow> real" and N j :: nat and a b w x \<tau> E L Ms :: real
  assumes ab: "a < b" and jN: "j < N"
    and sb: "\<And>t. \<bar>\<sigma> t\<bar> \<le> Ms"
    and sat: "saturated \<sigma> w ((b - a) / real N) \<tau>"
    and cons: "\<And>k. k \<in> {1..N - j + 1} \<Longrightarrow>
        \<bar>forward_diff f (unif_part a b N) ((b - a) / real N) j k - g (unif_part a b N ! k)\<bar> \<le> E"
    and L: "0 \<le> L"
    and lip: "\<And>u v. u \<in> {a..b} \<Longrightarrow> v \<in> {a..b} \<Longrightarrow> \<bar>g u - g v\<bar> \<le> L * \<bar>u - v\<bar>"
    and x: "x \<in> {a..b}"
  shows "\<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j w x - g x\<bar>
      \<le> \<tau> * (\<bar>forward_diff f (unif_part a b N) ((b - a) / real N) j 1\<bar>
              + real (N - 1) * (2 * E + L * ((b - a) / real N)))
        + 2 * Ms * (2 * E + L * ((b - a) / real N)) + E
        + L * (real (max 2 j) * ((b - a) / real N))"
proof -
  define h where "h = (b - a) / real N"
  define xs where "xs = unif_part a b N"
  note hx = h_def xs_def
  have N: "0 < N" using jN by simp
  have hpos: "0 < h" by (rule h_pos[OF ab N h_def])
  have adj: "xs ! k - xs ! (k - 1) = h" if "k \<in> {1..N+1}" for k
    using difference_of_adj_terms[OF hx] that by blast
  have mono: "xs ! m \<le> xs ! k" if "m \<in> {1..N+1}" "k \<in> {1..N+1}" "m \<le> k" for m k
    using list_increasing[OF ab N hx] that by blast
  have gap: "xs ! k - xs ! m = h * (real k - real m)"
    if "m \<in> {1..N+1}" "k \<in> {1..N+1}" "m \<le> k" for m k
    using difference_of_terms[OF hx] that by blast
  have inab: "xs ! k \<in> {a..b}" if "k \<in> {1..N+1}" for k
    using els_in_ab[OF ab N hx] that by blast
  define fd where "fd k = forward_diff f xs h j k" for k
  define n1 where "n1 = N - j + 1"
  define q where "q k = fd (min k n1)" for k
  have cons': "\<bar>fd k - g (xs ! k)\<bar> \<le> E" if "k \<in> {1..n1}" for k
    using cons[of k] that unfolding fd_def n1_def h_def xs_def by simp
  have E0: "0 \<le> E"
  proof -
    have "\<bar>fd 1 - g (xs ! 1)\<bar> \<le> E" by (rule cons') (simp add: n1_def)
    then show ?thesis by linarith
  qed
  define D where "D = 2 * E + L * h"
  have D0: "0 \<le> D" unfolding D_def using E0 L hpos by simp
  have Dq: "\<bar>q k - q (k - 1)\<bar> \<le> D" if k: "k \<in> {2..N+1}" for k
  proof (cases "k \<le> n1")
    case True
    have k1: "k \<in> {1..n1}" and k2: "k - 1 \<in> {1..n1}" using True k by auto
    have kin: "k \<in> {1..N+1}" and k1in: "k - 1 \<in> {1..N+1}" using k by auto
    have e1: "\<bar>fd k - g (xs ! k)\<bar> \<le> E" by (rule cons'[OF k1])
    have e2: "\<bar>fd (k - 1) - g (xs ! (k - 1))\<bar> \<le> E" by (rule cons'[OF k2])
    have "\<bar>g (xs ! k) - g (xs ! (k - 1))\<bar> \<le> L * \<bar>xs ! k - xs ! (k - 1)\<bar>"
      by (rule lip[OF inab[OF kin] inab[OF k1in]])
    also have "\<dots> = L * h" using adj[OF kin] hpos by simp
    finally have e3: "\<bar>g (xs ! k) - g (xs ! (k - 1))\<bar> \<le> L * h" .
    have "min k n1 = k" "min (k - 1) n1 = k - 1" using True by auto
    then have "q k = fd k" "q (k - 1) = fd (k - 1)" unfolding q_def by simp_all
    then show ?thesis unfolding D_def using e1 e2 e3 by linarith
  next
    case False
    then have "min k n1 = n1" "min (k - 1) n1 = n1" by auto
    then have "q k = q (k - 1)" unfolding q_def by simp
    then show ?thesis using D0 by simp
  qed
  obtain i where i: "i \<in> {1..N}" and xi: "x \<in> {xs ! i .. xs ! (i + 1)}"
    using exists_containing_interval[OF ab N hx x] by blast
  have xlo: "xs ! i \<le> x" and xhi: "x \<le> xs ! (i + 1)" using xi by auto
  define r where "r = (if i = 1 then 1 else i - 1)"
  define \<rho> where "\<rho> = min r n1"
  have r1: "1 \<le> r" and ri: "r \<le> i" and rgap: "i \<le> r + 1" using i unfolding r_def by auto
  have \<rho>1: "\<rho> \<in> {1..n1}" unfolding \<rho>_def n1_def using r1 by auto
  have \<rho>in: "\<rho> \<in> {1..N+1}" using \<rho>1 unfolding n1_def by auto
  have step: "\<bar>Gj_network \<sigma> f xs h N j w x - q r\<bar> \<le> \<tau> * (\<bar>q 1\<bar> + real (N - 1) * D) + 2 * Ms * D"
  proof -
    have "Gj_network \<sigma> f xs h N j w x
        = (\<Sum>k\<in>{2..N+1}. (q k - q (k - 1)) * \<sigma> (w * (x - xs ! k))) + q 1 * \<sigma> (w * (x - xs ! 0))"
      unfolding q_def fd_def n1_def by (rule Gj_network_step_sum) (use jN in simp)
    then show ?thesis
      using step_sum_error_bound[where q = q and D = D, OF ab N sb sat Dq i xi[unfolded xs_def]]
      unfolding xs_def r_def by simp
  qed
  have qr: "q r = fd \<rho>" unfolding q_def \<rho>_def ..
  have e4: "\<bar>fd \<rho> - g (xs ! \<rho>)\<bar> \<le> E" by (rule cons'[OF \<rho>1])
  have dist: "\<bar>xs ! \<rho> - x\<bar> \<le> real (max 2 j) * h"
  proof -
    have \<rho>i: "\<rho> \<le> i" using ri unfolding \<rho>_def by simp
    have iin: "i \<in> {1..N+1}" and i1in: "i + 1 \<in> {1..N+1}" using i by auto
    have lo: "xs ! \<rho> \<le> x" using mono[OF \<rho>in iin \<rho>i] xlo by linarith
    have le: "i + 1 \<le> \<rho> + max 2 j"
    proof (cases "r \<le> n1")
      case True
      then have "\<rho> = r" unfolding \<rho>_def by simp
      then show ?thesis using rgap by simp
    next
      case False
      then have "\<rho> = n1" unfolding \<rho>_def by simp
      moreover have "j \<le> max 2 j" by simp
      moreover have "i \<le> N" using i by simp
      ultimately show ?thesis using jN unfolding n1_def by linarith
    qed
    have "x - xs ! \<rho> \<le> xs ! (i + 1) - xs ! \<rho>" using xhi by simp
    also have "\<dots> = h * (real (i + 1) - real \<rho>)" by (rule gap[OF \<rho>in i1in]) (use \<rho>i in simp)
    also have "\<dots> \<le> h * real (max 2 j)"
    proof -
      have "real (i + 1) \<le> real (\<rho> + max 2 j)" using le by (simp only: of_nat_le_iff)
      then have "real (i + 1) - real \<rho> \<le> real (max 2 j)" by simp
      then show ?thesis using hpos by (intro mult_left_mono) auto
    qed
    finally show ?thesis using lo by (simp add: mult.commute)
  qed
  have e5: "\<bar>g (xs ! \<rho>) - g x\<bar> \<le> L * (real (max 2 j) * h)"
  proof -
    have "\<bar>g (xs ! \<rho>) - g x\<bar> \<le> L * \<bar>xs ! \<rho> - x\<bar>" by (rule lip[OF inab[OF \<rho>in] x])
    also have "\<dots> \<le> L * (real (max 2 j) * h)" using dist L by (intro mult_left_mono)
    finally show ?thesis .
  qed
  have "\<bar>Gj_network \<sigma> f xs h N j w x - g x\<bar>
      \<le> \<tau> * (\<bar>q 1\<bar> + real (N - 1) * D) + 2 * Ms * D + E + L * (real (max 2 j) * h)"
    using step e4 e5 unfolding qr by linarith
  moreover have "q 1 = fd 1" unfolding q_def n1_def by (simp add: min_def)
  ultimately show ?thesis unfolding D_def fd_def h_def xs_def by simp
qed

subsection \<open>Theorem 4.2\<close>

(* Theorem 4.2, pointwise, with the margin that makes the bound on the supremum strict. *)
lemma forward_diff_rate_pointwise:
  fixes \<sigma> f :: "real \<Rightarrow> real" and N j :: nat
  assumes bnd: "bounded_function \<sigma>" and ab: "a < b"
    and ck: "C_k_on (Suc j) f U" and sub: "{a..b} \<subseteq> U" and jN: "j < N"
    and cons: "\<And>k. k \<in> {1..N - j + 1} \<Longrightarrow>
        \<bar>forward_diff f (unif_part a b N) ((b - a) / real N) j k
           - (deriv ^^ j) f (unif_part a b N ! k)\<bar> \<le> C * ((b - a) / real N)"
    and sat: "saturated \<sigma> w ((b - a) / real N) (1 / real N)"
    and x: "x \<in> {a..b}"
  defines "L \<equiv> Sup ((\<lambda>t. \<bar>(deriv ^^ Suc j) f t\<bar>) ` {a..b})"
    and "M \<equiv> Sup ((\<lambda>t. \<bar>(deriv ^^ j) f t\<bar>) ` {a..b})"
    and "S \<equiv> Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV)"
  shows "\<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j w x - (deriv ^^ j) f x\<bar>
      \<le> (L * (b - a) * (2 * S + 1 + max 2 (real j)) + C * (b - a) * (4 * S + 3) + M
          - (C + L) * ((b - a) / real N)) / real N"
proof -
  define h where "h = (b - a) / real N"
  define xs where "xs = unif_part a b N"
  define g where "g = (deriv ^^ j) f"
  define mm where "mm = max 2 (real j)"
  have N: "0 < N" using jN by simp
  have hpos: "0 < h" by (rule h_pos[OF ab N h_def])
  have Nh: "b - a = real N * h" unfolding h_def using N by simp
  have L0: "0 \<le> L" unfolding L_def by (rule nth_deriv_Sup_nonneg[OF ck le_refl sub ab])
  have sb: "\<bar>\<sigma> t\<bar> \<le> S" for t unfolding S_def by (rule sigma_abs_le_Sup[OF bnd])
  have lip: "\<bar>g u - g v\<bar> \<le> L * \<bar>u - v\<bar>" if "u \<in> {a..b}" "v \<in> {a..b}" for u v
    unfolding g_def L_def by (rule nth_deriv_lipschitz_bound[OF ck sub that])
  have cons': "\<bar>forward_diff f (unif_part a b N) ((b - a) / real N) j k - g (unif_part a b N ! k)\<bar>
      \<le> C * ((b - a) / real N)" if "k \<in> {1..N - j + 1}" for k
    unfolding g_def by (rule cons[OF that])
  have x1: "xs ! 1 = a" by (rule first_element[OF h_def xs_def])
  have q1: "\<bar>forward_diff f xs h j 1\<bar> \<le> M + C * h"
  proof -
    have "\<bar>forward_diff f xs h j 1 - g (xs ! 1)\<bar> \<le> C * h"
      using cons'[of 1] unfolding xs_def h_def by simp
    moreover have "\<bar>g (xs ! 1)\<bar> \<le> M" unfolding x1 g_def M_def
      by (rule nth_deriv_le_Sup[OF ck _ sub]) (use ab in auto)
    ultimately show ?thesis by linarith
  qed
  note main = Gj_network_error_bound[OF ab jN sb sat cons' L0 lip x, folded h_def xs_def]
  have "\<bar>Gj_network \<sigma> f xs h N j w x - g x\<bar>
      \<le> 1 / real N * (M + C * h + real (N - 1) * (2 * (C * h) + L * h))
        + 2 * S * (2 * (C * h) + L * h) + C * h + L * (real (max 2 j) * h)"
  proof -
    have "1 / real N * (\<bar>forward_diff f xs h j 1\<bar> + real (N - 1) * (2 * (C * h) + L * h))
        \<le> 1 / real N * (M + C * h + real (N - 1) * (2 * (C * h) + L * h))"
      using q1 N by (intro mult_left_mono) auto
    then show ?thesis using main by linarith
  qed
  also have "\<dots> = (L * (b - a) * (2 * S + 1 + mm) + C * (b - a) * (4 * S + 3) + M
                     - (C + L) * h) / real N"
  proof -
    have rN: "real (N - 1) = real N - 1" using N by (simp add: of_nat_diff)
    have mx: "real (max 2 j) = mm" unfolding mm_def by simp
    show ?thesis unfolding rN mx Nh using N by (simp add: field_simps)
  qed
  finally show ?thesis unfolding g_def h_def xs_def mm_def .
qed

(* Theorem 4.2 for every slope whose tolerance at distance h is 1/N. *)
theorem forward_diff_rate_saturated:
  fixes \<sigma> f :: "real \<Rightarrow> real" and N j :: nat
  assumes bnd: "bounded_function \<sigma>" and ab: "a < b"
    and ck: "C_k_on (Suc j) f U" and sub: "{a..b} \<subseteq> U" and jN: "j < N"
    and C: "0 < C"
    and cons: "\<And>k. k \<in> {1..N - j + 1} \<Longrightarrow>
        \<bar>forward_diff f (unif_part a b N) ((b - a) / real N) j k
           - (deriv ^^ j) f (unif_part a b N ! k)\<bar> \<le> C * ((b - a) / real N)"
    and sat: "saturated \<sigma> w ((b - a) / real N) (1 / real N)"
  defines "L \<equiv> Sup ((\<lambda>t. \<bar>(deriv ^^ Suc j) f t\<bar>) ` {a..b})"
    and "M \<equiv> Sup ((\<lambda>t. \<bar>(deriv ^^ j) f t\<bar>) ` {a..b})"
    and "S \<equiv> Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV)"
  shows "Sup ((\<lambda>x. \<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j w x
                     - (deriv ^^ j) f x\<bar>) ` {a..b})
      < (L * (b - a) * (2 * S + 1 + max 2 (real j)) + C * (b - a) * (4 * S + 3) + M) / real N"
proof -
  let ?P = "L * (b - a) * (2 * S + 1 + max 2 (real j)) + C * (b - a) * (4 * S + 3) + M"
  have N: "0 < N" using jN by simp
  have hpos: "0 < (b - a) / real N" using ab N by simp
  have L0: "0 \<le> L" unfolding L_def by (rule nth_deriv_Sup_nonneg[OF ck le_refl sub ab])
  have marg: "0 < (C + L) * ((b - a) / real N)" using C L0 hpos by (intro mult_pos_pos) auto
  have pt: "\<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j w x - (deriv ^^ j) f x\<bar>
      \<le> (?P - (C + L) * ((b - a) / real N)) / real N" if "x \<in> {a..b}" for x
    unfolding L_def M_def S_def
    by (rule forward_diff_rate_pointwise[OF bnd ab ck sub jN cons sat that])
  have "Sup ((\<lambda>x. \<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j w x
                     - (deriv ^^ j) f x\<bar>) ` {a..b})
      \<le> (?P - (C + L) * ((b - a) / real N)) / real N"
    by (rule cSup_least) (use ab in simp, use pt in fastforce)
  also have "\<dots> < ?P / real N" using marg N by (intro divide_strict_right_mono) auto
  finally show ?thesis .
qed

(* Theorem 4.2 of the source, for every positive constant C that satisfies estimate (4.4). *)
theorem forward_diff_paper_rate:
  fixes \<sigma> f :: "real \<Rightarrow> real" and N j :: nat
  assumes sig: "sigmoidal \<sigma>" and bnd: "bounded_function \<sigma>" and ab: "a < b"
    and ck: "C_k_on (Suc j) f U" and sub: "{a..b} \<subseteq> U" and jN: "j < N"
    and C: "0 < C"
    and cons: "\<And>k. k \<in> {1..N - j + 1} \<Longrightarrow>
        \<bar>forward_diff f (unif_part a b N) ((b - a) / real N) j k
           - (deriv ^^ j) f (unif_part a b N ! k)\<bar> \<le> C * ((b - a) / real N)"
  defines "L \<equiv> Sup ((\<lambda>t. \<bar>(deriv ^^ Suc j) f t\<bar>) ` {a..b})"
    and "M \<equiv> Sup ((\<lambda>t. \<bar>(deriv ^^ j) f t\<bar>) ` {a..b})"
    and "S \<equiv> Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV)"
  shows "\<exists>w0>0. \<forall>w\<ge>w0.
    Sup ((\<lambda>x. \<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j w x
                 - (deriv ^^ j) f x\<bar>) ` {a..b})
      < (L * (b - a) * (2 * S + 1 + max 2 (real j)) + C * (b - a) * (4 * S + 3) + M) / real N"
proof -
  have N: "0 < N" using jN by simp
  have hpos: "0 < (b - a) / real N" using ab N by simp
  have tol: "0 < 1 / real N" using N by simp
  obtain w0 where w0: "0 < w0"
    and sat: "\<forall>w\<ge>w0. saturated \<sigma> w ((b - a) / real N) (1 / real N)"
    using sigmoidal_saturated[OF sig tol hpos] by blast
  show ?thesis unfolding L_def M_def S_def
    using forward_diff_rate_saturated[OF bnd ab ck sub jN C cons] w0 sat by blast
qed

(* Theorem 4.2 for all orders up to n: one constant, independent of N and of the slope. *)
lemma derivative_networks_rate:
  fixes \<sigma> f :: "real \<Rightarrow> real"
  assumes bnd: "bounded_function \<sigma>" and ab: "a < b"
    and ck: "C_k_on (Suc n) f U" and sub: "{a..b} \<subseteq> U"
  shows "\<exists>K>0. \<forall>N w j x. saturated \<sigma> w ((b - a) / real N) (1 / real N) \<longrightarrow> j \<in> {1..n}
           \<longrightarrow> j < N \<longrightarrow> x \<in> {a..b}
           \<longrightarrow> \<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j w x
                  - (deriv ^^ j) f x\<bar> \<le> K / real N"
proof -
  define S where "S = Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV)"
  define L where "L j = Sup ((\<lambda>t. \<bar>(deriv ^^ Suc j) f t\<bar>) ` {a..b})" for j
  define M where "M j = Sup ((\<lambda>t. \<bar>(deriv ^^ j) f t\<bar>) ` {a..b})" for j
  define P where "P j = L j * (b - a) * (2 * S + 1 + max 2 (real j))
      + (real j * L j + 1) * (b - a) * (4 * S + 3) + M j" for j
  define K where "K = (\<Sum>j\<in>{1..n}. P j) + 1"
  have S0: "0 \<le> S" using sigma_abs_le_Sup[OF bnd, of 0] unfolding S_def by linarith
  have ckj: "C_k_on (Suc j) f U" if "j \<in> {1..n}" for j
    by (rule C_k_on_mono[OF ck]) (use that in auto)
  have L0: "0 \<le> L j" if "j \<in> {1..n}" for j
    unfolding L_def by (rule nth_deriv_Sup_nonneg[OF ckj[OF that] le_refl sub ab])
  have M0: "0 \<le> M j" if "j \<in> {1..n}" for j
    unfolding M_def by (rule nth_deriv_Sup_nonneg[OF ckj[OF that] _ sub ab]) simp
  have P0: "0 \<le> P j" if "j \<in> {1..n}" for j
    unfolding P_def using L0[OF that] M0[OF that] S0 ab
    by (intro add_nonneg_nonneg mult_nonneg_nonneg) auto
  have PK: "P j \<le> K" if "j \<in> {1..n}" for j
  proof -
    have "P j \<le> (\<Sum>j\<in>{1..n}. P j)" by (rule member_le_sum[OF that]) (use P0 in auto)
    then show ?thesis unfolding K_def by simp
  qed
  have K0: "0 < K"
  proof -
    have "0 \<le> (\<Sum>j\<in>{1..n}. P j)" by (rule sum_nonneg) (use P0 in blast)
    then show ?thesis unfolding K_def by linarith
  qed
  have "\<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j w x - (deriv ^^ j) f x\<bar>
      \<le> K / real N"
    if sat: "saturated \<sigma> w ((b - a) / real N) (1 / real N)" and j: "j \<in> {1..n}"
      and jN: "j < N" and x: "x \<in> {a..b}" for N w j x
  proof -
    have N: "0 < N" using jN by simp
    have hpos: "0 < (b - a) / real N" using ab N by simp
    have cons: "\<bar>forward_diff f (unif_part a b N) ((b - a) / real N) j k
          - (deriv ^^ j) f (unif_part a b N ! k)\<bar> \<le> (real j * L j + 1) * ((b - a) / real N)"
      if k: "k \<in> {1..N - j + 1}" for k
    proof -
      have "\<bar>forward_diff f (unif_part a b N) ((b - a) / real N) j k
          - (deriv ^^ j) f (unif_part a b N ! k)\<bar> \<le> real j * L j * ((b - a) / real N)"
        unfolding L_def by (rule forward_diff_node_error[OF ab N ckj[OF j] sub k]) (use jN in simp)
      also have "\<dots> \<le> (real j * L j + 1) * ((b - a) / real N)"
        using hpos by (intro mult_right_mono) auto
      finally show ?thesis .
    qed
    have "\<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j w x - (deriv ^^ j) f x\<bar>
        \<le> (P j - (real j * L j + 1 + L j) * ((b - a) / real N)) / real N"
      using forward_diff_rate_pointwise[OF bnd ab ckj[OF j] sub jN cons sat x]
      unfolding P_def L_def M_def S_def .
    also have "\<dots> \<le> P j / real N"
    proof -
      have "0 \<le> (real j * L j + 1 + L j) * ((b - a) / real N)"
        using L0[OF j] hpos by (intro mult_nonneg_nonneg add_nonneg_nonneg) auto
      then show ?thesis by (intro divide_right_mono) auto
    qed
    also have "\<dots> \<le> K / real N" using PK[OF j] by (intro divide_right_mono) auto
    finally show ?thesis .
  qed
  then show ?thesis using K0 by blast
qed

subsection \<open>Theorem 4.1\<close>

(* Theorem 4.1: pointwise form. *)
theorem forward_diff_simultaneous_approximation:
  fixes \<sigma> f :: "real \<Rightarrow> real"
  assumes sig: "sigmoidal \<sigma>" and bnd: "bounded_function \<sigma>" and ab: "a < b"
    and ck: "C_k_on (Suc n) f U" and sub: "{a..b} \<subseteq> U" and e: "0 < \<epsilon>"
  shows "\<exists>N w. n + 3 < N \<and> 0 < w \<and>
           (\<forall>j\<in>{1..n}. \<forall>x\<in>{a..b}.
              \<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j w x
                 - (deriv ^^ j) f x\<bar> < \<epsilon>)"
proof -
  obtain K where K: "0 < K"
    and rate: "\<And>N w j x. saturated \<sigma> w ((b - a) / real N) (1 / real N) \<Longrightarrow> j \<in> {1..n}
        \<Longrightarrow> j < N \<Longrightarrow> x \<in> {a..b}
        \<Longrightarrow> \<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j w x
              - (deriv ^^ j) f x\<bar> \<le> K / real N"
    using derivative_networks_rate[OF bnd ab ck sub] by blast
  obtain N :: nat where Nbig: "max (real (n + 3)) (K / \<epsilon>) < real N"
    using reals_Archimedean2 by blast
  have N3: "n + 3 < N" and NK: "K / \<epsilon> < real N" using Nbig by auto
  have N0: "0 < N" using N3 by simp
  have KN: "K / real N < \<epsilon>" using NK e N0 by (simp add: field_simps)
  have hpos: "0 < (b - a) / real N" using ab N0 by simp
  have tol: "0 < 1 / real N" using N0 by simp
  obtain w0 where w0: "0 < w0"
    and sat: "\<forall>w\<ge>w0. saturated \<sigma> w ((b - a) / real N) (1 / real N)"
    using sigmoidal_saturated[OF sig tol hpos] by blast
  have s0: "saturated \<sigma> w0 ((b - a) / real N) (1 / real N)" using sat by simp
  have "\<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j w0 x - (deriv ^^ j) f x\<bar> < \<epsilon>"
    if j: "j \<in> {1..n}" and x: "x \<in> {a..b}" for j x
  proof -
    have jN: "j < N" using j N3 by simp
    show ?thesis using rate[OF s0 j jN x] KN by linarith
  qed
  then show ?thesis using N3 w0 by blast
qed

(* Theorem 4.1 of the source: strict bounds on the suprema. *)
theorem forward_diff_simultaneous_approximation_sup:
  fixes \<sigma> f :: "real \<Rightarrow> real"
  assumes sig: "sigmoidal \<sigma>" and bnd: "bounded_function \<sigma>" and ab: "a < b"
    and ck: "C_k_on (Suc n) f U" and sub: "{a..b} \<subseteq> U" and e: "0 < e"
  shows "\<exists>N w. n + 3 < N \<and> 0 < w \<and>
    (\<forall>j\<in>{1..n}. Sup ((\<lambda>x. \<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j w x
                             - (deriv ^^ j) f x\<bar>) ` {a..b}) < e)"
proof -
  have e2: "0 < e / 2" using e by simp
  obtain N w where N: "n + 3 < N" and w: "0 < w"
    and bd: "\<forall>j\<in>{1..n}. \<forall>x\<in>{a..b}.
      \<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j w x - (deriv ^^ j) f x\<bar> < e / 2"
    using forward_diff_simultaneous_approximation[OF sig bnd ab ck sub e2] by blast
  have "Sup ((\<lambda>x. \<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j w x
                    - (deriv ^^ j) f x\<bar>) ` {a..b}) < e" if "j \<in> {1..n}" for j
    by (rule strict_sup_from_half_bound) (use ab e bd that in auto)
  then show ?thesis using N w by blast
qed

subsection \<open>Prescribed slopes\<close>

(* Corollaries 6.1 and 6.2, shared proof: slopes W N with tolerance 1/N, one N, all orders. *)
theorem joint_approximation_prescribed_weights:
  fixes \<sigma> f :: "real \<Rightarrow> real" and W :: "nat \<Rightarrow> real"
  assumes bnd: "bounded_function \<sigma>" and ab: "a < b"
    and ck: "C_k_on (Suc n) f U" and sub: "{a..b} \<subseteq> U" and e: "0 < e"
    and Wpos: "\<And>N. 3 < N \<Longrightarrow> 0 < W N"
    and Wsat: "\<And>N. 3 < N \<Longrightarrow> saturated \<sigma> (W N) ((b - a) / real N) (1 / real N)"
  shows "\<exists>N. n + 3 < N \<and> 0 < W N \<and>
    Sup ((\<lambda>x. \<bar>G_network \<sigma> f a b N (W N) x - f x\<bar>) ` {a..b}) < e \<and>
    (\<forall>j\<in>{1..n}. Sup ((\<lambda>x. \<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N)
        N j (W N) x - (deriv ^^ j) f x\<bar>) ` {a..b}) < e)"
proof -
  define S where "S = Sup ((\<lambda>t. \<bar>\<sigma> t\<bar>) ` UNIV)"
  have sb: "\<bar>\<sigma> t\<bar> \<le> S" for t unfolding S_def by (rule sigma_abs_le_Sup[OF bnd])
  have S0: "0 \<le> S" using sb[of 0] by linarith
  have ck1: "C_k_on (Suc 0) f U" by (rule C_k_on_mono[OF ck]) simp_all
  define L0 where "L0 = Sup ((\<lambda>t. \<bar>(deriv ^^ Suc 0) f t\<bar>) ` {a..b})"
  have L0: "0 \<le> L0" unfolding L0_def by (rule nth_deriv_Sup_nonneg[OF ck1 le_refl sub ab])
  have lip: "\<bar>f u - f v\<bar> \<le> L0 * \<bar>u - v\<bar>" if "u \<in> {a..b}" "v \<in> {a..b}" for u v
    using nth_deriv_lipschitz_bound[OF ck1 sub that] unfolding L0_def by simp
  define K0 where "K0 = \<bar>f a\<bar> + L0 * (b - a) + 2 * (1 + S) * L0 * (b - a)"
  have val: "\<bar>G_network \<sigma> f a b N (W N) x - f x\<bar> \<le> K0 / real N"
    if N3: "3 < N" and x: "x \<in> {a..b}" for N x
  proof -
    have N0: "0 < N" using N3 by simp
    have "\<bar>G_network \<sigma> f a b N (W N) x - f x\<bar>
        \<le> 1 / real N * (\<bar>f a\<bar> + L0 * (b - a)) + 2 * (1 + S) * L0 * (b - a) / real N"
      by (rule G_network_lipschitz_error[OF ab N0 sb Wsat[OF N3] L0 lip x])
    also have "\<dots> = K0 / real N" unfolding K0_def by (simp add: add_divide_distrib)
    finally show ?thesis .
  qed
  obtain K where K: "0 < K"
    and rate: "\<And>N w j x. saturated \<sigma> w ((b - a) / real N) (1 / real N) \<Longrightarrow> j \<in> {1..n}
        \<Longrightarrow> j < N \<Longrightarrow> x \<in> {a..b}
        \<Longrightarrow> \<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j w x
              - (deriv ^^ j) f x\<bar> \<le> K / real N"
    using derivative_networks_rate[OF bnd ab ck sub] by blast
  obtain N :: nat where Nbig: "max (real (n + 3)) (max (2 * K0 / e) (2 * K / e)) < real N"
    using reals_Archimedean2 by blast
  have N3: "n + 3 < N" and NK0: "2 * K0 / e < real N" and NK: "2 * K / e < real N"
    using Nbig by auto
  have N3': "3 < N" and N0: "0 < N" using N3 by auto
  have K0N: "K0 / real N < e / 2" using NK0 e N0 by (simp add: field_simps)
  have KN: "K / real N < e / 2" using NK e N0 by (simp add: field_simps)
  have v: "Sup ((\<lambda>x. \<bar>G_network \<sigma> f a b N (W N) x - f x\<bar>) ` {a..b}) < e"
  proof (rule strict_sup_from_half_bound)
    show "{a..b} \<noteq> {}" using ab by simp
    show "0 < e" by (rule e)
    show "\<bar>G_network \<sigma> f a b N (W N) x - f x\<bar> < e / 2" if "x \<in> {a..b}" for x
      using val[OF N3' that] K0N by linarith
  qed
  have d: "Sup ((\<lambda>x. \<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j (W N) x
                       - (deriv ^^ j) f x\<bar>) ` {a..b}) < e" if j: "j \<in> {1..n}" for j
  proof (rule strict_sup_from_half_bound)
    have jN: "j < N" using j N3 by simp
    show "{a..b} \<noteq> {}" using ab by simp
    show "0 < e" by (rule e)
    show "\<bar>Gj_network \<sigma> f (unif_part a b N) ((b - a) / real N) N j (W N) x
            - (deriv ^^ j) f x\<bar> < e / 2" if "x \<in> {a..b}" for x
      using rate[OF Wsat[OF N3'] j jN that] KN by linarith
  qed
  show ?thesis using N3 Wpos[OF N3'] v d by blast
qed

end
