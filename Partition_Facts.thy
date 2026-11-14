section \<open>The uniform partition\<close>

theory Partition_Facts
  imports "HOL-Analysis.Analysis"
begin

text \<open>
  The nodes of the networks and the partition arithmetic used in the proofs of Theorems 2.1,
  4.1, and 5.1.  It depends only on \<open>a\<close>, \<open>b\<close>, and \<open>N\<close>.  Each lemma takes these (and, where
  needed, \<open>h\<close> and \<open>xs\<close>) as explicit parameters with explicit hypotheses.
\<close>

(* Theorem 2.1: uniform nodes, with the paper index shifted by one. *)
definition unif_part :: "real \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> real list" where
  "unif_part a b N =
     map (\<lambda>k. a + (real k -1 ) * ((b - a) / real N )) [0..<N+2]"

(* For example, unif_part 0 1 4 = [-0.25, 0, 0.25, 0.5, 0.75, 1] :: real list.
   Index 0 holds the exterior node x\<^sub>-\<^sub>1, so paper index k is list index k+1. *)

(* Auxiliary for equation (2.2): the endpoint list includes the exterior node. *)
lemma length_unif_part [simp]: "length (unif_part a b N) = N+2"
  unfolding unif_part_def by simp

(* Auxiliary partition fact for Theorems 2.1, 4.1 and 5.1; not separately numbered. *)
lemma h_pos:
  fixes a b :: real and N :: nat and h :: real
  assumes a_lt_b: "a < b" and N_pos: "N > 0" and h_def: "h = (b - a) / N"
  shows "h > 0"
  unfolding h_def using a_lt_b N_pos by simp

(* Auxiliary partition fact for Theorems 2.1, 4.1 and 5.1; not separately numbered. *)
lemma xs_els:
  fixes a b :: real and N :: nat and h :: real and xs :: "real list"
  assumes h_def: "h = (b - a) / N" and xs_def: "xs = unif_part a b N"
  shows "\<And>k. k \<in> {0..N+1} \<longrightarrow> xs ! k = a + (real k - 1) * h"
proof (clarify)
  fix k assume "k \<in> {0..N+1}"
  then have "k < N + 2 - 0" by simp
  then have "map (\<lambda>k. a + (real k - 1) * ((b - a) / real N)) [0..<N+2] ! k
      = a + (real (0 + k) - 1) * ((b - a) / real N)"
    by (rule nth_map_upt)
  then show "xs ! k = a + (real k - 1) * h"
    unfolding xs_def h_def unif_part_def by (simp only: add_0)
qed

(* Auxiliary partition fact for Theorems 2.1, 4.1 and 5.1; not separately numbered. *)
lemma zeroth_element:
  fixes a b :: real and N :: nat and h :: real and xs :: "real list"
  assumes h_def: "h = (b - a) / N" and xs_def: "xs = unif_part a b N"
  shows "xs ! 0 = a - h"
  using xs_els[OF h_def xs_def] by simp

(* Auxiliary partition fact for Theorems 2.1, 4.1 and 5.1; not separately numbered. *)
lemma first_element:
  fixes a b :: real and N :: nat and h :: real and xs :: "real list"
  assumes h_def: "h = (b - a) / N" and xs_def: "xs = unif_part a b N"
  shows "xs ! 1 = a"
  using xs_els[OF h_def xs_def] by simp

(* Auxiliary partition fact for Theorems 2.1, 4.1 and 5.1; not separately numbered. *)
lemma last_element:
  fixes a b :: real and N :: nat and h :: real and xs :: "real list"
  assumes N_pos: "N > 0" and h_def: "h = (b - a) / N" and xs_def: "xs = unif_part a b N"
  shows "xs ! (N + 1) = b"
proof -
  have "xs ! (N + 1) = a + N * h"
    using xs_els[OF h_def xs_def] by force
  then show ?thesis
    by (simp add: h_def N_pos)
qed

(* Auxiliary partition fact for Theorems 2.1, 4.1 and 5.1; not separately numbered. *)
lemma difference_of_terms:
  fixes a b :: real and N :: nat and h :: real and xs :: "real list"
  assumes h_def: "h = (b - a) / N" and xs_def: "xs = unif_part a b N"
  shows "\<And>j k. j \<in> {1..N+1} \<and> k \<in> {1..N+1} \<and> j \<le> k \<longrightarrow> xs ! k - xs ! j = h * (real k - j)"
proof (clarify)
  fix j k assume "j \<in> {1..N+1}" "k \<in> {1..N+1}" "j \<le> k"
  then have "xs ! j = a + (real j - 1) * h" "xs ! k = a + (real k - 1) * h"
    using xs_els[OF h_def xs_def] by auto
  then show "xs ! k - xs ! j = h * (real k - real j)" by (simp add: algebra_simps)
qed

(* Auxiliary partition fact for Theorems 2.1, 4.1 and 5.1; not separately numbered. *)
lemma list_increasing:
  fixes a b :: real and N :: nat and h :: real and xs :: "real list"
  assumes a_lt_b: "a < b" and N_pos: "N > 0" and h_def: "h = (b - a) / N" and xs_def: "xs = unif_part a b N"
  shows "\<And>j k. j \<in> {1..N+1} \<and> k \<in> {1..N+1} \<and> j \<le> k \<longrightarrow> xs ! j \<le> xs ! k"
proof (clarify)
  fix j k assume jk: "j \<in> {1..N+1}" "k \<in> {1..N+1}" "j \<le> k"
  then have "xs ! k - xs ! j = h * (real k - real j)"
    using difference_of_terms[OF h_def xs_def] by blast
  moreover have "0 \<le> h * (real k - real j)"
    using h_pos[OF a_lt_b N_pos h_def] jk(3) by simp
  ultimately show "xs ! j \<le> xs ! k" by linarith
qed

(* Auxiliary partition fact for Theorems 2.1, 4.1 and 5.1; not separately numbered. *)
lemma els_in_ab:
  fixes a b :: real and N :: nat and h :: real and xs :: "real list"
  assumes a_lt_b: "a < b" and N_pos: "N > 0" and h_def: "h = (b - a) / N" and xs_def: "xs = unif_part a b N"
  shows "\<And>k. k \<in> {1..N+1} \<longrightarrow> xs ! k \<in> {a..b}"
  using first_element[OF h_def xs_def] last_element[OF N_pos h_def xs_def]
        list_increasing[OF a_lt_b N_pos h_def xs_def]
  by force

text \<open>Every cell of the partition has exactly width \<open>h\<close>.\<close>
(* Auxiliary partition fact for Theorems 2.1, 4.1 and 5.1; not separately numbered. *)
lemma difference_of_adj_terms:
  fixes a b :: real and N :: nat and h :: real and xs :: "real list"
  assumes h_def: "h = (b - a) / N" and xs_def: "xs = unif_part a b N"
  shows "\<And>k. k \<in> {1..N+1} \<longrightarrow> xs ! k - xs ! (k - 1) = h"
proof -
  fix k :: nat
  have "k = 1 \<longrightarrow> k \<in> {1..N + 1} \<longrightarrow> xs ! k - xs ! (k - 1) = h"
    using first_element[OF h_def xs_def] zeroth_element[OF h_def xs_def] by auto
  then show "k \<in> {1..N + 1} \<longrightarrow> xs ! k - xs ! (k - 1) = h"
    using difference_of_terms[OF h_def xs_def] le_diff_conv by fastforce
qed

text \<open>
  The interval-covering fact used to open the case split in the proof of Theorem 2.1: every
  \<open>x \<in> [a,b]\<close> lies in exactly one of the \<open>N\<close> cells \<open>[x_i,x_{i+1}]\<close>.
\<close>
(* Auxiliary partition fact for Theorems 2.1, 4.1 and 5.1; not separately numbered. *)
lemma exists_containing_interval:
  fixes a b :: real and N :: nat and h :: real and xs :: "real list"
  assumes a_lt_b: "a < b" and N_pos: "N > 0" and h_def: "h = (b - a) / N" and xs_def: "xs = unif_part a b N"
  assumes x_in_ab: "x \<in> {a..b}"
  shows "\<exists>i. i \<in> {1..N} \<and> x \<in> {xs ! i .. xs ! (i + 1)}"
proof -
  have hpos: "0 < h" by (rule h_pos[OF a_lt_b N_pos h_def])
  have els: "xs ! k = a + (real k - 1) * h" if "k \<le> N + 1" for k
    using xs_els[OF h_def xs_def] that by simp
  have Nh: "real N * h = b - a" unfolding h_def using N_pos by simp
  define m where "m = nat \<lfloor>(x - a) / h\<rfloor>"
  have q0: "0 \<le> (x - a) / h" using x_in_ab hpos by simp
  have mreal: "real m = of_int \<lfloor>(x - a) / h\<rfloor>" unfolding m_def using q0 by simp
  have mlo: "real m * h \<le> x - a"
  proof -
    have "real m \<le> (x - a) / h" unfolding mreal by (rule of_int_floor_le)
    then show ?thesis using hpos by (simp add: pos_le_divide_eq)
  qed
  have mhi: "x - a < (real m + 1) * h"
  proof -
    have "(x - a) / h < real m + 1" unfolding mreal by (rule real_of_int_floor_add_one_gt)
    then show ?thesis using hpos by (simp add: pos_divide_less_eq)
  qed
  define i where "i = min N (m + 1)"
  have i: "i \<in> {1..N}" unfolding i_def using N_pos by auto
  have lo: "xs ! i \<le> x"
  proof -
    have "real i - 1 \<le> real m" unfolding i_def by simp
    then have "(real i - 1) * h \<le> real m * h" using hpos by (intro mult_right_mono) auto
    then have "a + (real i - 1) * h \<le> x" using mlo by linarith
    then show ?thesis using els[of i] i by simp
  qed
  have hi: "x \<le> xs ! (i + 1)"
  proof (cases "m + 1 \<le> N")
    case True
    then have "i = m + 1" unfolding i_def by simp
    then have "xs ! (i + 1) = a + (real m + 1) * h" using els[of "i + 1"] True by simp
    then show ?thesis using mhi by linarith
  next
    case False
    then have "i = N" unfolding i_def by simp
    then have "xs ! (i + 1) = a + real N * h" using els[of "N + 1"] by simp
    then show ?thesis using x_in_ab unfolding Nh by simp
  qed
  show ?thesis using i lo hi by auto
qed

text \<open>
  \<open>exists_containing_interval\<close>'s closed cells \<open>[x_i,x_{i+1}]\<close> deliberately let a point on a
  shared boundary belong to two adjacent cells at once -- harmless for existence, but Theorem
  5.1's own \<open>H_1\<close> argument (\<^file>\<open>Multivariate_Approximation.thy\<close>) needs the OPPOSITE property:
  a UNIQUE cell per point, exactly matching the paper's own \<open>\<chi>_{ij}\<close> convention, \<open>x\<in>(x_{i-1},x_i]\<close>
  for \<open>i\<ge>2\<close> (half-open, right-closed) but \<open>x\<in>[x_0,x_1]\<close> for \<open>i=1\<close> (closed, no cell \<open>0\<close> to
  conflict with). \<open>in_cell\<close> is this convention, shifted to this project's own unshifted
  \<open>k\<close>-indexing (cell \<open>m\<close> is \<open>(xs!m,xs!(m+1)]\<close> for \<open>m>1\<close>, \<open>[xs!1,xs!2]\<close> for \<open>m=1\<close>).
\<close>
definition in_cell :: "real list \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> bool" where
  "in_cell xs m x \<longleftrightarrow> (if m = 1 then x \<in> {xs ! 1 .. xs ! 2} else x \<in> {xs ! m <.. xs ! (m + 1)})"

(* Auxiliary partition fact for Theorems 2.1, 4.1 and 5.1; not separately numbered. *)
lemma in_cell_upper: "in_cell xs m x \<Longrightarrow> x \<le> xs ! (m + 1)"
  unfolding in_cell_def by (auto split: if_splits simp: eval_nat_numeral)

(* Auxiliary partition fact for Theorems 2.1, 4.1 and 5.1; not separately numbered. *)
lemma in_cell_lower: "in_cell xs m x \<Longrightarrow> xs ! m \<le> x"
  unfolding in_cell_def by (auto split: if_splits simp: eval_nat_numeral)

(* Auxiliary partition fact for Theorems 2.1, 4.1 and 5.1; not separately numbered. *)
lemma in_cell_lower_strict: "m > 1 \<Longrightarrow> in_cell xs m x \<Longrightarrow> xs ! m < x"
  unfolding in_cell_def by auto

text \<open>Uniqueness: a point lies in at most one \<open>in_cell\<close> cell.\<close>
(* Auxiliary partition fact for Theorems 2.1, 4.1 and 5.1; not separately numbered. *)
lemma in_cell_unique:
  fixes a b :: real and N :: nat and h :: real and xs :: "real list"
  assumes a_lt_b: "a < b" and N_pos: "N > 0" and h_def: "h = (b - a) / N" and xs_def: "xs = unif_part a b N"
  assumes m1_range: "m1 \<in> {1..N}" and m2_range: "m2 \<in> {1..N}"
  assumes c1: "in_cell xs m1 x" and c2: "in_cell xs m2 x"
  shows "m1 = m2"
proof -
  have key: "\<And>p q. p \<in> {1..N} \<Longrightarrow> q \<in> {1..N} \<Longrightarrow> p < q \<Longrightarrow> in_cell xs p x \<Longrightarrow> in_cell xs q x \<Longrightarrow> False"
  proof -
    fix p q :: nat
    assume p_range: "p \<in> {1..N}" and q_range: "q \<in> {1..N}" and p_lt_q: "p < q"
    assume cp: "in_cell xs p x" and cq: "in_cell xs q x"
    have step: "p + 1 \<le> q" using p_lt_q by simp
    have pp1_N1: "p + 1 \<in> {1..N + 1}" and q_N1: "q \<in> {1..N + 1}"
      using p_range q_range by auto
    have mono: "xs ! (p + 1) \<le> xs ! q"
      using list_increasing[OF a_lt_b N_pos h_def xs_def] pp1_N1 q_N1 step by blast
    have x_le: "x \<le> xs ! (p + 1)"
      using in_cell_upper[OF cp] .
    have q_gt1: "q > 1" using p_range q_range p_lt_q by simp
    have x_gt: "xs ! q < x"
      using in_cell_lower_strict[OF q_gt1 cq] .
    show False
      using x_le mono x_gt by linarith
  qed
  show ?thesis
  proof (rule ccontr)
    assume neq: "m1 \<noteq> m2"
    then consider (lt) "m1 < m2" | (gt) "m2 < m1" by linarith
    then show False
    proof cases
      case lt show False using key[OF m1_range m2_range lt c1 c2] .
    next
      case gt show False using key[OF m2_range m1_range gt c2 c1] .
    qed
  qed
qed

text \<open>Existence: every point of \<open>[a,b]\<close> lies in some \<open>in_cell\<close> cell, derived from
  \<open>exists_containing_interval\<close>'s closed-cell witness by shifting down by one whenever that
  witness's LEFT endpoint happens to equal \<open>x\<close> (in which case \<open>x\<close> is instead the RIGHT endpoint
  of the previous cell, which \<open>in_cell\<close> always includes).\<close>
(* Auxiliary partition fact for Theorems 2.1, 4.1 and 5.1; not separately numbered. *)
lemma exists_in_cell:
  fixes a b :: real and N :: nat and h :: real and xs :: "real list"
  assumes a_lt_b: "a < b" and N_pos: "N > 0" and h_def: "h = (b - a) / N" and xs_def: "xs = unif_part a b N"
  assumes x_in_ab: "x \<in> {a..b}"
  shows "\<exists>m. m \<in> {1..N} \<and> in_cell xs m x"
proof -
  obtain i where i_range: "i \<in> {1..N}" and x_i: "x \<in> {xs ! i .. xs ! (i + 1)}"
    using exists_containing_interval[OF a_lt_b N_pos h_def xs_def x_in_ab] by blast
  show ?thesis
  proof (cases "i > 1 \<and> x = xs ! i")
    case True
    then have im1_range: "i - 1 \<in> {1..N}" using i_range by auto
    have eq: "i - 1 + 1 = i" using True by simp
    have "in_cell xs (i - 1) x"
    proof (cases "i - 1 = 1")
      case True': True
      have i_eq: "i = 2" using True' True by simp
      have mono2: "xs ! 1 \<le> xs ! 2"
        using list_increasing[OF a_lt_b N_pos h_def xs_def] i_range i_eq by auto
      show ?thesis
        unfolding in_cell_def using True' True i_eq mono2 by simp
    next
      case False
      then have im1_gt1: "i - 1 > 1" using im1_range by simp
      have step: "xs ! i - xs ! (i - 1) = h"
        using difference_of_adj_terms[OF h_def xs_def] i_range by auto
      have hpos: "h > 0" using h_pos[OF a_lt_b N_pos h_def] .
      then show ?thesis
        unfolding in_cell_def using im1_gt1 True eq step by simp
    qed
    then show ?thesis using im1_range by blast
  next
    case False
    have "in_cell xs i x"
    proof (cases "i = 1")
      case True
      then show ?thesis unfolding in_cell_def using x_i by (simp add: eval_nat_numeral)
    next
      case False': False
      then have i_gt1: "i > 1" using i_range by simp
      have x_ne: "x \<noteq> xs ! i" using False i_gt1 by simp
      have x_gt: "xs ! i < x" using x_i x_ne by simp
      then show ?thesis unfolding in_cell_def using i_gt1 x_i by simp
    qed
    then show ?thesis using i_range by blast
  qed
qed

end
