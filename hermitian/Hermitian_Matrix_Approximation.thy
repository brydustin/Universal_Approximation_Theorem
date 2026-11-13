section \<open>Sigmoidal approximation of functions of a Hermitian matrix\<close>

theory Hermitian_Matrix_Approximation
  imports
    "Sigmoid_Universal_Approximation.Sigmoidal_Span_Density"
    "Hermitian_Functional_Calculus.Trotter_Product_Formula"
begin

text \<open>
  Theorem 2.1 of Costarelli and Spigler, transferred to functions of a Hermitian matrix.
  For a Hermitian matrix \<open>A\<close> and a function \<open>g\<close> on the reals, \<open>mat_fun g A\<close> is the matrix
  \<open>g(A)\<close> of the AFP entry \<open>Hermitian_Functional_Calculus\<close>: it multiplies every
  eigenvector of \<open>A\<close> with eigenvalue \<open>\<lambda>\<close> by \<open>g(\<lambda>)\<close>.  The relation \<open>U \<approx>\<^bsub>\<eta>\<^esub> V\<close> of that entry
  says that the operator norm of \<open>U - V\<close> is at most \<open>\<eta>\<close>.

  If the spectrum of \<open>A\<close> lies in \<open>[a,b]\<close>, a uniform bound \<open>|g - h| \<le> e\<close> on \<open>[a,b]\<close> gives
  \<open>g(A) \<approx>\<^bsub>e\<^esub> h(A)\<close>.  Applied to the network \<open>G\<^sub>N\<^sub>,\<^sub>w f\<close> of equation (2.2) and its target \<open>f\<close>,
  this turns Theorem 2.1 into an approximation of \<open>f(A)\<close> in operator norm.  Nothing here is
  a numbered result of the source paper.
\<close>

subsection \<open>A uniform bound on the spectrum is a bound in operator norm\<close>

(* Transfer lemma for the functional calculus; not a result of the source paper. *)
lemma mat_fun_uniformly_close:
  fixes g h :: "real \<Rightarrow> real"
  assumes A: "A \<in> carrier_mat n n" "hermitian A" and e: "0 \<le> e"
      and gh: "\<And>l. l \<in> herm_spectrum A \<Longrightarrow> \<bar>g l - h l\<bar> \<le> e"
  shows "mat_fun (\<lambda>x. complex_of_real (g x)) A \<approx>\<^bsub>e\<^esub> mat_fun (\<lambda>x. complex_of_real (h x)) A"
proof (rule op_closeI[OF mat_fun_carrier[OF A]])
  fix v :: "complex Matrix.vec" assume v: "dim_vec v = n"
  have vc: "v \<in> carrier_vec n" by (rule carrier_vecI[OF v])
  let ?G = "mat_fun (\<lambda>x. complex_of_real (g x)) A"
  let ?H = "mat_fun (\<lambda>x. complex_of_real (h x)) A"
  let ?d = "\<lambda>x. complex_of_real (g x) + (- 1) * complex_of_real (h x)"
  have Gc: "?G \<in> carrier_mat n n" and Hc: "?H \<in> carrier_mat n n"
    by (rule mat_fun_carrier[OF A])+
  have "mat_fun ?d A = ?G + mat_fun (\<lambda>x. (- 1) * complex_of_real (h x)) A"
    by (rule mat_fun_add[OF A])
  also have "mat_fun (\<lambda>x. (- 1) * complex_of_real (h x)) A = (- 1) \<cdot>\<^sub>m ?H"
    by (rule mat_fun_smult[OF A])
  finally have D: "mat_fun ?d A = ?G + (- 1) \<cdot>\<^sub>m ?H" .
  have "mat_fun ?d A *\<^sub>v v = ?G *\<^sub>v v + ((- 1) \<cdot>\<^sub>m ?H) *\<^sub>v v"
    unfolding D by (rule add_mult_distrib_mat_vec[OF Gc smult_carrier_mat[OF Hc] vc])
  also have "((- 1) \<cdot>\<^sub>m ?H) *\<^sub>v v = (- 1) \<cdot>\<^sub>v (?H *\<^sub>v v)"
    by (rule smult_mat_mult_mat_vec_assoc[OF Hc vc])
  also have "?G *\<^sub>v v + (- 1) \<cdot>\<^sub>v (?H *\<^sub>v v) = ?G *\<^sub>v v - ?H *\<^sub>v v"
    using Gc Hc v by (intro eq_vecI) simp_all
  finally have eq: "mat_fun ?d A *\<^sub>v v = ?G *\<^sub>v v - ?H *\<^sub>v v" .
  have "\<parallel>mat_fun ?d A *\<^sub>v v\<parallel> \<le> e * \<parallel>v\<parallel>"
  proof (rule mat_fun_bound[OF A e _ v])
    fix l assume l: "l \<in> herm_spectrum A"
    have "complex_of_real (g l) + (- 1) * complex_of_real (h l) = complex_of_real (g l - h l)"
      by simp
    then have "cmod (complex_of_real (g l) + (- 1) * complex_of_real (h l)) = \<bar>g l - h l\<bar>"
      by (simp only: norm_of_real)
    then show "cmod (complex_of_real (g l) + (- 1) * complex_of_real (h l)) \<le> e"
      using gh[OF l] by simp
  qed
  then show "\<parallel>?G *\<^sub>v v - ?H *\<^sub>v v\<parallel> \<le> e * \<parallel>v\<parallel>" by (simp only: eq)
qed

subsection \<open>Theorem 2.1 for a Hermitian matrix\<close>

text \<open>
  The network of equation (2.2), applied to a Hermitian matrix \<open>A\<close> with spectrum in \<open>[a,b]\<close>,
  approximates \<open>f(A)\<close> in operator norm.  The parameters \<open>N\<close> and \<open>w\<close> are those of
  Theorem 2.1: they depend on \<open>f\<close>, \<open>\<sigma>\<close>, \<open>a\<close>, \<open>b\<close>, and \<open>\<epsilon>\<close>, and serve every Hermitian matrix
  of every size whose spectrum lies in \<open>[a,b]\<close>.  The activation \<open>\<sigma>\<close> is any bounded sigmoidal
  function; in finite dimension no continuity or measurability of \<open>\<sigma>\<close> is needed, because
  \<open>g(A)\<close> depends only on the values of \<open>g\<close> at the eigenvalues.
\<close>
(* Theorem 2.1 of the source, transferred to Hermitian matrices. *)
theorem hermitian_sigmoidal_approximation:
  fixes \<sigma> f :: "real \<Rightarrow> real"
  assumes sig: "sigmoidal \<sigma>" and bnd: "bounded_function \<sigma>"
      and ab: "a < b" and fc: "continuous_on {a..b} f" and e: "0 < \<epsilon>"
  shows "\<exists>N w. 0 < N \<and> 0 < w \<and>
     (\<forall>n (A :: complex Matrix.mat). A \<in> carrier_mat n n \<longrightarrow> hermitian A \<longrightarrow>
        herm_spectrum A \<subseteq> {a..b} \<longrightarrow>
        mat_fun (\<lambda>x. complex_of_real (G_network \<sigma> f a b N w x)) A
          \<approx>\<^bsub>\<epsilon>\<^esub> mat_fun (\<lambda>x. complex_of_real (f x)) A)"
proof -
  obtain N and w :: real where N: "0 < N" and w: "0 < w"
    and bd: "\<forall>x\<in>{a..b}. \<bar>G_network \<sigma> f a b N w x - f x\<bar> < \<epsilon>"
    using sigmoidal_approximation_theorem[OF sig bnd ab fc e]
    unfolding G_network_def by blast
  have "mat_fun (\<lambda>x. complex_of_real (G_network \<sigma> f a b N w x)) A
          \<approx>\<^bsub>\<epsilon>\<^esub> mat_fun (\<lambda>x. complex_of_real (f x)) A"
    if A: "A \<in> carrier_mat n n" "hermitian A" and spec: "herm_spectrum A \<subseteq> {a..b}"
    for n and A :: "complex Matrix.mat"
  proof (rule mat_fun_uniformly_close[OF A])
    show "0 \<le> \<epsilon>" using e by simp
    fix l assume "l \<in> herm_spectrum A"
    then have "l \<in> {a..b}" using spec by blast
    then show "\<bar>G_network \<sigma> f a b N w l - f l\<bar> \<le> \<epsilon>" using bd by force
  qed
  then show ?thesis using N w by blast
qed

subsection \<open>The approximant as a superposition of sigmoids of the matrix\<close>

text \<open>
  The scalar network is the sum \<open>\<Sum>\<^sub>k c\<^sub>k \<sigma>(w x + \<theta>\<^sub>k)\<close> of \<open>G_network_as_sum\<close>, and the functional
  calculus is linear.  Hence the approximant of \<open>f(A)\<close> is the same linear combination of
  the matrices \<open>\<sigma>(w A + \<theta>\<^sub>k I)\<close>.  The identity is stated for the entries, which avoids a
  notation for finite sums of matrices.
\<close>

(* Linearity of the functional calculus over finite sums, entrywise; auxiliary. *)
lemma mat_fun_sum_index:
  fixes c :: "nat \<Rightarrow> complex" and g :: "nat \<Rightarrow> real \<Rightarrow> complex"
  assumes A: "A \<in> carrier_mat n n" "hermitian A" and ij: "i < n" "j < n"
  shows "mat_fun (\<lambda>x. \<Sum>k<m. c k * g k x) A $$ (i, j) = (\<Sum>k<m. c k * mat_fun (g k) A $$ (i, j))"
proof (induction m)
  case 0
  have "mat_fun (\<lambda>x. \<Sum>k<0. c k * g k x) A = mat_fun (\<lambda>_. 0) A" by simp
  also have "\<dots> = 0 \<cdot>\<^sub>m 1\<^sub>m n" by (rule mat_fun_const[OF A])
  finally show ?case using ij by simp
next
  case (Suc m)
  have "mat_fun (\<lambda>x. \<Sum>k<Suc m. c k * g k x) A
      = mat_fun (\<lambda>x. (\<Sum>k<m. c k * g k x) + c m * g m x) A" by simp
  also have "\<dots> = mat_fun (\<lambda>x. \<Sum>k<m. c k * g k x) A + mat_fun (\<lambda>x. c m * g m x) A"
    by (rule mat_fun_add[OF A])
  also have "mat_fun (\<lambda>x. c m * g m x) A = c m \<cdot>\<^sub>m mat_fun (g m) A"
    by (rule mat_fun_smult[OF A])
  finally have "mat_fun (\<lambda>x. \<Sum>k<Suc m. c k * g k x) A
      = mat_fun (\<lambda>x. \<Sum>k<m. c k * g k x) A + c m \<cdot>\<^sub>m mat_fun (g m) A" .
  moreover have "dim_row (mat_fun (g m) A) = n" "dim_col (mat_fun (g m) A) = n"
    by (rule mat_fun_dims[OF A])+
  ultimately show ?case using Suc ij by simp
qed

(* Equation (2.2) for a Hermitian matrix: the entries of the approximant. *)
lemma hermitian_network_entries:
  fixes \<sigma> f :: "real \<Rightarrow> real"
  assumes A: "A \<in> carrier_mat n n" "hermitian A" and ij: "i < n" "j < n"
  shows "mat_fun (\<lambda>x. complex_of_real (G_network \<sigma> f a b N w x)) A $$ (i, j) =
     (\<Sum>k<N+1. complex_of_real (cs_coeff f a b N k) *
        mat_fun (\<lambda>x. complex_of_real (\<sigma> (w * x + cs_bias w a b N k))) A $$ (i, j))"
proof -
  have "(\<lambda>x. complex_of_real (G_network \<sigma> f a b N w x))
      = (\<lambda>x. \<Sum>k<N+1. complex_of_real (cs_coeff f a b N k) *
               complex_of_real (\<sigma> (w * x + cs_bias w a b N k)))"
    by (simp add: G_network_as_sum fun_eq_iff)
  then show ?thesis by (simp only: mat_fun_sum_index[OF A ij])
qed

(* The functional calculus of an affine function; auxiliary. *)
lemma mat_fun_affine:
  assumes A: "A \<in> carrier_mat n n" "hermitian A"
  shows "mat_fun (\<lambda>x. complex_of_real (w * x + \<theta>)) A
       = complex_of_real w \<cdot>\<^sub>m A + complex_of_real \<theta> \<cdot>\<^sub>m 1\<^sub>m n"
proof -
  have "mat_fun (\<lambda>x. complex_of_real (w * x + \<theta>)) A
      = mat_fun (\<lambda>x. complex_of_real w * complex_of_real x + complex_of_real \<theta>) A" by simp
  also have "\<dots> = mat_fun (\<lambda>x. complex_of_real w * complex_of_real x) A
                 + mat_fun (\<lambda>_. complex_of_real \<theta>) A"
    by (rule mat_fun_add[OF A])
  also have "mat_fun (\<lambda>x. complex_of_real w * complex_of_real x) A
           = complex_of_real w \<cdot>\<^sub>m mat_fun complex_of_real A"
    by (rule mat_fun_smult[OF A])
  also have "mat_fun complex_of_real A = A" by (rule mat_fun_id[OF A])
  also have "mat_fun (\<lambda>_. complex_of_real \<theta>) A = complex_of_real \<theta> \<cdot>\<^sub>m 1\<^sub>m n"
    by (rule mat_fun_const[OF A])
  finally show ?thesis .
qed

text \<open>Each unit of the approximant is \<open>\<sigma>\<close> applied to the Hermitian matrix \<open>w A + \<theta> I\<close>.\<close>
(* The hidden units of equation (2.2) for a Hermitian matrix. *)
lemma hermitian_sigmoid_unit:
  fixes \<sigma> :: "real \<Rightarrow> real"
  assumes A: "A \<in> carrier_mat n n" "hermitian A"
  shows "mat_fun (\<lambda>x. complex_of_real (\<sigma> (w * x + \<theta>))) A
       = mat_fun (\<lambda>x. complex_of_real (\<sigma> x)) (complex_of_real w \<cdot>\<^sub>m A + complex_of_real \<theta> \<cdot>\<^sub>m 1\<^sub>m n)"
proof -
  have "mat_fun (\<lambda>x. complex_of_real (\<sigma> x)) (mat_fun (\<lambda>x. complex_of_real (w * x + \<theta>)) A)
      = mat_fun (\<lambda>x. complex_of_real (\<sigma> (w * x + \<theta>))) A"
    by (rule mat_fun_comp[OF A])
  then show ?thesis by (simp only: mat_fun_affine[OF A])
qed

subsection \<open>Build-time check\<close>

text \<open>The results of this theory depend on no oracle; the build fails otherwise.\<close>

ML \<open>
  val _ =
    let
      val ths = [@{thm mat_fun_uniformly_close}, @{thm hermitian_sigmoidal_approximation},
        @{thm mat_fun_sum_index}, @{thm hermitian_network_entries}, @{thm mat_fun_affine},
        @{thm hermitian_sigmoid_unit}];
      val oracles = Thm_Deps.all_oracles ths;
      val hyps = filter (fn th => not (null (Thm.hyps_of th))) ths;
    in
      if null oracles andalso null hyps then
        writeln ("AUDIT (Hermitian): " ^ Int.toString (length ths) ^
          " results checked; no oracle dependencies, no hidden hypotheses")
      else error "AUDIT (Hermitian): oracle dependency or hidden hypothesis found"
    end
\<close>

end
