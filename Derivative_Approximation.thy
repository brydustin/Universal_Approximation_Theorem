section \<open>Forward differences and the derivative networks\<close>

theory Derivative_Approximation
  imports Universal_Approximation_1d "HOL-Analysis.Higher_Order_Derivatives"
begin

text \<open>
  Section 4 of Costarelli and Spigler~\cite{CostarelliSpigler} approximates the derivative
  \(f^{(j)}\) by a network of the same form as \(G_N f\), whose coefficients are differences
  of the forward differences of \(f\) of order \(j\).  This theory contains the two
  definitions.  As in theory \<open>Universal_Approximation_1d\<close>, the node \(x_k\) of the source
  is the entry \<open>k+1\<close> of the list of nodes.
\<close>

(* Auxiliary for estimate (4.4) and Theorem 4.2: below the order of smoothness, each
   derivative is the derivative of the previous one. *)
lemma Ck_on_derivative_chain:
  assumes ck: "C_k_on k f U" and mk: "m < k" and yU: "y \<in> U"
  shows "((deriv ^^ m) f has_real_derivative (deriv ^^ (Suc m)) f y) (at y)"
proof -
  have k_pos: "k \<noteq> 0"
    using mk by auto
  have openU: "open U"
    using ck k_pos unfolding C_k_on_def by (auto split: if_splits)
  have diff_on: "((deriv ^^ m) f) differentiable_on U"
    using ck k_pos mk unfolding C_k_on_def by (auto split: if_splits)
  have "((deriv ^^ m) f) differentiable (at y)"
    using diff_on yU openU by (simp add: differentiable_on_eq_differentiable_at)
  then have "DERIV ((deriv ^^ m) f) y :> deriv ((deriv ^^ m) f) y"
    using DERIV_deriv_iff_real_differentiable by blast
  then show ?thesis
    by simp
qed

(* Equation (4.2): forward differences. *)
definition forward_diff :: "(real \<Rightarrow> real) \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "forward_diff f xs h j k =
     (1 / h^j) * (\<Sum>v\<in>{0..j}. (real (j choose v)) * (-1)^v * f (xs ! (k + j - v)))"

(* Check of the definition: order zero is the sample. *)
lemma forward_diff_zero: "forward_diff f xs h 0 k = f (xs ! k)"
  unfolding forward_diff_def by simp

(* Check of the definition: order one is the difference quotient. *)
lemma forward_diff_one: "forward_diff f xs h 1 k = (f (xs ! (k + 1)) - f (xs ! k)) / h"
proof -
  have "(\<Sum>v\<in>{0..1::nat}. (real (1 choose v)) * (-1)^v * f (xs ! (k + 1 - v)))
      = f (xs ! (k + 1)) - f (xs ! k)"
    by (simp add: sum.atLeast0_atMost_Suc)
  then show ?thesis
    unfolding forward_diff_def by simp
qed

(* Equation (4.3): the network that approximates the derivative of order j. *)
definition Gj_network :: "(real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "Gj_network \<sigma> f xs h N j w x =
     (\<Sum>k\<in>{1..N-j}. (forward_diff f xs h j (k + 1) - forward_diff f xs h j k) * \<sigma> (w * (x - xs ! (k + 1))))
     + forward_diff f xs h j 1 * \<sigma> (w * (x - xs ! 0))"

end
