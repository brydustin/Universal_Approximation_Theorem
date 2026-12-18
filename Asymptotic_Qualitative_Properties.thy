section \<open>Asymptotic and Qualitative Properties\<close>

theory Asymptotic_Qualitative_Properties
  imports Sigmoid_Definition Sigmoidal_Functions "HOL-Real_Asymp.Real_Asymp"
begin
subsection \<open>Limits at infinity\<close>

text \<open>The limits of the logistic function at \<open>\<plusminus>\<infinity>\<close>.\<close>

lemma lim_sigmoid_infinity: "((\<lambda>x::real. sigmoid x) \<longlongrightarrow> 1) at_top"
  unfolding sigmoid_def[abs_def] by real_asymp

lemma lim_sigmoid_minus_infinity: "((sigmoid::real \<Rightarrow> real) \<longlongrightarrow> 0) at_bot"
  unfolding sigmoid_def[abs_def] by real_asymp

subsection \<open>The logistic function is sigmoidal\<close>

lemma sigmoid_is_sigmoidal: "sigmoidal sigmoid"
  unfolding sigmoidal_def
  by (simp add: lim_sigmoid_infinity lim_sigmoid_minus_infinity)

end
