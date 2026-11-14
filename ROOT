(* All sessions must be in chapter AFP *)
chapter AFP

(* There must be one session with the (short) name of the entry.
   This session generates the web document and HTML files.

   It is strongly encouraged to have precisely one session, but 
   if needed, further sessions are permitted.

   Every theory must be included in at least one of the sessions.
*)

(* Parent session Mollifiers_Lp (subdirectory Mollifiers_Lp, found through ROOTS): the L^p
   inequalities, density of continuous functions in L^p, and the mollifier, which use only
   HOL-Analysis and the bump function of Smooth_Manifolds.  HOL-Complex_Analysis supplies the
   complexification criterion used for analyticity; HOL-Analysis provides the
   higher-differentiability development (C_k_on, real_analytic_on). *)
session "Sigmoid_Universal_Approximation" = "Mollifiers_Lp" +

(* Timeout (in sec) in case of non-termination problems *)
  options [timeout = 600, document = pdf, document_output = "output", quick_and_dirty = false]

(* real_asymp, used for the sigmoid derivative limits. *)
  sessions
    "HOL-Complex_Analysis"
    "HOL-Real_Asymp"
    "HOL-Combinatorics"


(* To suppress document generation of some theories: *)
(*
  theories [document = false]
    This_Theory
    That_Theory
*)

(* The top-level theories of the submission: *)
  theories
    Sigmoid_Universal_Approximation

(* Dependencies on document source files: *)
  document_files
    "root.bib"
    "root.tex"
