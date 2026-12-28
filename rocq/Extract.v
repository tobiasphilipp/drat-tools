(* Extraction of the verified DRAT checker check_a_rat_refutation of DRATChecker.v to Haskell.

   Run by extract.sh, which compiles a copy of DRATChecker.v next to this file. The only directives are the
   standard mappings of Rocq's bool, sumbool, list, prod and option to their Haskell counterparts and of nat to Int.
   For nat the extracted code keeps its own recursion (via the eliminator given below), so equality of variables
   is still decided by the extracted lit_eq_dec. The mapping of nat to Int is correct for the variables that occur,
   which are positive and below 2^24 (the parser rejects larger ones). *)

Require Import DRATChecker.
Require Extraction.
Extraction Language Haskell.

Extract Inductive bool => "Prelude.Bool" ["Prelude.True" "Prelude.False"].
Extract Inductive sumbool => "Prelude.Bool" ["Prelude.True" "Prelude.False"].
Extract Inductive list => "[]" ["[]" "(:)"].
Extract Inductive prod => "(,)" ["(,)"].
Extract Inductive option => "Prelude.Maybe" ["Prelude.Just" "Prelude.Nothing"].
Extract Inductive nat => "Prelude.Int" ["0" "(1 Prelude.+)"]
  "(\fO fS n -> if n Prelude.== 0 then fO () else fS (n Prelude.- 1))".

(* The soundness theorem of the extracted function and the axioms it depends on. *)
Check check_rat_implies_unsat.
Print Assumptions check_rat_implies_unsat.

Extraction "Extracted.hs" check_a_rat_refutation.
