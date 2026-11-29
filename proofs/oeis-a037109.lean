import OMAStatements.S_oeis_a037109
import Mathlib

namespace OMA.A037109proof
open OMA.S_oeis_a037109

theorem thm : type_of% @OMA.S_oeis_a037109.main := by
  refine ⟨fun n => a037109Step^[n] 3, ⟨rfl, fun n => ?_⟩, ?_⟩
  · simp only [Function.iterate_succ_apply']
  · rintro b ⟨h0, hs⟩
    funext n
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [hs, ih, Function.iterate_succ_apply']

end OMA.A037109proof

theorem OMA.solution : type_of% @OMA.S_oeis_a037109.main := OMA.A037109proof.thm
