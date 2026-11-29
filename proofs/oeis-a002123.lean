import OMAStatements.S_oeis_a002123
import Mathlib

namespace OMA.A002123proof
open OMA.S_oeis_a002123

theorem disproof : ¬ (type_of% @OMA.S_oeis_a002123.main) := by
  rintro ⟨a, ha, hu⟩
  have e : ∀ m, m ≠ 0 → Function.update a 0 (a 0 + 1) m = a m :=
    fun m hm => Function.update_of_ne hm _ _
  have h' : IsA002123 (Function.update a 0 (a 0 + 1)) := by
    obtain ⟨h1, h2, h3⟩ := ha
    refine ⟨by rw [e 1 (by norm_num)]; exact h1, by rw [e 2 (by norm_num)]; exact h2, fun n hn => ?_⟩
    rw [e n (by omega)]
    rw [Finset.sum_congr rfl (fun q hq => e (n - q) (by
      simp only [Finset.mem_filter, Finset.mem_range] at hq
      omega))]
    exact h3 n hn
  have h0 := congrFun (hu _ h') 0
  simp at h0

end OMA.A002123proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a002123.main) := OMA.A002123proof.disproof
