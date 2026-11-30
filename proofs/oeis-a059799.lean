import OMAStatements.S_oeis_a059799
import Mathlib

namespace OMA.A059799proof

open OMA.S_oeis_a059799

theorem foldr_eq : ∀ L : List ℕ,
    L.foldr (fun d acc => acc * 10 + d) 0 = Nat.ofDigits 10 L
  | [] => rfl
  | d :: L => by
    simp only [List.foldr_cons, Nat.ofDigits_cons, foldr_eq L]
    ring

theorem rev_eq (n : ℕ) : rev n = n := by
  unfold rev
  rw [foldr_eq, Nat.ofDigits_digits]

theorem only_two (p : ℕ) (h : IsA059799 p) : p = 2 := by
  obtain ⟨hp, k, hk⟩ := h
  rw [rev_eq] at hk
  have h2k : 2 ∣ k ^ 2 := ⟨p, by omega⟩
  obtain ⟨m, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow h2k
  have : p = 2 * m ^ 2 := by nlinarith
  have h2p : 2 ∣ p := ⟨m ^ 2, this⟩
  exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm

end OMA.A059799proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a059799.main) := by
  rintro ⟨f, hmono, hmem, -⟩
  have h0 := OMA.A059799proof.only_two _ (hmem 0)
  have h1 := OMA.A059799proof.only_two _ (hmem 1)
  have := hmono (show (0 : ℕ) < 1 by norm_num)
  omega
