import OMAStatements.S_oeis_a253062
import Mathlib

namespace OMA.A253062proof

open OMA.S_oeis_a253062 PowerSeries

lemma odd_c (c k : ℕ) (hc : c % 2 = 1) : (c * 3 ^ k) % 2 = 1 := by
  rw [Nat.mul_mod, Nat.pow_mod]; simp [hc]

lemma gA (n : ℕ) (h : n % 3 = 1) : g n = (23 * 3 ^ ((n - 1) / 3 - 2) - 1) / 2 := by
  unfold g f; rw [h]; rfl

lemma gB (n : ℕ) (h : n % 3 = 2) : g n = (33 * 3 ^ ((n - 2) / 3 - 2) - 1) / 2 := by
  unfold g f; rw [h]; rfl

lemma gC (n : ℕ) (h : n % 3 = 0) : g n = (47 * 3 ^ ((n - 3) / 3 - 2) - 1) / 2 := by
  unfold g f; rw [h]; rfl

lemma bA (s : ℕ) (hs : 3 ≤ s) : 2 * a (3 * s + 1) + 1 = 23 * 3 ^ (s - 2) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 3 := ⟨s - 3, by omega⟩
  rw [show 3 * (t + 3) + 1 = 3 * t + 10 by ring, show t + 3 - 2 = t + 1 by omega]
  show 2 * g (3 * t + 10) + 1 = _
  rw [gA _ (by omega), show (3 * t + 10 - 1) / 3 - 2 = t + 1 by omega]
  have := odd_c 23 (t + 1) (by norm_num)
  omega

lemma bB (s : ℕ) (hs : 3 ≤ s) : 2 * a (3 * s + 2) + 1 = 33 * 3 ^ (s - 2) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 3 := ⟨s - 3, by omega⟩
  rw [show 3 * (t + 3) + 2 = (3 * t + 1) + 10 by ring, show t + 3 - 2 = t + 1 by omega]
  show 2 * g (3 * t + 1 + 10) + 1 = _
  rw [gB _ (by omega), show (3 * t + 1 + 10 - 2) / 3 - 2 = t + 1 by omega]
  have := odd_c 33 (t + 1) (by norm_num)
  omega

lemma bC (s : ℕ) (hs : 4 ≤ s) : 2 * a (3 * s) + 1 = 47 * 3 ^ (s - 3) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 4 := ⟨s - 4, by omega⟩
  rw [show 3 * (t + 4) = (3 * t + 2) + 10 by ring, show t + 4 - 3 = t + 1 by omega]
  show 2 * g (3 * t + 2 + 10) + 1 = _
  rw [gC _ (by omega), show (3 * t + 2 + 10 - 3) / 3 - 2 = t + 1 by omega]
  have := odd_c 47 (t + 1) (by norm_num)
  omega

lemma rec_a (n : ℕ) (hn : 11 ≤ n) : (a n : ℤ) = a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4) := by
  rcases Nat.lt_or_ge n 14 with h | h
  · interval_cases n <;> decide
  obtain ⟨s, r, hr, rfl⟩ : ∃ s r, r < 3 ∧ n = 3 * s + r := ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 5 := ⟨s - 5, by omega⟩
    have e0 := bC (t + 5) (by omega)
    have e1 := bB (t + 4) (by omega)
    have e3 := bC (t + 4) (by omega)
    have e4 := bB (t + 3) (by omega)
    rw [show 3 * (t + 5) + 0 - 1 = 3 * (t + 4) + 2 by omega, show 3 * (t + 5) + 0 - 3 = 3 * (t + 4) by omega,
      show 3 * (t + 5) + 0 - 4 = 3 * (t + 3) + 2 by omega, show 3 * (t + 5) + 0 = 3 * (t + 5) by omega]
    simp only [show t + 5 - 3 = t + 2 by omega, show t + 4 - 2 = t + 2 by omega,
      show t + 4 - 3 = t + 1 by omega, show t + 3 - 2 = t + 1 by omega, pow_succ] at e0 e1 e3 e4
    have e0' : (2 * (a (3 * (t + 5)) : ℤ) + 1) = 47 * (3 ^ t * 3 * 3) := by exact_mod_cast e0
    have e1' : (2 * (a (3 * (t + 4) + 2) : ℤ) + 1) = 33 * (3 ^ t * 3 * 3) := by exact_mod_cast e1
    have e3' : (2 * (a (3 * (t + 4)) : ℤ) + 1) = 47 * (3 ^ t * 3) := by exact_mod_cast e3
    have e4' : (2 * (a (3 * (t + 3) + 2) : ℤ) + 1) = 33 * (3 ^ t * 3) := by exact_mod_cast e4
    linarith
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 5 := ⟨s - 5, by omega⟩
    have e0 := bA (t + 5) (by omega)
    have e1 := bC (t + 5) (by omega)
    have e3 := bA (t + 4) (by omega)
    have e4 := bC (t + 4) (by omega)
    rw [show 3 * (t + 5) + 1 - 1 = 3 * (t + 5) by omega, show 3 * (t + 5) + 1 - 3 = 3 * (t + 4) + 1 by omega,
      show 3 * (t + 5) + 1 - 4 = 3 * (t + 4) by omega]
    simp only [show t + 5 - 2 = t + 3 by omega, show t + 5 - 3 = t + 2 by omega,
      show t + 4 - 2 = t + 2 by omega, show t + 4 - 3 = t + 1 by omega, pow_succ] at e0 e1 e3 e4
    have e0' : (2 * (a (3 * (t + 5) + 1) : ℤ) + 1) = 23 * (3 ^ t * 3 * 3 * 3) := by exact_mod_cast e0
    have e1' : (2 * (a (3 * (t + 5)) : ℤ) + 1) = 47 * (3 ^ t * 3 * 3) := by exact_mod_cast e1
    have e3' : (2 * (a (3 * (t + 4) + 1) : ℤ) + 1) = 23 * (3 ^ t * 3 * 3) := by exact_mod_cast e3
    have e4' : (2 * (a (3 * (t + 4)) : ℤ) + 1) = 47 * (3 ^ t * 3) := by exact_mod_cast e4
    linarith
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 4 := ⟨s - 4, by omega⟩
    have e0 := bB (t + 4) (by omega)
    have e1 := bA (t + 4) (by omega)
    have e3 := bB (t + 3) (by omega)
    have e4 := bA (t + 3) (by omega)
    rw [show 3 * (t + 4) + 2 - 1 = 3 * (t + 4) + 1 by omega, show 3 * (t + 4) + 2 - 3 = 3 * (t + 3) + 2 by omega,
      show 3 * (t + 4) + 2 - 4 = 3 * (t + 3) + 1 by omega]
    simp only [show t + 4 - 2 = t + 2 by omega, show t + 3 - 2 = t + 1 by omega, pow_succ] at e0 e1 e3 e4
    have e0' : (2 * (a (3 * (t + 4) + 2) : ℤ) + 1) = 33 * (3 ^ t * 3 * 3) := by exact_mod_cast e0
    have e1' : (2 * (a (3 * (t + 4) + 1) : ℤ) + 1) = 23 * (3 ^ t * 3 * 3) := by exact_mod_cast e1
    have e3' : (2 * (a (3 * (t + 3) + 2) : ℤ) + 1) = 33 * (3 ^ t * 3) := by exact_mod_cast e3
    have e4' : (2 * (a (3 * (t + 3) + 1) : ℤ) + 1) = 23 * (3 ^ t * 3) := by exact_mod_cast e4
    linarith

lemma gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (3 * X ^ 3 - 1)) =
    (-X ^ 2 * (X ^ 8 - X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 - X - 1) : ℤ⟦X⟧) := by
  rw [show PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (3 * X ^ 3 - 1)) =
      PowerSeries.mk (fun n => (a n : ℤ)) - X ^ 1 * PowerSeries.mk (fun n => (a n : ℤ))
        - C 3 * (X ^ 3 * PowerSeries.mk (fun n => (a n : ℤ)))
        + C 3 * (X ^ 4 * PowerSeries.mk (fun n => (a n : ℤ))) by simp only [map_ofNat]; ring,
    show (-X ^ 2 * (X ^ 8 - X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 - X - 1) : ℤ⟦X⟧) =
      X ^ 2 + X ^ 3 + X ^ 4 - X ^ 5 - X ^ 6 + X ^ 7 - X ^ 8 + X ^ 9 - X ^ 10 by ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow_mul', coeff_mk]
  rcases Nat.lt_or_ge n 11 with h | h
  · interval_cases n <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have h1 : ∀ j, j ≤ 4 → (j ≤ m + 11 ↔ True) := fun j hj => by simp; omega
    have h2 : ∀ j, j ≤ 10 → (m + 11 = j ↔ False) := fun j hj => by simp; omega
    have h3 : ∀ j, j ≤ 4 → m + 11 - j = m + (11 - j) := fun j hj => by omega
    have r := rec_a (m + 11) (by omega)
    simp (disch := omega) only [h1, h2, h3, if_true, if_false, Nat.reduceSub, mul_zero,
      sub_zero, add_zero] at r ⊢
    linear_combination r

theorem a253062 : type_of% @OMA.S_oeis_a253062.main := ⟨rec_a, gf⟩

end OMA.A253062proof

theorem OMA.solution : type_of% @OMA.S_oeis_a253062.main := OMA.A253062proof.a253062
