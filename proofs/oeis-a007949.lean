import OMAStatements.S_oeis_a007949
import Mathlib

namespace OMA.A007949proof
open OMA.S_oeis_a007949

theorem p3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem veq (X Y : ℕ) (hX : X ≠ 0) (hY : Y ≠ 0) (h : ∀ e, 3 ^ e ∣ X ↔ 3 ^ e ∣ Y) :
    padicValNat 3 X = padicValNat 3 Y := by
  haveI := p3
  apply le_antisymm
  · rw [← padicValNat_dvd_iff_le hY, ← h]; exact pow_padicValNat_dvd
  · rw [← padicValNat_dvd_iff_le hX, h]; exact pow_padicValNat_dvd

theorem veq_c (X c : ℕ) (hX : X ≠ 0) (h1 : 3 ^ c ∣ X) (h2 : ¬ 3 ^ (c + 1) ∣ X) :
    padicValNat 3 X = c := by
  haveI := p3
  apply le_antisymm
  · by_contra hc
    push_neg at hc
    exact h2 ((padicValNat_dvd_iff_le hX).2 hc)
  · exact (padicValNat_dvd_iff_le hX).1 h1

theorem cf : Cubefree a := by
  haveI := p3
  intro i L hL hall
  have hLd : 3 ^ padicValNat 3 L ∣ L := pow_padicValNat_dvd
  have hLn : ¬ 3 ^ (padicValNat 3 L + 1) ∣ L := pow_succ_padicValNat_not_dvd (by omega)
  generalize padicValNat 3 L = e at hLd hLn
  obtain ⟨m, hm⟩ := hLd
  have hpos : 0 < 3 ^ e := by positivity
  have hm3 : m % 3 ≠ 0 := by
    intro h
    apply hLn
    rw [hm, pow_succ]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero h)
  have hqL : 3 ^ e ≤ L := Nat.le_of_dvd hL ⟨m, hm⟩
  obtain ⟨j, hjq, w, hw⟩ : ∃ j < 3 ^ e, ∃ w, i + j + 1 = 3 ^ e * w := by
    have hdm := Nat.div_add_mod (i + 1) (3 ^ e)
    have hr := Nat.mod_lt (i + 1) hpos
    generalize (i + 1) / 3 ^ e = D at hdm
    generalize (i + 1) % 3 ^ e = r at hdm hr
    by_cases h0 : r = 0
    · exact ⟨0, hpos, D, by subst h0; omega⟩
    · refine ⟨3 ^ e - r, by omega, D + 1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]
      omega
  have hjL : j < L := by omega
  obtain ⟨h1, h2⟩ := hall j hjL
  simp only [a] at h1 h2
  have e1 : i + L + j + 1 = 3 ^ e * (w + m) := by rw [Nat.mul_add, ← hw, ← hm]; ring
  have e2 : i + 2 * L + j + 1 = 3 ^ e * (w + 2 * m) := by
    rw [Nat.mul_add, ← hw, show 3 ^ e * (2 * m) = 2 * (3 ^ e * m) by ring, ← hm]; ring
  rw [hw] at h1 h2
  rw [e1] at h1
  rw [e2] at h2
  have hdv : ∀ z, 3 ^ (e + 1) ∣ 3 ^ e * z ↔ 3 ∣ z := fun z => by
    rw [pow_succ]; exact Nat.mul_dvd_mul_iff_left hpos
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hne : ∀ z, z ≠ 0 → 3 ^ e * z ≠ 0 := fun z hz => by positivity
  -- three values are equal; derive contradiction from divisibility by 3^(e+1)
  have key : ∀ z1 z2, z1 ≠ 0 → z2 ≠ 0 → padicValNat 3 (3 ^ e * z1) = padicValNat 3 (3 ^ e * z2) →
      3 ∣ z1 → 3 ∣ z2 := by
    intro z1 z2 hz1 hz2 heq hd
    rw [← hdv] at hd ⊢
    rw [padicValNat_dvd_iff_le (hne z1 hz1)] at hd
    rw [padicValNat_dvd_iff_le (hne z2 hz2), ← heq]
    exact hd
  have : w % 3 = 0 ∨ (w + m) % 3 = 0 ∨ (w + 2 * m) % 3 = 0 := by
    rcases (by omega : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2) with h | h | h <;>
    rcases (by omega : m % 3 = 1 ∨ m % 3 = 2) with h' | h' <;> omega
  rcases this with h | h | h
  · have := key w (w + m) hw0 (by omega) h1 (Nat.dvd_of_mod_eq_zero h)
    omega
  · have := key (w + m) w (by omega) hw0 h1.symm (Nat.dvd_of_mod_eq_zero h)
    omega
  · have := key (w + 2 * m) w (by omega) hw0 h2.symm (Nat.dvd_of_mod_eq_zero h)
    omega

theorem least : ∀ f : ℕ → ℕ, Cubefree f → ∀ n : ℕ, (∀ j < n, f j = a j) → a n ≤ f n := by
  haveI := p3
  intro f hf n hpre
  by_contra hlt
  push_neg at hlt
  have hk : 3 ^ a n ∣ n + 1 := pow_padicValNat_dvd
  have hc1 : 3 ^ (f n + 1) ∣ n + 1 := (Nat.pow_dvd_pow 3 (by omega)).trans hk
  have hLpos : 0 < 3 ^ f n := by positivity
  have h3 : 3 ^ (f n + 1) = 3 * 3 ^ f n := by rw [pow_succ]; ring
  have h3L : 3 * 3 ^ f n ≤ n + 1 := by rw [← h3]; exact Nat.le_of_dvd (by omega) hc1
  generalize hc : f n = c at hlt hc1 hLpos h3 h3L
  generalize hL : 3 ^ c = L at hLpos h3 h3L
  have hcL : 3 ^ c ∣ L := hL ▸ dvd_refl _
  have hi : 3 ^ (c + 1) ∣ n + 1 - 3 * L := Nat.dvd_sub hc1 (h3 ▸ dvd_refl _)
  generalize hI : n + 1 - 3 * L = i at hi
  have hn : n + 1 = i + 3 * L := by omega
  -- one-step shift lemma
  have stepv : ∀ s, 0 < s → s + L < 3 * L → padicValNat 3 (i + s + L) = padicValNat 3 (i + s) := by
    intro s hs hsL
    apply veq _ _ (by omega) (by omega)
    intro e
    by_cases he : e ≤ c
    · have hdL : 3 ^ e ∣ L := (Nat.pow_dvd_pow 3 he).trans hcL
      exact Nat.dvd_add_left hdL
    · have hce : 3 ^ (c + 1) ∣ 3 ^ e := Nat.pow_dvd_pow 3 (by omega)
      have bad : ∀ u, 0 < u → u < 3 * L → ¬ 3 ^ e ∣ i + u := by
        intro u hu hu3 hd
        have : 3 ^ (c + 1) ∣ u := (Nat.dvd_add_right hi).1 (hce.trans hd)
        have := Nat.le_of_dvd hu this
        omega
      constructor
      · intro hd
        exact (bad (s + L) (by omega) hsL (by rw [← add_assoc]; exact hd)).elim
      · intro hd
        exact (bad s hs (by omega) hd).elim
  apply hf i L hLpos
  intro j hj
  have q1 : f (i + j) = padicValNat 3 (i + (j + 1)) := by
    rw [hpre _ (by omega)]; simp only [a]; ring_nf
  have q2 : f (i + L + j) = padicValNat 3 (i + (j + 1) + L) := by
    rw [hpre _ (by omega)]; simp only [a]; ring_nf
  have s1 := stepv (j + 1) (by omega) (by omega)
  refine ⟨by rw [q1, q2, s1], ?_⟩
  by_cases hjL : j + 1 < L
  · have q3 : f (i + 2 * L + j) = padicValNat 3 (i + (j + 1 + L) + L) := by
      rw [hpre _ (by omega)]; simp only [a]; ring_nf
    have s2 := stepv (j + 1 + L) (by omega) (by omega)
    rw [q1, q3, s2, show i + (j + 1 + L) = i + (j + 1) + L by ring, s1]
  · have hjv : j + 1 = L := by omega
    have q3 : f (i + 2 * L + j) = c := by
      rw [show i + 2 * L + j = n by omega]; exact hc
    rw [q1, q3, hjv]
    apply veq_c _ _ (by omega)
    · exact Nat.dvd_add ((Nat.pow_dvd_pow 3 (by omega)).trans hi) hcL
    · intro hd
      have : 3 ^ (c + 1) ∣ L := (Nat.dvd_add_right hi).1 hd
      have := Nat.le_of_dvd hLpos this
      omega

theorem thm : type_of% @OMA.S_oeis_a007949.main := ⟨cf, least⟩

end OMA.A007949proof

theorem OMA.solution : type_of% @OMA.S_oeis_a007949.main := OMA.A007949proof.thm
