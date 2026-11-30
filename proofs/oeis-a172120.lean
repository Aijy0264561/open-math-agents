import OMAStatements.S_oeis_a172120
import Mathlib

namespace OMA.A172120proof

open OMA.S_oeis_a172120

theorem memC (k a : ℕ) :
    a ∈ (Finset.Icc 1 ((k - 1) / 2)).filter (fun a => Nat.gcd (Nat.gcd a (k - a)) k = 1) ↔
      Admissible k a := by
  simp only [Finset.mem_filter, Finset.mem_Icc, Admissible]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by omega, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by omega, by omega⟩, h3⟩

theorem kernel_gt (k a : ℕ) (h : Admissible k a) : 1 < kernel k a := by
  obtain ⟨h1, h2, _⟩ := h
  have hne : a * (k - a) * k ≠ 0 :=
    Nat.pos_iff_ne_zero.mp (Nat.mul_pos (Nat.mul_pos h1 (by omega)) (by omega))
  have hp : (Nat.minFac k).Prime := Nat.minFac_prime (by omega)
  have hmem : Nat.minFac k ∈ (a * (k - a) * k).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Dvd.dvd.mul_left (Nat.minFac_dvd k) _, hne⟩
  have hle : Nat.minFac k ≤ kernel k a := by
    unfold kernel
    exact Finset.single_le_prod' (f := fun p => p)
      (fun i hi => (Nat.prime_of_mem_primeFactors hi).one_lt.le) hmem
  have := hp.two_le
  omega

theorem qle (k x a : ℕ) (hx : Admissible k x) (ha : Admissible k a) :
    quality k x ≤ quality k a ↔ kernel k a ≤ kernel k x := by
  have hk1 : 1 < k := by have := hx.2.1; have := hx.1; omega
  have hk : (1 : ℝ) < k := by exact_mod_cast hk1
  have hlk : 0 < Real.log k := Real.log_pos hk
  have hxa : (1 : ℝ) < kernel k x := by exact_mod_cast kernel_gt k x hx
  have haa : (1 : ℝ) < kernel k a := by exact_mod_cast kernel_gt k a ha
  unfold quality
  rw [div_le_div_iff_of_pos_left hlk (Real.log_pos hxa) (Real.log_pos haa),
    Real.log_le_log_iff (by linarith) (by linarith)]
  exact Nat.cast_le

end OMA.A172120proof

open OMA.A172120proof OMA.S_oeis_a172120 in
theorem OMA.solution : type_of% @OMA.S_oeis_a172120.main := by
  intro B k
  simp only [termsThrough, List.mem_filter, List.mem_range, decide_eq_true_eq]
  set C := (Finset.Icc 1 ((k - 1) / 2)).filter (fun a => Nat.gcd (Nat.gcd a (k - a)) k = 1) with hC
  constructor
  · rintro ⟨hkB, hcard⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    rw [Finset.mem_filter] at ha hb
    have haA := (memC k a).mp ha.1
    have hbA := (memC k b).mp hb.1
    refine ⟨by omega, a, b, hab, haA, hbA, fun x hx => ?_⟩
    have hxC : x ∈ C := (memC k x).mpr hx
    have hmin : (C.image (kernel k)).min ≤ (kernel k x : WithTop ℕ) :=
      Finset.min_le (Finset.mem_image_of_mem _ hxC)
    have h1 : kernel k a ≤ kernel k x := by
      have := hmin
      rw [← ha.2] at this
      exact WithTop.coe_le_coe.mp this
    have h2 : kernel k b ≤ kernel k x := by
      have := hmin
      rw [← hb.2] at this
      exact WithTop.coe_le_coe.mp this
    exact ⟨(qle k x a hx haA).mpr h1, (qle k x b hx hbA).mpr h2⟩
  · rintro ⟨hkB, a, b, hab, haA, hbA, hmax⟩
    refine ⟨by omega, ?_⟩
    have hkey : ∀ c, Admissible k c → (∀ x, Admissible k x → quality k x ≤ quality k c) →
        c ∈ C.filter (fun c => (kernel k c : WithTop ℕ) = (C.image (kernel k)).min) := by
      intro c hc hcmax
      rw [Finset.mem_filter]
      refine ⟨(memC k c).mpr hc, le_antisymm ?_
        (Finset.min_le (Finset.mem_image_of_mem _ ((memC k c).mpr hc)))⟩
      apply Finset.le_min
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact WithTop.coe_le_coe.mpr
        ((qle k x c ((memC k x).mp hx) hc).mp (hcmax x ((memC k x).mp hx)))
    exact Finset.one_lt_card.mpr ⟨a, hkey a haA (fun x hx => (hmax x hx).1),
      b, hkey b hbA (fun x hx => (hmax x hx).2), hab⟩
