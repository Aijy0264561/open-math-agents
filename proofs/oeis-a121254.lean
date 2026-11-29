import OMAStatements.S_oeis_a121254
import Mathlib

namespace OMA.A121254proof
open OMA.S_oeis_a121254 PowerSeries

def G (n : ℕ) (s t : Pair) (d : ℕ) : ℕ := (walks n s).count (t, d)

theorem step (n : ℕ) (s t : Pair) (d : ℕ) :
    G (n+1) s t d =
      ((unitSteps s).map (fun u => if u.2 ≤ d then G n u.1 t (d - u.2) else 0)).sum := by
  unfold G
  rw [show walks (n+1) s = (unitSteps s).flatMap fun u =>
    (walks n u.1).map fun v => (v.1, u.2 + v.2) from rfl]
  rw [List.count_flatMap]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply]
  split_ifs with h
  · have hinj : Function.Injective (fun v : Pair × ℕ => (v.1, u.2 + v.2)) := by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext hab.1 (by omega)
    have e : ((t, d) : Pair × ℕ) = (fun v : Pair × ℕ => (v.1, u.2 + v.2)) (t, d - u.2) := by
      simp only [Prod.mk.injEq, true_and]; omega
    rw [e, List.count_map_of_injective _ _ hinj]
  · rw [List.count_eq_zero]
    intro hm
    obtain ⟨v, -, hv⟩ := List.mem_map.1 hm
    have := congrArg Prod.snd hv
    simp only at this
    omega

theorem zall (n : ℕ) (s t : Pair) (d : ℕ) (h : ∀ u ∈ unitSteps s, d < u.2)
    (h0 : s ≠ t ∨ d ≠ 0) : G n s t d = 0 := by
  cases n with
  | zero =>
    show List.count (t, d) [(s, 0)] = 0
    rw [List.count_eq_zero, List.mem_singleton, Prod.ext_iff]
    rintro ⟨h1, h2⟩
    exact h0.elim (fun h' => h' h1.symm) (fun h' => h' h2)
  | succ n =>
    rw [step]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    have := h u hu
    rw [if_neg (by omega)]

theorem loopz (s : Pair) (hs : unitSteps s = [(s, 0)]) (n : ℕ) : G n s s 6 = 0 := by
  induction n with
  | zero =>
    show List.count (s, 6) [(s, 0)] = 0
    simp
  | succ n ih => rw [step, hs]; simp [ih]

set_option maxRecDepth 100000 in
theorem small_fact : ∀ s : Pair, s ≠ 0 → s ≠ 3 → s ≠ 12 → s ≠ 15 →
    unitSteps s = [(s, 0)] ∨ ∀ u ∈ unitSteps s, u.2 ≤ 6 →
      (∀ v ∈ unitSteps u.1, 6 - u.2 < v.2) ∧ (u.1 ≠ s ∨ 6 - u.2 ≠ 0) := by
  decide

theorem smallz (n : ℕ) (s : Pair) (h0 : s ≠ 0) (h3 : s ≠ 3) (h12 : s ≠ 12) (h15 : s ≠ 15) :
    G n s s 6 = 0 := by
  rcases small_fact s h0 h3 h12 h15 with hs | hs
  · exact loopz s hs n
  · cases n with
    | zero =>
      show List.count (s, 6) [(s, 0)] = 0
      simp
    | succ n =>
      rw [step]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      split_ifs with hle
      · exact zall n u.1 s (6 - u.2) (hs u hu hle).1 (hs u hu hle).2
      · rfl

theorem hsum (n : ℕ) :
    circuits n 6 = (G n 0 0 6 : ℤ) + G n 3 3 6 + G n 12 12 6 + G n 15 15 6 := by
  unfold circuits
  have hz : ∀ x ∈ (Finset.univ : Finset Pair), x ∉ ({0, 3, 12, 15} : Finset Pair) →
      (((walks n x).count (x, 6) : ℕ) : ℤ) = 0 := by
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have := smallz n x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    simp only [G] at this
    simp [this]
  rw [← Finset.sum_subset (Finset.subset_univ _) hz]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [G]
  ring

theorem U0 : unitSteps 0 = [((0 : Pair), 0), ((3 : Pair), 5), ((12 : Pair), 5), ((15 : Pair), 0),
    ((0 : Pair), 6), ((12 : Pair), 9), ((0 : Pair), 6), ((3 : Pair), 9), ((0 : Pair), 0)] := by
  decide
theorem U3 : unitSteps 3 = [((0 : Pair), 1), ((3 : Pair), 6), ((12 : Pair), 6), ((15 : Pair), 1),
    ((0 : Pair), 5), ((3 : Pair), 8)] := by
  decide
theorem U12 : unitSteps 12 = [((0 : Pair), 1), ((3 : Pair), 6), ((12 : Pair), 6),
    ((15 : Pair), 1), ((0 : Pair), 5), ((12 : Pair), 8)] := by
  decide
theorem U15 : unitSteps 15 = [((0 : Pair), 0), ((3 : Pair), 5), ((12 : Pair), 5),
    ((15 : Pair), 0)] := by
  decide

def U (k : ℕ) : ℤ := Nat.fib (2*k)
def V (k : ℕ) : ℤ := Nat.fib (2*k+1)

theorem hU (k : ℕ) : U (k+1) = U k + V k := by
  simp only [U, V]
  rw [show 2*(k+1) = 2*k+2 by ring, Nat.fib_add_two]
  push_cast; ring

theorem hV (k : ℕ) : V (k+1) = U k + 2 * V k := by
  simp only [U, V]
  rw [show 2*(k+1)+1 = 2*k+1+2 by ring, Nat.fib_add_two,
    show 2*k+1+1 = 2*k+2 by ring, Nat.fib_add_two]
  push_cast; ring

theorem U0v : U 0 = 0 := by simp [U]
theorem V0v : V 0 = 1 := by simp [V]
theorem U1v : U 1 = 1 := by simp [U]
theorem V1v : V 1 = 2 := by simp [V, Nat.fib_add_two]

-- target 0
theorem r1 (n : ℕ) : G (n+1) 0 0 0 = 2 * G n 0 0 0 + G n 15 0 0 := by
  rw [step, U0]; norm_num; ring
theorem r2 (n : ℕ) : G (n+1) 15 0 0 = G n 0 0 0 + G n 15 0 0 := by
  rw [step, U15]; norm_num
theorem r3 (n : ℕ) : G (n+1) 3 0 1 = G n 0 0 0 + G n 15 0 0 := by
  rw [step, U3]; norm_num
theorem r4 (n : ℕ) : G (n+1) 12 0 1 = G n 0 0 0 + G n 15 0 0 := by
  rw [step, U12]; norm_num
theorem r5 (n : ℕ) : G (n+1) 0 0 6 =
    2 * G n 0 0 6 + 2 * G n 0 0 0 + G n 3 0 1 + G n 12 0 1 + G n 15 0 6 := by
  rw [step, U0]; norm_num; ring
theorem r6 (n : ℕ) : G (n+1) 15 0 6 = G n 0 0 6 + G n 3 0 1 + G n 12 0 1 + G n 15 0 6 := by
  rw [step, U15]; norm_num; ring

theorem cA (n : ℕ) : (G n 0 0 0 : ℤ) = V n ∧ (G n 15 0 0 : ℤ) = U n := by
  induction n with
  | zero => rw [U0v, V0v]; constructor <;> decide
  | succ n ih =>
    rw [r1, r2, hU, hV]; push_cast; rw [ih.1, ih.2]; constructor <;> ring

theorem cB (n : ℕ) : (G n 3 0 1 : ℤ) = U n ∧ (G n 12 0 1 : ℤ) = U n := by
  cases n with
  | zero => rw [U0v]; constructor <;> decide
  | succ n => rw [r3, r4, hU]; push_cast; rw [(cA n).1, (cA n).2]; constructor <;> ring

theorem cC (n : ℕ) :
    5 * (G n 0 0 6 : ℤ) = 8 * n * V n - 4 * n * U n - 2 * U n ∧
    5 * (G n 15 0 6 : ℤ) = -4 * n * V n + 12 * n * U n - 4 * U n := by
  induction n with
  | zero => rw [U0v, V0v]; constructor <;> decide
  | succ n ih =>
    rw [r5, r6, hU, hV]; push_cast
    constructor
    · linear_combination 2 * ih.1 + ih.2 + 10 * (cA n).1 + 5 * (cB n).1 + 5 * (cB n).2
    · linear_combination ih.1 + ih.2 + 5 * (cB n).1 + 5 * (cB n).2

-- target 15
theorem s1 (n : ℕ) : G (n+1) 0 15 0 = 2 * G n 0 15 0 + G n 15 15 0 := by
  rw [step, U0]; norm_num; ring
theorem s2 (n : ℕ) : G (n+1) 15 15 0 = G n 0 15 0 + G n 15 15 0 := by
  rw [step, U15]; norm_num
theorem s3 (n : ℕ) : G (n+1) 3 15 1 = G n 0 15 0 + G n 15 15 0 := by
  rw [step, U3]; norm_num
theorem s4 (n : ℕ) : G (n+1) 12 15 1 = G n 0 15 0 + G n 15 15 0 := by
  rw [step, U12]; norm_num
theorem s5 (n : ℕ) : G (n+1) 0 15 6 =
    2 * G n 0 15 6 + 2 * G n 0 15 0 + G n 3 15 1 + G n 12 15 1 + G n 15 15 6 := by
  rw [step, U0]; norm_num; ring
theorem s6 (n : ℕ) : G (n+1) 15 15 6 =
    G n 0 15 6 + G n 3 15 1 + G n 12 15 1 + G n 15 15 6 := by
  rw [step, U15]; norm_num; ring

theorem dA (n : ℕ) : (G n 0 15 0 : ℤ) = U n ∧ (G n 15 15 0 : ℤ) = V n - U n := by
  induction n with
  | zero => rw [U0v, V0v]; constructor <;> decide
  | succ n ih =>
    rw [s1, s2, hU, hV]; push_cast; rw [ih.1, ih.2]; constructor <;> ring

theorem dB (n : ℕ) : (G (n+1) 3 15 1 : ℤ) = V (n+1) - U (n+1) ∧
    (G (n+1) 12 15 1 : ℤ) = V (n+1) - U (n+1) := by
  rw [s3, s4, hU, hV]; push_cast; rw [(dA n).1, (dA n).2]; constructor <;> ring

theorem dC (n : ℕ) :
    5 * (G (n+1) 0 15 6 : ℤ) = -4 * (n+1) * V (n+1) + 12 * (n+1) * U (n+1) - 4 * U (n+1) ∧
    5 * (G (n+1) 15 15 6 : ℤ) =
      12 * (n+1) * V (n+1) - 10 * V (n+1) - 16 * (n+1) * U (n+1) + 12 * U (n+1) := by
  induction n with
  | zero => rw [U1v, V1v]; constructor <;> decide
  | succ n ih =>
    rw [s5 (n+1), s6 (n+1), hU (n+1), hV (n+1)]; push_cast
    constructor
    · linear_combination 2 * ih.1 + ih.2 + 10 * (dA (n+1)).1 + 5 * (dB n).1 + 5 * (dB n).2
    · linear_combination ih.1 + ih.2 + 5 * (dB n).1 + 5 * (dB n).2

-- target 3
theorem t1 (n : ℕ) : G (n+1) 3 3 0 = 0 ∧ G (n+1) 12 3 0 = 0 := by
  constructor
  · rw [step, U3]; norm_num
  · rw [step, U12]; norm_num
theorem t2 (n : ℕ) : G (n+1) 0 3 5 = 2 * G n 0 3 5 + G n 3 3 0 + G n 12 3 0 + G n 15 3 5 := by
  rw [step, U0]; norm_num; ring
theorem t3 (n : ℕ) : G (n+1) 15 3 5 = G n 0 3 5 + G n 3 3 0 + G n 12 3 0 + G n 15 3 5 := by
  rw [step, U15]; norm_num; ring
theorem t4 (n : ℕ) : G n 0 3 1 = 0 ∧ G n 15 3 1 = 0 := by
  induction n with
  | zero => constructor <;> decide
  | succ n ih =>
    constructor
    · rw [step, U0]; norm_num; omega
    · rw [step, U15]; norm_num; omega
theorem t5 (n : ℕ) : G (n+1) 3 3 6 =
    G n 0 3 5 + G n 3 3 0 + G n 12 3 0 + G n 15 3 5 + G n 0 3 1 := by
  rw [step, U3]; norm_num; ring
theorem tB (n : ℕ) : (G (n+1) 0 3 5 : ℤ) = U (n+1) ∧ (G (n+1) 15 3 5 : ℤ) = V (n+1) - U (n+1) := by
  induction n with
  | zero => rw [U1v, V1v]; constructor <;> decide
  | succ n ih =>
    rw [t2 (n+1), t3 (n+1), (t1 n).1, (t1 n).2, hU (n+1), hV (n+1)]; push_cast; rw [ih.1, ih.2]
    constructor <;> ring
theorem tC (n : ℕ) : (G (n+1) 3 3 6 : ℤ) = V (n+1) - U (n+1) := by
  cases n with
  | zero => rw [U1v, V1v]; decide
  | succ n =>
    rw [t5, (t1 n).1, (t1 n).2, (t4 (n+1)).1, hU (n+1), hV (n+1)]; push_cast
    rw [(tB n).1, (tB n).2]; ring

-- target 12
theorem w1 (n : ℕ) : G (n+1) 3 12 0 = 0 ∧ G (n+1) 12 12 0 = 0 := by
  constructor
  · rw [step, U3]; norm_num
  · rw [step, U12]; norm_num
theorem w2 (n : ℕ) : G (n+1) 0 12 5 =
    2 * G n 0 12 5 + G n 3 12 0 + G n 12 12 0 + G n 15 12 5 := by
  rw [step, U0]; norm_num; ring
theorem w3 (n : ℕ) : G (n+1) 15 12 5 = G n 0 12 5 + G n 3 12 0 + G n 12 12 0 + G n 15 12 5 := by
  rw [step, U15]; norm_num; ring
theorem w4 (n : ℕ) : G n 0 12 1 = 0 ∧ G n 15 12 1 = 0 := by
  induction n with
  | zero => constructor <;> decide
  | succ n ih =>
    constructor
    · rw [step, U0]; norm_num; omega
    · rw [step, U15]; norm_num; omega
theorem w5 (n : ℕ) : G (n+1) 12 12 6 =
    G n 0 12 5 + G n 3 12 0 + G n 12 12 0 + G n 15 12 5 + G n 0 12 1 := by
  rw [step, U12]; norm_num; ring
theorem wB (n : ℕ) : (G (n+1) 0 12 5 : ℤ) = U (n+1) ∧
    (G (n+1) 15 12 5 : ℤ) = V (n+1) - U (n+1) := by
  induction n with
  | zero => rw [U1v, V1v]; constructor <;> decide
  | succ n ih =>
    rw [w2 (n+1), w3 (n+1), (w1 n).1, (w1 n).2, hU (n+1), hV (n+1)]; push_cast; rw [ih.1, ih.2]
    constructor <;> ring
theorem wC (n : ℕ) : (G (n+1) 12 12 6 : ℤ) = V (n+1) - U (n+1) := by
  cases n with
  | zero => rw [U1v, V1v]; decide
  | succ n =>
    rw [w5, (w1 n).1, (w1 n).2, (w4 (n+1)).1, hU (n+1), hV (n+1)]; push_cast
    rw [(wB n).1, (wB n).2]; ring

theorem csucc (n : ℕ) : circuits (n+1) 6 = 4 * ((n : ℤ) + 1) * V n := by
  rw [hsum]
  have h1 := (cC (n+1)).1
  have h2 := (dC n).2
  have h3 := tC n
  have h4 := wC n
  have hv : V n = V (n+1) - U (n+1) := by rw [hU, hV]; ring
  push_cast at h1
  rw [hv]
  have h5 : 5 * ((G (n+1) 0 0 6 : ℤ) + G (n+1) 3 3 6 + G (n+1) 12 12 6 + G (n+1) 15 15 6) =
      5 * (4 * ((n : ℤ) + 1) * (V (n+1) - U (n+1))) := by
    linear_combination h1 + h2 + 5 * h3 + 5 * h4
  linarith

theorem c0 : circuits 0 6 = 0 := by rw [hsum]; decide

theorem hc (n : ℕ) : circuits n 6 = formula 1 n := by
  cases n with
  | zero => rw [c0]; rfl
  | succ n => rw [csucc]; rfl

theorem binom : ∀ m r : ℕ,
    ∑ j ∈ Finset.range (m+1), m.choose j * Nat.fib (j + r) = Nat.fib (2*m + r) := by
  intro m
  induction m with
  | zero => intro r; simp
  | succ m ih =>
    intro r
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_succ_succ', add_mul, Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.range (m+1), m.choose j * Nat.fib (j + 1 + r) =
        Nat.fib (2*m + (r+1)) := by
      rw [← ih (r+1)]
      exact Finset.sum_congr rfl (fun j _ => by rw [show j + 1 + r = j + (r+1) by ring])
    have h2 := Finset.sum_range_succ' (fun j => m.choose j * Nat.fib (j + r)) (m+1)
    rw [Finset.sum_range_succ, Nat.choose_succ_self, zero_mul, add_zero, ih r] at h2
    simp only [Nat.choose_zero_right, one_mul, zero_add] at h2 ⊢
    rw [h1, show 2*(m+1) + r = (2*m + r) + 2 by ring, Nat.fib_add_two,
      show 2*m + (r+1) = 2*m + r + 1 by ring]
    omega

theorem wf (n : ℕ) : weightedFib (n+1) = (n+1) * Nat.fib (2*n+1) := by
  unfold weightedFib
  rw [Finset.sum_range_succ']
  simp only [mul_zero, zero_mul, add_zero]
  rw [← binom n 1, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by rw [← Nat.add_one_mul_choose_eq]; ring)

theorem conj1 (n : ℕ) : difference (fun m => circuits m 6) n = 0 := by
  simp only [difference]
  rcases n with _ | m
  · rw [c0, show (0:ℕ) + 4 = 3 + 1 from rfl, show (0:ℕ) + 3 = 2 + 1 from rfl,
      show (0:ℕ) + 2 = 1 + 1 from rfl, show (0:ℕ) + 1 = 0 + 1 from rfl,
      csucc, csucc, csucc, csucc]
    simp only [V]
    norm_num [Nat.fib_add_two]
  · rw [show m + 1 + 4 = (m + 1 + 1 + 1 + 1) + 1 from rfl,
      show m + 1 + 3 = (m + 1 + 1 + 1) + 1 from rfl,
      show m + 1 + 2 = (m + 1 + 1) + 1 from rfl, show m + 1 + 1 = (m + 1) + 1 from rfl,
      csucc, csucc, csucc, csucc, csucc]
    simp only [hU, hV]
    push_cast
    ring

theorem Q_eq : ((1 - 3 * X + X^2)^2 : S) =
    1 - C 6 * X^1 + C 11 * X^2 - C 6 * X^3 + X^4 := by
  simp only [map_ofNat]
  ring

theorem R_eq : (4 * X * (1 - 2 * X + 2 * X^2) : S) = C 4 * X^1 - C 8 * X^2 + C 8 * X^3 := by
  simp only [map_ofNat]
  ring

theorem cv (k : ℕ) : k < 4 → circuits k 6 = [0, 4, 16, 60].getD k 0 := by
  intro hk
  interval_cases k
  · exact c0
  all_goals (rw [csucc]; simp only [V]; norm_num [Nat.fib_add_two])

theorem conj2 : series 6 * (1 - 3 * X + X^2)^2 = 4 * X * (1 - 2 * X + 2 * X^2) := by
  rw [Q_eq, R_eq]
  ext k
  simp only [series, mul_sub, mul_add, mul_one, map_sub, map_add,
    mul_left_comm (mk _) (C _), coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_C]
  rcases Nat.lt_or_ge k 4 with h | h
  · interval_cases k <;> simp [cv] <;> norm_num [cv]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    have := conj1 j
    simp only [difference] at this
    simp only [show 1 ≤ j + 4 by omega, show 2 ≤ j + 4 by omega, show 3 ≤ j + 4 by omega,
      show 4 ≤ j + 4 by omega, if_true, show j + 4 ≠ 1 by omega, show j + 4 ≠ 2 by omega,
      show j + 4 ≠ 3 by omega, if_false, show j + 4 - 1 = j + 3 by omega,
      show j + 4 - 2 = j + 2 by omega, show j + 4 - 3 = j + 1 by omega,
      show j + 4 - 4 = j by omega, show j + 3 ≠ 0 by omega, show j + 2 ≠ 0 by omega,
      show j + 1 ≠ 0 by omega]
    linarith

theorem conj4 (n : ℕ) : circuits n 6 = 4 * (weightedFib n : ℤ) := by
  cases n with
  | zero => rw [c0]; simp [weightedFib]
  | succ n => rw [csucc, wf]; push_cast; simp only [V]; ring

theorem thm : type_of% @OMA.S_oeis_a121254.main :=
  ⟨conj1, conj2, funext hc, conj4⟩

end OMA.A121254proof

theorem OMA.solution : type_of% @OMA.S_oeis_a121254.main := OMA.A121254proof.thm
