/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import CoherentPrevisionChoquetGap.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Finite-Range Credal-Choquet Upper Bound

Proves the finite-range upper bound
`lowerPrevision M f - choquetIntegral (lowerProb M) f ≤ ((k - 2) / (k - 1)) ^ (k - 1) < exp (-1)`
for every credal set `M` on `Fin n` (`n ≥ 2`) and unit-range gamble `f : Fin n → ℝ` taking at
most `k ≥ 2` distinct values, together with its specialization `k = n`.

The underlying scalar stopping curve `((k - 2) / (k - 1)) ^ (k - 1)` matches Hill and Kertz
(1983) for optimal stopping of uniformly bounded random variables; the proof combines a uniform
`max x (v i)` staircase decomposition with integer-exponent AM-GM (proved via
`Real.add_one_le_exp`) and establishes the strict `1 / e` bound via `Real.add_one_lt_exp`.
-/

@[expose] public section

namespace CoherentPrevisionChoquetGap

/-! ### Integer-exponent AM-GM and the Hill-Kertz scalar curve -/

/-- Integer-exponent AM-GM inequality on `Fin m` (`m ≥ 1`), proved directly from
`Real.add_one_le_exp` without fractional powers. -/
theorem prod_le_mean_pow {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∏ i : Fin m, a i ≤ ((∑ i : Fin m, a i) / (m : ℝ)) ^ m := by
  set μ : ℝ := (∑ i : Fin m, a i) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_nn : 0 ≤ ∑ i : Fin m, a i := Finset.sum_nonneg fun i _ => ha i
  have hμ_nn : 0 ≤ μ := div_nonneg hsum_nn hm_pos.le
  rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
  · have hsum0 : ∑ i : Fin m, a i = 0 := by
      have : (∑ i : Fin m, a i) / (m : ℝ) = 0 := hμ0.symm
      exact (div_eq_zero_iff.mp this).resolve_right hm_pos.ne'
    have hall0 : ∀ i : Fin m, a i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ha j).mp hsum0 i (Finset.mem_univ i)
    have hprod0 : ∏ i : Fin m, a i = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) (hall0 ⟨0, hm⟩)
    rw [hprod0, ← hμ0, zero_pow hm.ne']
  · have hstep : ∀ i : Fin m, a i / μ ≤ Real.exp (a i / μ - 1) := fun i => by
      linarith [Real.add_one_le_exp (a i / μ - 1)]
    have hprod_aux : ∀ s : Finset (Fin m),
        ∏ i ∈ s, (a i / μ) ≤ ∏ i ∈ s, Real.exp (a i / μ - 1) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        exact mul_le_mul (hstep x) ih
          (Finset.prod_nonneg fun i _ => div_nonneg (ha i) hμ_pos.le)
          (Real.exp_pos _).le
    have hprod : ∏ i : Fin m, (a i / μ) ≤ ∏ i : Fin m, Real.exp (a i / μ - 1) :=
      hprod_aux Finset.univ
    rw [← Real.exp_sum] at hprod
    have hsum_eq : ∑ i : Fin m, a i = μ * (m : ℝ) := by
      dsimp only [μ]
      field_simp [hm_pos.ne']
    have hsum0 : ∑ i : Fin m, (a i / μ - 1) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hdiv_sum : ∑ i : Fin m, (a i / μ) = (∑ i : Fin m, a i) / μ := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [hdiv_sum, hsum_eq, mul_div_cancel_left₀ _ hμ_pos.ne', sub_self]
    rw [hsum0, Real.exp_zero] at hprod
    have hdiv : ∏ i : Fin m, (a i / μ) = (∏ i : Fin m, a i) / μ ^ m := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hdiv, div_le_one (pow_pos hμ_pos m)] at hprod
    exact hprod

/-- Double AM-GM bound: for `r ≥ 1`, `x > 0`, and positive ratios `ρ : Fin r → ℝ` with
`x ≤ ∏ j, ρ j`, we have `x * (r - ∑ j, ρ j) ≤ (r / (r + 1)) ^ (r + 1)`. -/
theorem hill_kertz_amgm {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x)
    (ρ : Fin r → ℝ) (hρ : ∀ j, 0 < ρ j) (hprod : x ≤ ∏ j : Fin r, ρ j) :
    x * ((r : ℝ) - ∑ j : Fin r, ρ j) ≤ ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1) := by
  have hr_pos_nat : 0 < r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos_nat
  set s : ℝ := (∑ j : Fin r, ρ j) / (r : ℝ)
  have hsum_eq : ∑ j : Fin r, ρ j = (r : ℝ) * s := by
    dsimp only [s]
    field_simp [hr_pos.ne']
  have hs_pos : 0 < s := by
    refine div_pos ?_ hr_pos
    exact Finset.sum_pos (fun j _ => hρ j) ⟨⟨0, hr_pos_nat⟩, Finset.mem_univ _⟩
  have hx_le : x ≤ s ^ r := hprod.trans (prod_le_mean_pow hr_pos_nat ρ fun j => (hρ j).le)
  by_cases hs1 : 1 ≤ s
  · have hnonpos : x * ((r : ℝ) - ∑ j : Fin r, ρ j) ≤ 0 := by
      rw [hsum_eq]
      have hsub : (r : ℝ) - (r : ℝ) * s ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos hx.le hsub
    have hrhs_nn : 0 ≤ ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1) :=
      pow_nonneg (div_nonneg hr_pos.le (by linarith)) _
    exact hnonpos.trans hrhs_nn
  · push Not at hs1
    have h1ms : 0 < 1 - s := by linarith
    have hmul : x * ((r : ℝ) - ∑ j : Fin r, ρ j) ≤ s ^ r * ((r : ℝ) * (1 - s)) := by
      rw [hsum_eq]
      have hfac : (r : ℝ) - (r : ℝ) * s = (r : ℝ) * (1 - s) := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right hx_le (mul_pos hr_pos h1ms).le
    let a : Fin (r + 1) → ℝ := Fin.snoc (fun _ : Fin r => s) ((r : ℝ) * (1 - s))
    have ha_nn : ∀ j : Fin (r + 1), 0 ≤ a j := by
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [a, Fin.snoc_last]
        exact (mul_pos hr_pos h1ms).le
      · simp only [a, Fin.snoc_castSucc]
        exact hs_pos.le
    have hprod_a : ∏ j : Fin (r + 1), a j = s ^ r * ((r : ℝ) * (1 - s)) := by
      rw [Fin.prod_univ_castSucc]
      simp only [a, Fin.snoc_castSucc, Fin.snoc_last, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hsum_a : ∑ j : Fin (r + 1), a j = (r : ℝ) := by
      rw [Fin.sum_univ_castSucc]
      simp only [a, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    have hamgm := prod_le_mean_pow (Nat.succ_pos r) a ha_nn
    rw [hprod_a, hsum_a, Nat.cast_succ] at hamgm
    exact hmul.trans hamgm

theorem hill_kertz_step_mono (r : ℕ) :
    ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1) ≤
      (((r + 1 : ℕ) : ℝ) / (((r + 1 : ℕ) : ℝ) + 1)) ^ (r + 2) := by
  let c : ℝ := (r : ℝ) / ((r : ℝ) + 1)
  have hc_nn : 0 ≤ c := div_nonneg (Nat.cast_nonneg r) (by positivity)
  let a : Fin (r + 2) → ℝ := Fin.snoc (fun _ : Fin (r + 1) => c) (1 : ℝ)
  have ha_nn : ∀ j : Fin (r + 2), 0 ≤ a j := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [a]
    · simpa [a] using hc_nn
  have hprod_a : ∏ j : Fin (r + 2), a j = c ^ (r + 1) := by
    rw [Fin.prod_univ_castSucc]
    simp [a]
  have hsum_a : ∑ j : Fin (r + 2), a j = ((r + 1 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [a, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
    dsimp only [c]
    have hne : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  have hamgm := prod_le_mean_pow (Nat.succ_pos (r + 1)) a ha_nn
  rw [hprod_a, hsum_a] at hamgm
  simpa [c, Nat.cast_succ, add_assoc] using hamgm

theorem hill_kertz_mono {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hle : k₁ ≤ k₂) :
    (((k₁ : ℝ) - 2) / ((k₁ : ℝ) - 1)) ^ (k₁ - 1) ≤
      (((k₂ : ℝ) - 2) / ((k₂ : ℝ) - 1)) ^ (k₂ - 1) := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hstep := hill_kertz_step_mono (m - 2)
    have h1 : (((m - 2 : ℕ) : ℝ) / (((m - 2 : ℕ) : ℝ) + 1)) ^ ((m - 2) + 1) =
        (((m : ℝ) - 2) / ((m : ℝ) - 1)) ^ (m - 1) := by
      have hm2 : 2 ≤ m := le_trans hk₁ hm
      have hcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
        rw [Nat.cast_sub hm2]; norm_num
      have hexp : m - 2 + 1 = m - 1 := by omega
      rw [hcast, hexp]
      ring_nf
    have h2 : ((((m - 2 + 1 : ℕ) : ℝ) / ((((m - 2 + 1 : ℕ) : ℝ) + 1))) ^ ((m - 2) + 2)) =
        ((((m + 1 : ℕ) : ℝ) - 2) / (((m + 1 : ℕ) : ℝ) - 1)) ^ ((m + 1) - 1) := by
      have hm2 : 2 ≤ m := le_trans hk₁ hm
      have hcast : ((m - 2 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - 2 := by
        have : m - 2 + 1 = m - 1 := by omega
        rw [this, Nat.cast_sub (by omega : 1 ≤ m)]
        push_cast
        ring
      have hexp : m - 2 + 2 = (m + 1) - 1 := by omega
      rw [hcast, hexp]
      ring_nf
    rw [h1, h2] at hstep
    exact ih.trans hstep

theorem hill_kertz_lt_inv_exp {k : ℕ} (hk : 2 ≤ k) :
    (((k : ℝ) - 2) / ((k : ℝ) - 1)) ^ (k - 1) < Real.exp (-1) := by
  by_cases hk2 : k = 2
  · subst hk2
    have h0 : (((2 : ℕ) : ℝ) - 2) / (((2 : ℕ) : ℝ) - 1) = 0 := by norm_num
    rw [h0, zero_pow (by omega : 2 - 1 ≠ 0)]
    exact Real.exp_pos (-1)
  · have hk3 : 3 ≤ k := by omega
    set m : ℕ := k - 1
    have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hbase_eq : (((k : ℝ) - 2) / ((k : ℝ) - 1)) = 1 + (-1 / (m : ℝ)) := by
      have hkcast : (m : ℝ) = (k : ℝ) - 1 := by
        dsimp only [m]; rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
      rw [hkcast]
      have hne : (k : ℝ) - 1 ≠ 0 := by linarith [show (3 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk3]
      field_simp [hne]
      ring
    have hbase_nn : 0 ≤ 1 + (-1 / (m : ℝ)) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have : 1 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hm1
      rw [neg_div]
      linarith
    have hlt_exp : 1 + (-1 / (m : ℝ)) < Real.exp (-1 / (m : ℝ)) := by
      have hne : (-1 / (m : ℝ)) ≠ 0 := by
        exact div_ne_zero (by norm_num) hm_pos.ne'
      linarith [Real.add_one_lt_exp hne]
    rw [hbase_eq]
    have hpow := pow_lt_pow_left₀ hlt_exp hbase_nn (by omega : m ≠ 0)
    have hexp_pow : (Real.exp (-1 / (m : ℝ))) ^ m = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hm_pos.ne']
    rw [hexp_pow] at hpow
    exact hpow

/-! ### Uniform `max x (v i)` staircase upper bound -/

lemma sum_telescope_fin {r : ℕ} (g : Fin (r + 1) → ℝ) :
    ∑ j : Fin r, (g j.succ - g j.castSucc) = g (Fin.last r) - g 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (fun i : Fin (r + 1) => g i.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at ih'
    rw [ih']
    simp only [Fin.succ_last]
    ring

lemma prod_telescope_fin {r : ℕ} (w : Fin (r + 1) → ℝ) (hw : ∀ i, w i ≠ 0) :
    ∏ j : Fin r, (w j.castSucc / w j.succ) = w 0 / w (Fin.last r) := by
  induction r with
  | zero => simp [div_self (hw 0)]
  | succ r ih =>
    rw [Fin.prod_univ_castSucc]
    have ih' := ih (fun i : Fin (r + 1) => w i.castSucc) (fun i => hw i.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at ih'
    rw [ih']
    simp only [Fin.succ_last]
    have hne := hw (Fin.last r).castSucc
    field_simp [hne, hw (Fin.last (r + 1))]

/-- The staircase proof treats `v₁ ≤ x` and `x < v₁` together using
`w_j = max x (v_{j+1})` for `0 ≤ j < m`. -/
theorem staircase_gap_le {m : ℕ} (hm : 1 ≤ m) (v : Fin (m + 1) → ℝ)
    (hv_mono : StrictMono v) (hv0 : v 0 = 0) (hvlast : v (Fin.last m) = 1)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (S : Fin m → ℝ) (hS0 : ∀ i, 0 ≤ S i) (hS1 : ∀ i, S i ≤ 1)
    (hMarkov : ∀ i : Fin m, v i.succ * S i ≤ x) :
    (∑ i : Fin m, (v i.succ - v i.castSucc) * S i) - x ≤
      (((m : ℝ) - 1) / (m : ℝ)) ^ m := by
  have hrhs_nn : 0 ≤ (((m : ℝ) - 1) / (m : ℝ)) ^ m :=
    pow_nonneg (div_nonneg (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]) (by positivity)) _
  -- Case 1: `m = 1`
  by_cases hm1 : m = 1
  · subst hm1
    have hsum : ∑ i : Fin 1, (v i.succ - v i.castSucc) * S i = S 0 := by
      simp only [Fin.sum_univ_one]
      have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
      have h0 : (0 : Fin 1).castSucc = 0 := rfl
      rw [h1, h0, hvlast, hv0]
      ring
    have hS0x : S 0 ≤ x := by
      have hm0 := hMarkov 0
      have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [h1, hvlast, one_mul] at hm0
      exact hm0
    rw [hsum]
    have : ((((1 : ℕ) : ℝ) - 1) / ((1 : ℕ) : ℝ)) ^ 1 = 0 := by norm_num
    rw [this]
    linarith
  have hm2 : 2 ≤ m := by omega
  -- Case 2: `x = 0`
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · have hall0 : ∀ i : Fin m, S i = 0 := by
      intro i
      have hv_pos : 0 < v i.succ := by
        rw [← hv0]
        exact hv_mono (Fin.succ_pos i)
      have hle := hMarkov i
      nlinarith [hS0 i]
    have hsum0 : ∑ i : Fin m, (v i.succ - v i.castSucc) * S i = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hall0 i, mul_zero]
    linarith
  -- Case 3: `x = 1`
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
  · have hsum_le : ∑ i : Fin m, (v i.succ - v i.castSucc) * S i ≤
        ∑ i : Fin m, (v i.succ - v i.castSucc) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hdiff_nn : 0 ≤ v i.succ - v i.castSucc :=
        sub_nonneg.mpr (hv_mono.monotone (Fin.castSucc_le_succ i))
      nlinarith [hS1 i]
    rw [sum_telescope_fin v, hvlast, hv0] at hsum_le
    linarith
  -- Main case: `m ≥ 2` and `0 < x < 1`
  -- Split `m = r + 1` with `r = m - 1 ≥ 1`
  set r : ℕ := m - 1
  have hr : 1 ≤ r := by omega
  have hrm : r + 1 = m := by omega
  -- Define `w : Fin (r + 1) → ℝ` by `w j = max x (v ⟨j.1 + 1, _⟩)`
  let w : Fin (r + 1) → ℝ := fun j => max x (v ⟨j.1 + 1, by omega⟩)
  have hw_pos : ∀ j : Fin (r + 1), 0 < w j := fun j => lt_of_lt_of_le hx_pos (le_max_left _ _)
  have hw_last : w (Fin.last r) = 1 := by
    have hidx : (⟨(Fin.last r).1 + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by
      ext; simp [r]; omega
    simp only [w, hidx, hvlast, max_eq_right hx_lt1.le]
  -- Split `∑ i : Fin m` into `i = 0` and `i = j.succ` (`j : Fin r`)
  have hsum_split :
      ∑ i : Fin m, (v i.succ - v i.castSucc) * S i =
        (v ⟨1, by omega⟩ - v 0) * S ⟨0, by omega⟩ +
          ∑ j : Fin r,
            (v ⟨j.1 + 2, by omega⟩ - v ⟨j.1 + 1, by omega⟩) * S ⟨j.1 + 1, by omega⟩ := by
    have heq := Fin.sum_univ_succ (n := r)
      (fun i : Fin (r + 1) =>
        (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩) * S ⟨i.1, by omega⟩)
    have hcast :
        ∑ i : Fin m, (v i.succ - v i.castSucc) * S i =
          ∑ i : Fin (r + 1),
            (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩) * S ⟨i.1, by omega⟩ := by
      refine Finset.sum_equiv (finCongr hrm.symm) (by intro; simp) ?_
      intro i _
      rfl
    rw [hcast, heq]
    rfl
  -- Bound on `i = 0` term: `(v 1 - v 0) * S 0 ≤ min x (v 1)`
  have hterm0 : (v ⟨1, by omega⟩ - v 0) * S ⟨0, by omega⟩ ≤ min x (v ⟨1, by omega⟩) := by
    rw [hv0, sub_zero]
    have hv1_nn : 0 ≤ v ⟨1, by omega⟩ := by
      rw [← hv0]; exact (hv_mono (by simp [Fin.lt_def])).le
    refine le_min ?_ ?_
    · exact hMarkov ⟨0, by omega⟩
    · nlinarith [hS1 ⟨0, by omega⟩]
  -- Bound on each `j : Fin r` term:
  -- `(v (j+2) - v (j+1)) * S (j+1) ≤ (min x (v (j+2)) - min x (v (j+1))) + x * (1 - w j.castSucc / w j.succ)`
  have hterm_j : ∀ j : Fin r,
      (v ⟨j.1 + 2, by omega⟩ - v ⟨j.1 + 1, by omega⟩) * S ⟨j.1 + 1, by omega⟩ ≤
        (min x (v ⟨j.1 + 2, by omega⟩) - min x (v ⟨j.1 + 1, by omega⟩)) +
          x * (1 - w j.castSucc / w j.succ) := by
    intro j
    set a := v ⟨j.1 + 1, by omega⟩
    set b := v ⟨j.1 + 2, by omega⟩
    have hab : a ≤ b := hv_mono.monotone (by simp [Fin.le_def])
    have hsplit : b - a = (min x b - min x a) + (max x b - max x a) := by
      linarith [min_add_max x a, min_add_max x b]
    have hmin_nn : 0 ≤ min x b - min x a := sub_nonneg.mpr (min_le_min_left x hab)
    have hmax_nn : 0 ≤ max x b - max x a := sub_nonneg.mpr (max_le_max_left x hab)
    have hpart1 : (min x b - min x a) * S ⟨j.1 + 1, by omega⟩ ≤ min x b - min x a := by
      nlinarith [hS1 ⟨j.1 + 1, by omega⟩]
    have hpart2 : (max x b - max x a) * S ⟨j.1 + 1, by omega⟩ ≤ x * (1 - max x a / max x b) := by
      by_cases hbx : b ≤ x
      · have hax : a ≤ x := hab.trans hbx
        rw [max_eq_left hbx, max_eq_left hax, sub_self, zero_mul, div_self hx_pos.ne', sub_self,
          mul_zero]
      · push Not at hbx
        have hmb : max x b = b := max_eq_right hbx.le
        have hb_pos : 0 < b := lt_trans hx_pos hbx
        have hSj : S ⟨j.1 + 1, by omega⟩ ≤ x / b := by
          rw [le_div_iff₀ hb_pos]
          have hm_j := hMarkov ⟨j.1 + 1, by omega⟩
          simpa [b, mul_comm] using hm_j
        rw [hmb]
        have hmul_le : (b - max x a) * S ⟨j.1 + 1, by omega⟩ ≤ (b - max x a) * (x / b) :=
          mul_le_mul_of_nonneg_left hSj (by rw [← hmb]; exact hmax_nn)
        have heq : (b - max x a) * (x / b) = x * (1 - max x a / b) := by
          field_simp [hb_pos.ne']
        linarith
    have hw_c : w j.castSucc = max x a := rfl
    have hw_s : w j.succ = max x b := rfl
    rw [hw_c, hw_s, hsplit, add_mul]
    exact add_le_add hpart1 hpart2
  -- Sum over `j : Fin r` and telescope the `min` part to `x`
  have hsum_j :
      ∑ j : Fin r, (v ⟨j.1 + 2, by omega⟩ - v ⟨j.1 + 1, by omega⟩) * S ⟨j.1 + 1, by omega⟩ ≤
        (∑ j : Fin r, (min x (v ⟨j.1 + 2, by omega⟩) - min x (v ⟨j.1 + 1, by omega⟩))) +
          ∑ j : Fin r, x * (1 - w j.castSucc / w j.succ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hterm_j j
  have htel_min :
      min x (v ⟨1, by omega⟩) +
        ∑ j : Fin r, (min x (v ⟨j.1 + 2, by omega⟩) - min x (v ⟨j.1 + 1, by omega⟩)) = x := by
    have htel := sum_telescope_fin (fun j : Fin (r + 1) => min x (v ⟨j.1 + 1, by omega⟩))
    have hidx0 : (⟨(0 : Fin (r + 1)).1 + 1, by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ := rfl
    have hidxL : (⟨(Fin.last r).1 + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by
      ext; simp [r]; omega
    simp only [hidx0, hidxL, hvlast, min_eq_left hx_lt1.le] at htel
    have hsum_eq :
        ∑ j : Fin r, (min x (v ⟨j.1 + 2, by omega⟩) - min x (v ⟨j.1 + 1, by omega⟩)) =
          x - min x (v ⟨1, by omega⟩) := htel
    linarith
  -- Apply `hill_kertz_amgm` to the ratios `ρ j = w j.castSucc / w j.succ`
  let ρ : Fin r → ℝ := fun j => w j.castSucc / w j.succ
  have hρ_pos : ∀ j : Fin r, 0 < ρ j := fun j => div_pos (hw_pos j.castSucc) (hw_pos j.succ)
  have hρ_prod : x ≤ ∏ j : Fin r, ρ j := by
    rw [prod_telescope_fin w (fun j => (hw_pos j).ne'), hw_last, div_one]
    exact le_max_left x _
  have hamgm := hill_kertz_amgm hr hx_pos ρ hρ_pos hρ_prod
  have hsum_ρ :
      ∑ j : Fin r, x * (1 - w j.castSucc / w j.succ) = x * ((r : ℝ) - ∑ j : Fin r, ρ j) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hrhs_eq : ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1) = (((m : ℝ) - 1) / (m : ℝ)) ^ m := by
    have hrcast : (r : ℝ) = (m : ℝ) - 1 := by
      dsimp only [r]; rw [Nat.cast_sub (by omega : 1 ≤ m)]; norm_num
    rw [hrcast, hrm]
    ring_nf
  rw [hsum_split]
  linarith [hterm0, hsum_j, htel_min, hsum_ρ, hamgm, hrhs_eq]

/-! ### Complementation identity for `choquetIntegral` -/

lemma sort_one_sub_eq {s : Finset ℝ} :
    (s.image (fun x => 1 - x)).sort (· ≤ ·) = ((s.sort (· ≤ ·)).map (fun x => 1 - x)).reverse := by
  refine list_eq_of_perm_of_pairwise_le ?_ (Finset.pairwise_sort _ _) ?_
  · have hinj : Function.Injective (fun x : ℝ => 1 - x) := fun a b h => by linarith
    have hnd2 : (((s.sort (· ≤ ·)).map (fun x => 1 - x)).reverse).Nodup :=
      List.nodup_reverse.mpr ((Finset.sort_nodup _ _).map hinj)
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd2]
    intro y
    simp only [Finset.mem_sort, Finset.mem_image, List.mem_reverse, List.mem_map]
  · rw [List.pairwise_reverse]
    exact (Finset.pairwise_sort s (· ≤ ·)).map (fun x => 1 - x) (fun _ _ h => by linarith)

lemma list_zipWith_sum_eq_fin_sum (g : ℝ → ℝ → ℝ) :
    ∀ (l : List ℝ), l ≠ [] →
      (match l with
       | [] => 0
       | v₀ :: vs => ((v₀ :: vs).zipWith g vs).sum) =
        ∑ i : Fin (l.length - 1),
          g (l.get ⟨i.1, by omega⟩) (l.get ⟨i.1 + 1, by omega⟩)
  | [], hl => absurd rfl hl
  | [v₀], _ => by simp
  | v₀ :: v₁ :: vs, _ => by
    have ih := list_zipWith_sum_eq_fin_sum g (v₁ :: vs) (List.cons_ne_nil v₁ vs)
    simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons] at ih ⊢
    change g v₀ v₁ + ((v₁ :: vs).zipWith g vs).sum =
      ∑ i : Fin (vs.length + 1),
        g ((v₀ :: v₁ :: vs).get ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          ((v₀ :: v₁ :: vs).get ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, Fin.val_succ, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ] at ih ⊢
    rw [ih]
    rfl

noncomputable def choquetListEval {n : ℕ} (P : Finset (Fin n) → ℝ) (f : Fin n → ℝ) : List ℝ → ℝ
  | [] => 0
  | v₀ :: vs =>
    v₀ * P Finset.univ +
      ((v₀ :: vs).zipWith
        (fun a b => (b - a) * P (Finset.univ.filter fun i => b ≤ f i))
        vs).sum

lemma choquetIntegral_list_eq_fin_sum {n : ℕ} (P : Finset (Fin n) → ℝ) (f : Fin n → ℝ)
    (l : List ℝ) (m : ℕ) (hlen : l.length = m + 1) :
    choquetListEval P f l =
      l.get ⟨0, by omega⟩ * P Finset.univ +
        ∑ j : Fin m,
          (l.get ⟨j.1 + 1, by omega⟩ - l.get ⟨j.1, by omega⟩) *
            P (Finset.univ.filter fun i => l.get ⟨j.1 + 1, by omega⟩ ≤ f i) := by
  have hne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hzip := list_zipWith_sum_eq_fin_sum
    (fun a b => (b - a) * P (Finset.univ.filter fun i => b ≤ f i)) l hne
  cases l with
  | nil => exact absurd rfl hne
  | cons v₀ vs =>
    simp only [choquetListEval] at hzip ⊢
    rw [hzip]
    congr 1
    have hsub : (v₀ :: vs).length - 1 = m := by omega
    refine Finset.sum_equiv (finCongr hsub) (by intro; simp) ?_
    intro j _
    rfl

/-- Normalized complementation identity: if `min f = 0`, `max f = 1`, `X = 1 - f`, and
`v₀ < v₁ < ... < vₘ` are the sorted distinct values of `X` (`v₀ = 0, vₘ = 1`), then
`choquetIntegral (lowerProb M) f = 1 - ∑ i : Fin m, (v_{i+1} - v_i) * S_i`, where
`S_i = sup_{p ∈ M} p(X ≥ v_{i+1})`. -/
theorem choquetIntegral_normalized_compl {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    {f : Fin n → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    (hmin : ∃ i, f i = 0) (hmax : ∃ i, f i = 1) :
    let X : Fin n → ℝ := fun i => 1 - f i
    let l : List ℝ := (Finset.univ.image X).sort (· ≤ ·)
    ∃ (m : ℕ) (_hm : 1 ≤ m) (hlen : l.length = m + 1),
      let v : Fin (m + 1) → ℝ := fun j => l.get ⟨j.1, by omega⟩
      StrictMono v ∧ v 0 = 0 ∧ v (Fin.last m) = 1 ∧
      m + 1 = (Finset.univ.image f).card ∧
      choquetIntegral (lowerProb M) f =
        1 - ∑ i : Fin m,
          (v i.succ - v i.castSucc) *
            sSup ((fun p : Fin n → ℝ =>
              ∑ ω ∈ Finset.univ.filter (fun ω => v i.succ ≤ X ω), p ω) '' M) := by
  intro X l
  have hX0 : 0 ∈ Finset.univ.image X := by
    obtain ⟨i, hi⟩ := hmax
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [X, hi]⟩
  have hX1 : 1 ∈ Finset.univ.image X := by
    obtain ⟨i, hi⟩ := hmin
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [X, hi]⟩
  have hcard_ge2 : 2 ≤ (Finset.univ.image X).card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ Finset.univ.image X := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have h2 : ({0, 1} : Finset ℝ).card = 2 := by norm_num
    exact h2 ▸ Finset.card_le_card hsub
  have hlen_l : l.length = (Finset.univ.image X).card := Finset.length_sort (· ≤ ·)
  set m : ℕ := l.length - 1
  have hm : 1 ≤ m := by omega
  have hlen : l.length = m + 1 := by omega
  let v : Fin (m + 1) → ℝ := fun j => l.get ⟨j.1, by omega⟩
  have hpw_lt : l.Pairwise (· < ·) := sort_image_pairwise_lt X
  have hv_mono : StrictMono v := by
    intro a b hab
    exact List.pairwise_iff_get.mp hpw_lt ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab
  have hv_mem : ∀ j : Fin (m + 1), v j ∈ Finset.univ.image X := fun j =>
    (Finset.mem_sort (· ≤ ·)).mp (List.get_mem l ⟨j.1, by omega⟩)
  have hv_bounds : ∀ j : Fin (m + 1), 0 ≤ v j ∧ v j ≤ 1 := by
    intro j
    rcases Finset.mem_image.mp (hv_mem j) with ⟨i, _, hi⟩
    rw [← hi]
    exact ⟨by linarith [hf1 i], by linarith [hf0 i]⟩
  have hv0 : v 0 = 0 := by
    have h0mem : 0 ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hX0
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp h0mem
    have hle : v 0 ≤ v ⟨idx.1, by omega⟩ := hv_mono.monotone (Nat.zero_le _)
    have heq : v ⟨idx.1, by omega⟩ = 0 := hidx
    linarith [(hv_bounds 0).1]
  have hvlast : v (Fin.last m) = 1 := by
    have h1mem : 1 ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hX1
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp h1mem
    have hle : v ⟨idx.1, by omega⟩ ≤ v (Fin.last m) :=
      hv_mono.monotone (show idx.1 ≤ m by omega)
    have heq : v ⟨idx.1, by omega⟩ = 1 := hidx
    linarith [(hv_bounds (Fin.last m)).2]
  have hcard_eq : m + 1 = (Finset.univ.image f).card := by
    have himg : Finset.univ.image X = (Finset.univ.image f).image (fun y => 1 - y) := by
      ext y; simp [X]
    have hinj : Function.Injective (fun y : ℝ => 1 - y) := fun a b h => by linarith
    rw [← hlen, hlen_l, himg, Finset.card_image_of_injective _ hinj]
  refine ⟨m, hm, hlen, hv_mono, hv0, hvlast, hcard_eq, ?_⟩
  -- Now relate `(Finset.univ.image f).sort (· ≤ ·)` to `l` via `sort_one_sub_eq`
  have himg_f : Finset.univ.image f = (Finset.univ.image X).image (fun y => 1 - y) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, X]
    exact ⟨fun ⟨i, hi⟩ => ⟨1 - f i, ⟨i, rfl⟩, by linarith⟩,
      fun ⟨z, ⟨i, hi⟩, hz⟩ => ⟨i, by linarith⟩⟩
  set lf : List ℝ := (Finset.univ.image f).sort (· ≤ ·)
  have hlf_eq : lf = (l.map (fun y => 1 - y)).reverse := by
    dsimp only [lf]
    rw [himg_f, sort_one_sub_eq]
  have hlf_len : lf.length = m + 1 := by
    rw [hlf_eq, List.length_reverse, List.length_map, hlen]
  have hlf_ne : lf ≠ [] := by
    intro h; rw [h] at hlf_len; simp at hlf_len
  have hlf_get : ∀ j : Fin (m + 1),
      lf.get ⟨j.1, by omega⟩ = 1 - v ⟨m - j.1, by omega⟩ := by
    intro j
    have hidx1 : j.1 < (l.map (fun y => 1 - y)).reverse.length := by
      rw [List.length_reverse, List.length_map, hlen]; omega
    have hget_rev := List.getElem_reverse (l := l.map (fun y => 1 - y)) (i := j.1) hidx1
    have hidx2 : (l.map (fun y => 1 - y)).length - 1 - j.1 = m - j.1 := by
      rw [List.length_map, hlen]; omega
    have : lf.get ⟨j.1, by omega⟩ = (l.map (fun y => 1 - y)).reverse[j.1]'hidx1 := by
      simp [hlf_eq]
    rw [this, hget_rev]
    simp only [List.getElem_map]
    congr 1
    simp only [v, List.get_eq_getElem]
    congr 1
  -- Rewrite `choquetIntegral (lowerProb M) f` using `choquetIntegral_list_eq_fin_sum`
  have hchoq_fin :
      choquetIntegral (lowerProb M) f =
        lf.get ⟨0, by omega⟩ * lowerProb M Finset.univ +
          ∑ j : Fin m,
            (lf.get ⟨j.1 + 1, by omega⟩ - lf.get ⟨j.1, by omega⟩) *
              lowerProb M (Finset.univ.filter fun ω => lf.get ⟨j.1 + 1, by omega⟩ ≤ f ω) := by
    change choquetListEval (lowerProb M) f lf = _
    exact choquetIntegral_list_eq_fin_sum (lowerProb M) f lf m hlf_len
  rw [hchoq_fin]
  have hlf0 : lf.get ⟨0, by omega⟩ = 0 := by
    have := hlf_get 0
    simp only [Fin.val_zero, Nat.sub_zero] at this
    have hlast_eq : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [this, hlast_eq, hvlast, sub_self]
  rw [hlf0, zero_mul, zero_add]
  -- Reindex `j : Fin m` by `j ↦ Fin.rev j` (`i = m - (j + 1)`)
  have hsum_rev :
      ∑ j : Fin m,
        (lf.get ⟨j.1 + 1, by omega⟩ - lf.get ⟨j.1, by omega⟩) *
          lowerProb M (Finset.univ.filter fun ω => lf.get ⟨j.1 + 1, by omega⟩ ≤ f ω) =
      ∑ i : Fin m,
        (v i.succ - v i.castSucc) *
          (1 - sSup ((fun p : Fin n → ℝ =>
            ∑ ω ∈ Finset.univ.filter (fun ω => v i.succ ≤ X ω), p ω) '' M)) := by
    refine Finset.sum_equiv Fin.revPerm (by intro; simp) ?_
    intro j _
    change (lf.get ⟨j.1 + 1, by omega⟩ - lf.get ⟨j.1, by omega⟩) *
        lowerProb M (Finset.univ.filter fun ω => lf.get ⟨j.1 + 1, by omega⟩ ≤ f ω) =
      (v (Fin.rev j).succ - v (Fin.rev j).castSucc) *
        (1 - sSup ((fun p : Fin n → ℝ =>
          ∑ ω ∈ Finset.univ.filter (fun ω => v (Fin.rev j).succ ≤ X ω), p ω) '' M))
    set i : Fin m := Fin.rev j
    have hi_val : i.1 = m - (j.1 + 1) := Fin.val_rev j
    have hget1 : lf.get ⟨j.1 + 1, by omega⟩ = 1 - v i.castSucc := by
      have := hlf_get ⟨j.1 + 1, by omega⟩
      have hidx : (⟨m - (j.1 + 1), by omega⟩ : Fin (m + 1)) = i.castSucc := by
        ext; simp [hi_val]
      rw [this, hidx]
    have hget0 : lf.get ⟨j.1, by omega⟩ = 1 - v i.succ := by
      have := hlf_get ⟨j.1, by omega⟩
      have hidx : (⟨m - j.1, by omega⟩ : Fin (m + 1)) = i.succ := by
        ext; simp [hi_val]; omega
      rw [this, hidx]
    rw [hget1, hget0]
    have hdiff : (1 - v i.castSucc) - (1 - v i.succ) = v i.succ - v i.castSucc := by ring
    rw [hdiff]
    -- Show `{ω | 1 - v i.castSucc ≤ f ω} = {ω | v i.succ ≤ X ω}ᶜ`
    have hflt :
        (Finset.univ.filter fun ω => 1 - v i.castSucc ≤ f ω) =
          (Finset.univ.filter fun ω => v i.succ ≤ X ω)ᶜ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, X]
      constructor
      · intro hle hge
        have hlt : v i.castSucc < v i.succ := hv_mono Fin.castSucc_lt_succ
        linarith
      · intro hnotge
        have hXlt : 1 - f ω < v i.succ := not_le.mp hnotge
        have hmem_l : 1 - f ω ∈ l :=
          (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, rfl⟩)
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem_l
        have hk_lt : idx.1 < i.1 + 1 := by
          by_contra hge
          push Not at hge
          have hle_v : v i.succ ≤ v ⟨idx.1, by omega⟩ := hv_mono.monotone hge
          have heq_v : v ⟨idx.1, by omega⟩ = 1 - f ω := hidx
          linarith
        have hk_le : idx.1 ≤ i.1 := by omega
        have hle_v : v ⟨idx.1, by omega⟩ ≤ v i.castSucc := hv_mono.monotone hk_le
        have heq_v : v ⟨idx.1, by omega⟩ = 1 - f ω := hidx
        linarith
    rw [hflt, lowerProb_compl hM]
  rw [hsum_rev]
  have hsplit_sum :
      ∑ i : Fin m,
        (v i.succ - v i.castSucc) *
          (1 - sSup ((fun p : Fin n → ℝ =>
            ∑ ω ∈ Finset.univ.filter (fun ω => v i.succ ≤ X ω), p ω) '' M)) =
      (∑ i : Fin m, (v i.succ - v i.castSucc)) -
        ∑ i : Fin m,
          (v i.succ - v i.castSucc) *
            sSup ((fun p : Fin n → ℝ =>
              ∑ ω ∈ Finset.univ.filter (fun ω => v i.succ ≤ X ω), p ω) '' M) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit_sum, sum_telescope_fin v, hvlast, hv0, sub_zero]

/-! ### Finite-range and exact bounds (paper Theorem 10 and Corollary 11) -/

/-- Finite-Range Credal-Choquet Upper Bound: for every `n ≥ 2`, credal set `M` on `Fin n`,
and gamble `f : Fin n → [0, 1]` taking at most `k ≥ 2` distinct values,
`lowerPrevision M f - choquetIntegral (lowerProb M) f ≤ ((k - 2) / (k - 1)) ^ (k - 1)`
and `((k - 2) / (k - 1)) ^ (k - 1) < exp (-1)`.

The underlying scalar curve matches Hill and Kertz (1983) for optimal stopping of uniformly
bounded random variables. -/
theorem credal_choquet_gap_le_finite_range {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (M : Set (Fin n → ℝ)) (hM : IsCredalSet M)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hcard : (Finset.univ.image f).card ≤ k) :
    lowerPrevision M f - choquetIntegral (lowerProb M) f ≤
      (((k : ℝ) - 2) / ((k : ℝ) - 1)) ^ (k - 1) ∧
    (((k : ℝ) - 2) / ((k : ℝ) - 1)) ^ (k - 1) < Real.exp (-1) := by
  have _ := hn
  refine ⟨?_, hill_kertz_lt_inv_exp hk⟩
  have hn_pos : 0 < n := isCredalSet_pos_dim hM
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  have hne_img : (Finset.univ.image f).Nonempty := hne_univ.image f
  set a : ℝ := (Finset.univ.image f).min' hne_img
  set b : ℝ := (Finset.univ.image f).max' hne_img
  have ha_mem : a ∈ Finset.univ.image f := Finset.min'_mem _ hne_img
  have hb_mem : b ∈ Finset.univ.image f := Finset.max'_mem _ hne_img
  have ha_le : ∀ i, a ≤ f i := fun i =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
  have hle_b : ∀ i, f i ≤ b := fun i =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
  have ha_nn : 0 ≤ a := by
    rcases Finset.mem_image.mp ha_mem with ⟨i, _, hi⟩; rw [← hi]; exact (hf i).1
  have hb_le1 : b ≤ 1 := by
    rcases Finset.mem_image.mp hb_mem with ⟨i, _, hi⟩; rw [← hi]; exact (hf i).2
  have hab : a ≤ b := (ha_le ⟨0, hn_pos⟩).trans (hle_b ⟨0, hn_pos⟩)
  have hrhs_nn : 0 ≤ (((k : ℝ) - 2) / ((k : ℝ) - 1)) ^ (k - 1) :=
    pow_nonneg (div_nonneg (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk])
      (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk])) _
  -- Case 1: `f` is constant (`a = b`)
  rcases eq_or_lt_of_le hab with hab_eq | hab_lt
  · have hconst : f = fun _ => a := by
      ext i; linarith [ha_le i, hle_b i]
    rw [hconst, lowerPrevision_const hM a, choquetIntegral_const hn_pos _ a, lowerProb_univ hM,
      mul_one, sub_self]
    exact hrhs_nn
  -- Case 2: `a < b`, normalize `g i = (f i - a) / (b - a)`
  have hba_pos : 0 < b - a := by linarith
  have hba_le1 : b - a ≤ 1 := by linarith
  let g : Fin n → ℝ := fun i => (f i - a) / (b - a)
  have hg0 : ∀ i, 0 ≤ g i := fun i => div_nonneg (sub_nonneg.mpr (ha_le i)) hba_pos.le
  have hg1 : ∀ i, g i ≤ 1 := fun i =>
    (div_le_one hba_pos).mpr (by linarith [hle_b i])
  have hg_min : ∃ i, g i = 0 := by
    rcases Finset.mem_image.mp ha_mem with ⟨i, _, hi⟩
    exact ⟨i, by simp [g, hi]⟩
  have hg_max : ∃ i, g i = 1 := by
    rcases Finset.mem_image.mp hb_mem with ⟨i, _, hi⟩
    exact ⟨i, by simp [g, hi, div_self hba_pos.ne']⟩
  have hf_eq : f = fun i => (b - a) * g i + a := by
    ext i
    dsimp only [g]
    field_simp [hba_pos.ne']
    ring
  have hgap_scale :
      lowerPrevision M f - choquetIntegral (lowerProb M) f =
        (b - a) * (lowerPrevision M g - choquetIntegral (lowerProb M) g) := by
    rw [hf_eq, lowerPrevision_add_const hM _ a, lowerPrevision_smul_nonneg hM g hba_pos.le,
      choquetIntegral_add_const hn_pos _ (lowerProb_univ hM) _ a,
      choquetIntegral_smul_pos hn_pos _ g hba_pos]
    ring
  have hgap_g_nn : 0 ≤ lowerPrevision M g - choquetIntegral (lowerProb M) g := by
    linarith [choquet_le_naturalExtension_real M hM g, naturalExtension_le_lowerPrevision_real M hM g]
  have hcard_g : (Finset.univ.image g).card ≤ k := by
    have himg : Finset.univ.image g =
        (Finset.univ.image f).image (fun y => (y - a) / (b - a)) := by
      ext y; simp [g]
    rw [himg]
    exact Finset.card_image_le.trans hcard
  -- Apply complementation identity and `staircase_gap_le` to `g`
  obtain ⟨m, hm, hlen, hv_mono, hv0, hvlast, hcard_m, hchoq_g⟩ :=
    choquetIntegral_normalized_compl hM hg0 hg1 hg_min hg_max
  set X : Fin n → ℝ := fun i => 1 - g i
  set l : List ℝ := (Finset.univ.image X).sort (· ≤ ·)
  let v : Fin (m + 1) → ℝ := fun j => l.get ⟨j.1, by omega⟩
  set x : ℝ := sSup ((fun p : Fin n → ℝ => ∑ i, p i * X i) '' M)
  let S : Fin m → ℝ := fun i =>
    sSup ((fun p : Fin n → ℝ =>
      ∑ ω ∈ Finset.univ.filter (fun ω => v i.succ ≤ X ω), p ω) '' M)
  have hx0 : 0 ≤ x := by
    obtain ⟨p, hpM, hp⟩ :=
      compact_image_sSup_attained hM.1 hM.2.1 (continuous_eval_gamble X)
    rw [show x = ∑ i, p i * X i from hp]
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((hM.2.2.2 p hpM).1 i) (by linarith [hg1 i])
  have hx1 : x ≤ 1 := by
    obtain ⟨p, hpM, hp⟩ :=
      compact_image_sSup_attained hM.1 hM.2.1 (continuous_eval_gamble X)
    rw [show x = ∑ i, p i * X i from hp]
    calc ∑ i, p i * X i ≤ ∑ i, p i * 1 :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (by linarith [hg0 i]) ((hM.2.2.2 p hpM).1 i)
      _ = 1 := by simp [(hM.2.2.2 p hpM).2]
  have hS0 : ∀ i : Fin m, 0 ≤ S i := by
    intro i
    obtain ⟨p, hpM, hp⟩ :=
      compact_image_sSup_attained hM.1 hM.2.1
        (continuous_eval_sum (Finset.univ.filter fun ω => v i.succ ≤ X ω))
    rw [show S i = _ from hp]
    exact isProbDist_sum_nonneg (hM.2.2.2 p hpM) _
  have hS1 : ∀ i : Fin m, S i ≤ 1 := by
    intro i
    obtain ⟨p, hpM, hp⟩ :=
      compact_image_sSup_attained hM.1 hM.2.1
        (continuous_eval_sum (Finset.univ.filter fun ω => v i.succ ≤ X ω))
    rw [show S i = _ from hp]
    exact isProbDist_sum_le_one (hM.2.2.2 p hpM) _
  have hMarkov : ∀ i : Fin m, v i.succ * S i ≤ x := by
    intro i
    obtain ⟨p, hpM, hp⟩ :=
      compact_image_sSup_attained hM.1 hM.2.1
        (continuous_eval_sum (Finset.univ.filter fun ω => v i.succ ≤ X ω))
    have hv_nn : 0 ≤ v i.succ := by
      rw [← hv0]; exact (hv_mono (Fin.succ_pos i)).le
    have hpx : ∑ ω, p ω * X ω ≤ x :=
      le_csSup (hM.2.1.image (continuous_eval_gamble X)).bddAbove ⟨p, hpM, rfl⟩
    have hmark : v i.succ * ∑ ω ∈ Finset.univ.filter (fun ω => v i.succ ≤ X ω), p ω ≤
        ∑ ω, p ω * X ω := by
      rw [Finset.mul_sum]
      calc ∑ ω ∈ Finset.univ.filter (fun ω => v i.succ ≤ X ω), v i.succ * p ω
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω => v i.succ ≤ X ω), p ω * X ω := by
            refine Finset.sum_le_sum fun ω hω => ?_
            have hle : v i.succ ≤ X ω := (Finset.mem_filter.mp hω).2
            nlinarith [(hM.2.2.2 p hpM).1 ω]
        _ ≤ ∑ ω : Fin n, p ω * X ω := by
            refine Finset.sum_le_univ_sum_of_nonneg fun ω => ?_
            exact mul_nonneg ((hM.2.2.2 p hpM).1 ω) (by linarith [hg1 ω])
    rw [show S i = _ from hp]
    exact hmark.trans hpx
  have hstair := staircase_gap_le hm v hv_mono hv0 hvlast x hx0 hx1 S hS0 hS1 hMarkov
  have hlp_g : lowerPrevision M g = 1 - x := lowerPrevision_one_sub hM g
  have hgap_g_le :
      lowerPrevision M g - choquetIntegral (lowerProb M) g ≤ (((m : ℝ) - 1) / (m : ℝ)) ^ m := by
    rw [hlp_g, hchoq_g]
    linarith
  have hm_le_k : m + 1 ≤ k := by omega
  have hmono := hill_kertz_mono (by omega : 2 ≤ m + 1) hm_le_k
  have hm_cast : ((((m + 1 : ℕ) : ℝ) - 2) / (((m + 1 : ℕ) : ℝ) - 1)) ^ ((m + 1) - 1) =
      (((m : ℝ) - 1) / (m : ℝ)) ^ m := by
    rw [Nat.cast_succ, Nat.add_sub_cancel]
    ring_nf
  rw [hm_cast] at hmono
  rw [hgap_scale]
  have hscale_le : (b - a) * (lowerPrevision M g - choquetIntegral (lowerProb M) g) ≤
      lowerPrevision M g - choquetIntegral (lowerProb M) g := by
    nlinarith
  exact hscale_le.trans (hgap_g_le.trans hmono)

/-- Exact Finite-Space Credal-Choquet Upper Bound: specialization of
`credal_choquet_gap_le_finite_range` to `k = n`. -/
theorem credal_choquet_gap_le_exact {n : ℕ} (hn : 2 ≤ n)
    (M : Set (Fin n → ℝ)) (hM : IsCredalSet M)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    lowerPrevision M f - choquetIntegral (lowerProb M) f ≤
      (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ (n - 1) ∧
    (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ (n - 1) < Real.exp (-1) := by
  have hcard : (Finset.univ.image f).card ≤ n := by
    calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  exact credal_choquet_gap_le_finite_range hn hn M hM f hf hcard

end CoherentPrevisionChoquetGap
