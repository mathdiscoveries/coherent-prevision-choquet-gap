/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import CoherentPrevisionChoquetGap.UpperBound
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small-Space Pure-Event Natural Extension vs. Choquet Bounds (`n ≤ 4`)

Proves the small-space pure-event results:
1. `pure_event_gap_le_three_eq_zero`: for every `n ≤ 3`, credal set `M` on `Fin n`, and gamble
   `f ∈ [0, 1]^n`, `naturalExtension M f - choquetIntegral (lowerProb M) f = 0`.
2. `pure_event_gap_four_le_quarter`: for every credal set `M` on `Fin 4` and gamble
   `f ∈ [0, 1]^4`, `naturalExtension M f - choquetIntegral (lowerProb M) f ≤ 1 / 4`.
3. `pure_event_gap_four_attained` (existence-only comparison): existence of a 4-state credal
   set `M` and unit-range gamble `f` attaining `naturalExtension M f - choquetIntegral (lowerProb M) f = 1 / 4`,
   witnessed by the two-vertex hull defined locally as `M` in the proof and by `fourMidGamble`.

The 4-state upper bound uses a direct 3-step lexicographic minimization on the compact event
core `eventCore M` for each of the two sub-triangles `b + c ≤ 1` and `b + c ≥ 1` of the sorted
normalized gamble `(0, b, c, 1)`, reducing both regions to the 3-valued corner `(0, 1/2, 1/2, 1)`
where `credal_choquet_gap_le_finite_range` (`k = 3`) yields `1 / 4`.
-/

@[expose] public section

namespace CoherentPrevisionChoquetGap

/-! ### Exactness of Choquet integration for `n ≤ 3` -/

lemma choquetIntegral_three_monotone {M : Set (Fin 3 → ℝ)} (hM : IsCredalSet M)
    {g : Fin 3 → ℝ} (hg : Monotone g) :
    choquetIntegral (lowerProb M) g =
      g 0 + (g 1 - g 0) * lowerProb M ({1, 2} : Finset (Fin 3)) +
        (g 2 - g 1) * lowerProb M ({2} : Finset (Fin 3)) := by
  rw [choquetIntegral_eq_monotone_sum (by omega : 0 < 3) (lowerProb M) g hg, lowerProb_univ hM,
    mul_one, Fin.sum_univ_two]
  have h1 : (g 1 - g 0) * lowerProb M (Finset.univ.filter fun i : Fin 3 => g 1 ≤ g i) =
      (g 1 - g 0) * lowerProb M ({1, 2} : Finset (Fin 3)) := by
    have hle : g 0 ≤ g 1 := hg (by decide)
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, sub_self, zero_mul, zero_mul]
    · congr 2
      ext i
      fin_cases i
      · simp [not_le.mpr hlt]
      · simp
      · simp [hg (show (1 : Fin 3) ≤ 2 by decide)]
  have h2 : (g 2 - g 1) * lowerProb M (Finset.univ.filter fun i : Fin 3 => g 2 ≤ g i) =
      (g 2 - g 1) * lowerProb M ({2} : Finset (Fin 3)) := by
    have hle : g 1 ≤ g 2 := hg (by decide)
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, sub_self, zero_mul, zero_mul]
    · congr 2
      ext i
      fin_cases i
      · have h02 : g 0 < g 2 := lt_of_le_of_lt (hg (by decide)) hlt
        simp [not_le.mpr h02]
      · simp [not_le.mpr hlt]
      · simp
  change g 0 +
      ((g 1 - g 0) * lowerProb M (Finset.univ.filter fun i : Fin 3 => g 1 ≤ g i) +
        (g 2 - g 1) * lowerProb M (Finset.univ.filter fun i : Fin 3 => g 2 ≤ g i)) = _
  rw [h1, h2]
  ring

/-- On spaces of size `n ≤ 3`, the pure-event natural extension coincides identically with the
Choquet integral (proved directly for `n = 3` by constructing an explicit chain-marginal witness
in `eventCore` after sorting `f`). -/
theorem pure_event_gap_le_three_eq_zero {n : ℕ} (hn : n ≤ 3)
    (M : Set (Fin n → ℝ)) (hM : IsCredalSet M)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    naturalExtension M f - choquetIntegral (lowerProb M) f = 0 := by
  have hn_pos : 0 < n := isCredalSet_pos_dim hM
  have hge : 0 ≤ naturalExtension M f - choquetIntegral (lowerProb M) f := by
    linarith [choquet_le_naturalExtension M hM f hf]
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · -- `n = 1`: `f` is constant
    have hconst : f = fun _ => f 0 := by ext i; fin_cases i; rfl
    rw [hconst, naturalExtension, lowerPrevision_const (isCredalSet_eventCore hM) (f 0),
      choquetIntegral_const hn_pos _ (f 0), lowerProb_univ hM, mul_one, sub_self]
  · -- `n = 2`: exact upper bound is `((2 - 2)/(2 - 1))^1 = 0`
    have hub := (credal_choquet_gap_le_exact le_rfl M hM f hf).1
    have hnat := naturalExtension_le_lowerPrevision M hM f hf
    have h0 : ((((2 : ℕ) : ℝ) - 2) / (((2 : ℕ) : ℝ) - 1)) ^ (2 - 1) = 0 := by norm_num
    rw [h0] at hub
    linarith
  · -- `n = 3`: sort `f` via `Tuple.sort f` and construct the exact chain-marginal witness in `eventCore`
    let σ : Equiv.Perm (Fin 3) := Tuple.sort f
    let M' : Set (Fin 3 → ℝ) := permuteCredal σ M
    let g : Fin 3 → ℝ := f ∘ σ
    have hM' : IsCredalSet M' := isCredalSet_permuteCredal σ hM
    have hg_mono : Monotone g := Tuple.monotone_sort f
    rw [← naturalExtension_permuteCredal σ M f, ← choquetIntegral_permuteCredal σ M f]
    change naturalExtension M' g - choquetIntegral (lowerProb M') g = 0
    set P : Finset (Fin 3) → ℝ := lowerProb M'
    let q : Fin 3 → ℝ := ![1 - P {1, 2}, P {1, 2} - P {2}, P {2}]
    have hq_prob : IsProbDist q := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · change 0 ≤ 1 - P {1, 2}; linarith [lowerProb_le_one hM' {1, 2}]
        · change 0 ≤ P {1, 2} - P {2}
          linarith [lowerProb_mono hM' (show ({2} : Finset (Fin 3)) ⊆ {1, 2} by decide)]
        · change 0 ≤ P {2}; exact lowerProb_nonneg hM' {2}
      · simp only [Fin.sum_univ_three, q, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        ring
    have hq_core : q ∈ eventCore M' := by
      refine ⟨hq_prob, fun A => ?_⟩
      by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;> by_cases h2 : (2 : Fin 3) ∈ A
      · -- `A = univ`
        have hA : A = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [hA, lowerProb_univ hM', hq_prob.2]
      · -- `A = {0, 1}`
        have hA : A = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [hA]
        obtain ⟨p, hpM, hp⟩ := lowerProb_attained hM' {2}
        have h1' := lowerProb_le hM' {0, 1} hpM
        have hsum_p := (hM'.2.2.2 p hpM).2
        simp only [Fin.sum_univ_three] at hsum_p
        have hsumA : ∑ i ∈ ({0, 1} : Finset (Fin 3)), q i = 1 - P {2} := by
          simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), q, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          ring
        have hsumP01 : ∑ i ∈ ({0, 1} : Finset (Fin 3)), p i = p 0 + p 1 :=
          Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)
        have hsumP2 : ∑ i ∈ ({2} : Finset (Fin 3)), p i = p 2 := Finset.sum_singleton _ _
        rw [hsumA]
        change P {0, 1} ≤ 1 - P {2}
        have hP2 : P {2} = p 2 := by simpa [P, hsumP2] using hp
        have hP01 : P {0, 1} ≤ p 0 + p 1 := by simpa [P, hsumP01] using h1'
        linarith
      · -- `A = {0, 2}`
        have hA : A = {0, 2} := by ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [hA]
        obtain ⟨p, hpM, hp⟩ := lowerProb_attained hM' {2}
        have hP02 := lowerProb_le hM' {0, 2} hpM
        have hP12 := lowerProb_le hM' {1, 2} hpM
        have hsum_p := (hM'.2.2.2 p hpM).2
        simp only [Fin.sum_univ_three] at hsum_p
        have hsumA : ∑ i ∈ ({0, 2} : Finset (Fin 3)), q i = 1 - P {1, 2} + P {2} := by
          simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), q, Matrix.cons_val_zero,
            Matrix.cons_val]
        rw [hsumA]
        have h2p : P {2} = p 2 := by simpa [P] using hp
        have h02p : P {0, 2} ≤ p 0 + p 2 := by
          simpa [P, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)] using hP02
        have h12p : P {1, 2} ≤ p 1 + p 2 := by
          simpa [P, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] using hP12
        change P {0, 2} ≤ 1 - P {1, 2} + P {2}
        linarith
      · -- `A = {0}`
        have hA : A = {0} := by ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [hA]
        obtain ⟨p, hpM, hp⟩ := lowerProb_attained hM' {1, 2}
        have hP0 := lowerProb_le hM' {0} hpM
        have hsum_p := (hM'.2.2.2 p hpM).2
        simp only [Fin.sum_univ_three] at hsum_p
        have h12p : P {1, 2} = p 1 + p 2 := by
          simpa [P, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] using hp
        have h0p : P {0} ≤ p 0 := by simpa [P] using hP0
        simp only [Finset.sum_singleton, q, Matrix.cons_val_zero]
        change P {0} ≤ 1 - P {1, 2}
        linarith
      · -- `A = {1, 2}`
        have hA : A = {1, 2} := by ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [hA]
        simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), q, Matrix.cons_val_one,
          Matrix.cons_val]
        change P {1, 2} ≤ P {1, 2} - P {2} + P {2}
        linarith
      · -- `A = {1}`
        have hA : A = {1} := by ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [hA]
        obtain ⟨p, hpM, hp⟩ := lowerProb_attained hM' {1, 2}
        have hP1 := lowerProb_le hM' {1} hpM
        have hP2 := lowerProb_le hM' {2} hpM
        have h12p : P {1, 2} = p 1 + p 2 := by
          simpa [P, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] using hp
        have h1p : P {1} ≤ p 1 := by simpa [P] using hP1
        have h2p : P {2} ≤ p 2 := by simpa [P] using hP2
        simp only [Finset.sum_singleton, q, Matrix.cons_val_one]
        change P {1} ≤ P {1, 2} - P {2}
        linarith
      · -- `A = {2}`
        have hA : A = {2} := by ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [hA]
        simp only [Finset.sum_singleton, q, Matrix.cons_val]
        exact le_rfl
      · -- `A = ∅`
        have hA : A = ∅ := by ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [hA, lowerProb_empty hM', Finset.sum_empty]
    have hq_exp : ∑ i : Fin 3, q i * g i = choquetIntegral (lowerProb M') g := by
      rw [choquetIntegral_three_monotone hM' hg_mono, Fin.sum_univ_three]
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, P]
      ring
    have hle : naturalExtension M' g ≤ choquetIntegral (lowerProb M') g := by
      rw [← hq_exp]
      exact naturalExtension_le hM' g hq_core
    have hge' : choquetIntegral (lowerProb M') g ≤ naturalExtension M' g :=
      choquet_le_naturalExtension_real M' hM' g
    linarith

/-! ### Exact `1 / 4` pure-event upper bound on `Fin 4` -/

lemma choquetIntegral_four_monotone {M : Set (Fin 4 → ℝ)} (hM : IsCredalSet M)
    {f : Fin 4 → ℝ} (hf : Monotone f) (hf0 : f 0 = 0) (hf3 : f 3 = 1) :
    choquetIntegral (lowerProb M) f =
      f 1 * lowerProb M ({1, 2, 3} : Finset (Fin 4)) +
        (f 2 - f 1) * lowerProb M ({2, 3} : Finset (Fin 4)) +
        (1 - f 2) * lowerProb M ({3} : Finset (Fin 4)) := by
  rw [choquetIntegral_eq_monotone_sum (by omega : 0 < 4) (lowerProb M) f hf]
  have h0val : f ⟨0, by omega⟩ = 0 := hf0
  rw [h0val, zero_mul, zero_add, Fin.sum_univ_three]
  have h1 : (f 1 - f 0) * lowerProb M (Finset.univ.filter fun i : Fin 4 => f 1 ≤ f i) =
      f 1 * lowerProb M ({1, 2, 3} : Finset (Fin 4)) := by
    rw [hf0, sub_zero]
    have hle : 0 ≤ f 1 := by rw [← hf0]; exact hf (by decide)
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, zero_mul, zero_mul]
    · congr 2
      ext i
      fin_cases i
      · simp [hf0, not_le.mpr hlt]
      · simp
      · simp [hf (show (1 : Fin 4) ≤ 2 by decide)]
      · simp [hf (show (1 : Fin 4) ≤ 3 by decide)]
  have h2 : (f 2 - f 1) * lowerProb M (Finset.univ.filter fun i : Fin 4 => f 2 ≤ f i) =
      (f 2 - f 1) * lowerProb M ({2, 3} : Finset (Fin 4)) := by
    have hle : f 1 ≤ f 2 := hf (by decide)
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, sub_self, zero_mul, zero_mul]
    · congr 2
      ext i
      fin_cases i
      · have h02 : f 0 < f 2 := lt_of_le_of_lt (hf (by decide)) hlt
        simp [not_le.mpr h02]
      · simp [not_le.mpr hlt]
      · simp
      · simp [hf (show (2 : Fin 4) ≤ 3 by decide)]
  have h3 : (f 3 - f 2) * lowerProb M (Finset.univ.filter fun i : Fin 4 => f 3 ≤ f i) =
      (1 - f 2) * lowerProb M ({3} : Finset (Fin 4)) := by
    have hle : f 2 ≤ f 3 := hf (by decide)
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, hf3, sub_self, zero_mul, zero_mul]
    · rw [hf3]
      congr 2
      ext i
      fin_cases i
      · have h03 : f 0 < 1 := by rw [← hf3]; exact lt_of_le_of_lt (hf (by decide)) hlt
        simp [not_le.mpr h03]
      · have h13 : f 1 < 1 := by rw [← hf3]; exact lt_of_le_of_lt (hf (by decide)) hlt
        simp [not_le.mpr h13]
      · have h23 : f 2 < 1 := by rw [← hf3]; exact hlt
        simp [not_le.mpr h23]
      · simp [hf3]
  change (f 1 - f 0) * lowerProb M (Finset.univ.filter fun i : Fin 4 => f 1 ≤ f i) +
      (f 2 - f 1) * lowerProb M (Finset.univ.filter fun i : Fin 4 => f 2 ≤ f i) +
      (f 3 - f 2) * lowerProb M (Finset.univ.filter fun i : Fin 4 => f 3 ≤ f i) = _
  rw [h1, h2, h3]

/-- Core perturbation lemma: if `q ∈ eventCore M` cannot be perturbed by transferring positive
mass from state `j` to state `i` (`i ≠ j`) without leaving `eventCore M`, then some event
`A` containing `j` and omitting `i` must be tight (`∑ k ∈ A, q k = lowerProb M A`). -/
lemma exists_tight_of_no_transfer {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    {q : Fin n → ℝ} (hq : q ∈ eventCore M) {i j : Fin n} (hij : i ≠ j)
    (hno : ∀ ε : ℝ, 0 < ε →
      (fun k => q k + (if k = i then ε else 0) - (if k = j then ε else 0)) ∉ eventCore M) :
    ∃ A : Finset (Fin n), j ∈ A ∧ i ∉ A ∧ ∑ k ∈ A, q k = lowerProb M A := by
  by_contra hnone
  push Not at hnone
  set S_bad : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun A : Finset (Fin n) => j ∈ A ∧ i ∉ A
  have hjs : ({j} : Finset (Fin n)) ∈ S_bad := by
    simp [S_bad, hij]
  have hne : S_bad.Nonempty := ⟨{j}, hjs⟩
  let gap : Finset (Fin n) → ℝ := fun A => (∑ k ∈ A, q k) - lowerProb M A
  have hgap_pos : ∀ A ∈ S_bad, 0 < gap A := by
    intro A hA
    have ⟨hjA, hiA⟩ := (Finset.mem_filter.mp hA).2
    have hle : lowerProb M A ≤ ∑ k ∈ A, q k := hq.2 A
    have hne' : ∑ k ∈ A, q k ≠ lowerProb M A := hnone A hjA hiA
    dsimp only [gap]
    exact sub_pos.mpr (lt_of_le_of_ne hle hne'.symm)
  set ε_min : ℝ := S_bad.inf' hne gap with hεmin_def
  have hεmin_pos : 0 < ε_min := by
    obtain ⟨A₀, hA₀S, hA₀⟩ := Finset.exists_mem_eq_inf' hne gap
    rw [hεmin_def, hA₀]
    exact hgap_pos A₀ hA₀S
  set ε : ℝ := ε_min / 2 with hε_def
  have hε_pos : 0 < ε := by linarith [hε_def]
  have hε_lt : ∀ A ∈ S_bad, ε < gap A := fun A hA => by
    have hle : ε_min ≤ gap A := Finset.inf'_le gap hA
    linarith [hε_def]
  let q' : Fin n → ℝ := fun k => q k + (if k = i then ε else 0) - (if k = j then ε else 0)
  have hq'_mem : q' ∈ eventCore M := by
    refine ⟨⟨fun k => ?_, ?_⟩, fun A => ?_⟩
    · dsimp only [q']
      by_cases hkj : k = j
      · subst hkj
        have hki : k ≠ i := hij.symm
        simp only [hki, ↓reduceIte, add_zero]
        have hj_gap := hε_lt {k} hjs
        dsimp only [gap] at hj_gap
        rw [Finset.sum_singleton] at hj_gap
        linarith [lowerProb_nonneg hM {k}]
      · simp only [hkj, ↓reduceIte, sub_zero]
        split_ifs <;> linarith [hq.1.1 k]
    · simp only [q', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hq.1.2]
      ring
    · have hsum_q' : ∑ k ∈ A, q' k =
          (∑ k ∈ A, q k) + (if i ∈ A then ε else 0) - (if j ∈ A then ε else 0) := by
        simp only [q', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
      rw [hsum_q']
      by_cases hjA : j ∈ A
      · by_cases hiA : i ∈ A
        · simp only [hiA, hjA, ↓reduceIte, add_sub_cancel_right]
          exact hq.2 A
        · simp only [hiA, hjA, ↓reduceIte, add_zero]
          have hA_bad : A ∈ S_bad := Finset.mem_filter.mpr ⟨Finset.mem_univ A, hjA, hiA⟩
          have hlt := hε_lt A hA_bad
          dsimp only [gap] at hlt
          linarith
      · simp only [hjA, ↓reduceIte, sub_zero]
        split_ifs <;> linarith [hq.2 A]
  exact hno ε hε_pos hq'_mem

/-- Corner gamble `g₃ = (0, 1/2, 1/2, 1)` on `Fin 4`. -/
noncomputable def fourMidGamble : Fin 4 → ℝ := ![0, 1 / 2, 1 / 2, 1]

lemma fourMidGamble_gap_le_quarter {M : Set (Fin 4 → ℝ)} (hM : IsCredalSet M) :
    naturalExtension M fourMidGamble - choquetIntegral (lowerProb M) fourMidGamble ≤ 1 / 4 := by
  have hC : IsCredalSet (eventCore M) := isCredalSet_eventCore hM
  have hf : ∀ i : Fin 4, 0 ≤ fourMidGamble i ∧ fourMidGamble i ≤ 1 := by
    intro i; fin_cases i <;> simp [fourMidGamble] <;> norm_num
  have hcard : (Finset.univ.image fourMidGamble).card ≤ 3 := by
    have hsub : Finset.univ.image fourMidGamble ⊆ ({0, 1 / 2, 1} : Finset ℝ) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      fin_cases i <;> simp [fourMidGamble]
    exact (Finset.card_le_card hsub).trans (by
      have h1 : ({0, 1 / 2, 1} : Finset ℝ).card ≤ 3 := by
        calc ({0, 1 / 2, 1} : Finset ℝ).card
            ≤ ({1 / 2, 1} : Finset ℝ).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({1} : Finset ℝ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 3 := by norm_num
      exact h1)
  have hub := (credal_choquet_gap_le_finite_range (by omega : 2 ≤ 4) (by omega : 2 ≤ 3)
    (eventCore M) hC fourMidGamble hf hcard).1
  have hprob : lowerProb (eventCore M) = lowerProb M := funext (lowerProb_eventCore hM)
  rw [hprob] at hub
  have hval : ((((3 : ℕ) : ℝ) - 2) / (((3 : ℕ) : ℝ) - 1)) ^ (3 - 1) = 1 / 4 := by norm_num
  rw [hval] at hub
  exact hub

/-- Lower sub-triangle (`b + c ≤ 1`) witness in `eventCore M`: there exists `q ∈ eventCore M`
simultaneously attaining `q 3 = P {3}`, `q 2 + q 3 = P {2, 3}`, and
`∑ i, q i * fourMidGamble i = naturalExtension M fourMidGamble`. -/
lemma exists_core_witness_lower_triangle {M : Set (Fin 4 → ℝ)} (hM : IsCredalSet M) :
    ∃ q ∈ eventCore M,
      q 3 = lowerProb M {3} ∧
      q 2 + q 3 = lowerProb M {2, 3} ∧
      ∑ i : Fin 4, q i * fourMidGamble i = naturalExtension M fourMidGamble := by
  set P : Finset (Fin 4) → ℝ := lowerProb M
  have hC := isCredalSet_eventCore hM
  -- Step 1: `C₁ = {q ∈ eventCore M | q 3 = P {3}}` is nonempty and compact
  let C₁ : Set (Fin 4 → ℝ) := {q ∈ eventCore M | q 3 = P {3}}
  have hC₁_ne : C₁.Nonempty := by
    obtain ⟨p, hpM, hp⟩ := lowerProb_attained hM {3}
    refine ⟨p, subset_eventCore hM hpM, ?_⟩
    simpa [P] using hp.symm
  have hC₁_cpt : IsCompact C₁ :=
    hC.2.1.inter_right (isClosed_eq (continuous_apply 3) continuous_const)
  -- Step 2: minimize `q 2 + q 3` on `C₁` and show the minimum equals `P {2, 3}`
  obtain ⟨q₁, hq₁C₁, hq₁_min⟩ :=
    hC₁_cpt.exists_isMinOn hC₁_ne
      ((continuous_apply (2 : Fin 4)).add (continuous_apply (3 : Fin 4))).continuousOn
  have hq₁_23 : q₁ 2 + q₁ 3 = P {2, 3} := by
    have hge : P {2, 3} ≤ q₁ 2 + q₁ 3 := by
      have h := hq₁C₁.1.2 {2, 3}
      simpa [P, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] using h
    by_contra hneq
    have hgt : P {2, 3} < q₁ 2 + q₁ 3 := lt_of_le_of_ne hge (Ne.symm hneq)
    -- Neither `(0, 2)` nor `(1, 2)` transfer can remain in `eventCore M` (else stays in `C₁` and reduces `q 2 + q 3`)
    have hno02 : ∀ ε : ℝ, 0 < ε →
        (fun k : Fin 4 => q₁ k + (if k = 0 then ε else 0) - (if k = 2 then ε else 0)) ∉
          eventCore M := by
      intro ε hε hmem
      have hmemC₁ : (fun k : Fin 4 => q₁ k + (if k = 0 then ε else 0) - (if k = 2 then ε else 0)) ∈ C₁ := by
        refine ⟨hmem, ?_⟩
        simp [hq₁C₁.2]
      have hle : q₁ 2 + q₁ 3 ≤
          (q₁ 2 + (if (2 : Fin 4) = 0 then ε else 0) - (if (2 : Fin 4) = 2 then ε else 0)) +
          (q₁ 3 + (if (3 : Fin 4) = 0 then ε else 0) - (if (3 : Fin 4) = 2 then ε else 0)) :=
        hq₁_min hmemC₁
      simp only [show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte, add_zero, sub_zero] at hle
      linarith
    have hno12 : ∀ ε : ℝ, 0 < ε →
        (fun k : Fin 4 => q₁ k + (if k = 1 then ε else 0) - (if k = 2 then ε else 0)) ∉
          eventCore M := by
      intro ε hε hmem
      have hmemC₁ : (fun k : Fin 4 => q₁ k + (if k = 1 then ε else 0) - (if k = 2 then ε else 0)) ∈ C₁ := by
        refine ⟨hmem, ?_⟩
        simp [hq₁C₁.2]
      have hle : q₁ 2 + q₁ 3 ≤
          (q₁ 2 + (if (2 : Fin 4) = 1 then ε else 0) - (if (2 : Fin 4) = 2 then ε else 0)) +
          (q₁ 3 + (if (3 : Fin 4) = 1 then ε else 0) - (if (3 : Fin 4) = 2 then ε else 0)) :=
        hq₁_min hmemC₁
      simp only [show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte, add_zero, sub_zero] at hle
      linarith
    obtain ⟨A, h2A, h0A, hAtight⟩ :=
      exists_tight_of_no_transfer hM hq₁C₁.1 (by decide : (0 : Fin 4) ≠ 2) hno02
    obtain ⟨B, h2B, h1B, hBtight⟩ :=
      exists_tight_of_no_transfer hM hq₁C₁.1 (by decide : (1 : Fin 4) ≠ 2) hno12
    obtain ⟨p, hpM, hp23⟩ := lowerProb_attained hM {2, 3}
    have hp23' : P {2, 3} = p 2 + p 3 := by
      simpa [P, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] using hp23
    have hsum_q₁ := hq₁C₁.1.1.2
    have hsum_p := (hM.2.2.2 p hpM).2
    simp only [Fin.sum_univ_four] at hsum_q₁ hsum_p
    have hq3_le : q₁ 3 ≤ p 3 := by
      have h := lowerProb_le hM {3} hpM
      have h3 : P {3} ≤ p 3 := by simpa [P] using h
      linarith [hq₁C₁.2]
    have hA_le : ∑ k ∈ A, q₁ k ≤ ∑ k ∈ A, p k := by
      rw [hAtight]; exact lowerProb_le hM A hpM
    have hB_le : ∑ k ∈ B, q₁ k ≤ ∑ k ∈ B, p k := by
      rw [hBtight]; exact lowerProb_le hM B hpM
    -- Enumerate membership of `1, 3 ∈ A` and `0, 3 ∈ B` (4 × 4 = 16 tiny linear cases)
    by_cases h1A : (1 : Fin 4) ∈ A <;> by_cases h3A : (3 : Fin 4) ∈ A <;>
    by_cases h0B : (0 : Fin 4) ∈ B <;> by_cases h3B : (3 : Fin 4) ∈ B <;>
    · have hAs : ∑ k ∈ A, q₁ k = (if (0 : Fin 4) ∈ A then q₁ 0 else 0) +
          (if (1 : Fin 4) ∈ A then q₁ 1 else 0) +
          (if (2 : Fin 4) ∈ A then q₁ 2 else 0) +
          (if (3 : Fin 4) ∈ A then q₁ 3 else 0) := by
        calc ∑ k ∈ A, q₁ k = ∑ k : Fin 4, if k ∈ A then q₁ k else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = _ := by rw [Fin.sum_univ_four]
      have hAp : ∑ k ∈ A, p k = (if (0 : Fin 4) ∈ A then p 0 else 0) +
          (if (1 : Fin 4) ∈ A then p 1 else 0) +
          (if (2 : Fin 4) ∈ A then p 2 else 0) +
          (if (3 : Fin 4) ∈ A then p 3 else 0) := by
        calc ∑ k ∈ A, p k = ∑ k : Fin 4, if k ∈ A then p k else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = _ := by rw [Fin.sum_univ_four]
      have hBs : ∑ k ∈ B, q₁ k = (if (0 : Fin 4) ∈ B then q₁ 0 else 0) +
          (if (1 : Fin 4) ∈ B then q₁ 1 else 0) +
          (if (2 : Fin 4) ∈ B then q₁ 2 else 0) +
          (if (3 : Fin 4) ∈ B then q₁ 3 else 0) := by
        calc ∑ k ∈ B, q₁ k = ∑ k : Fin 4, if k ∈ B then q₁ k else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = _ := by rw [Fin.sum_univ_four]
      have hBp : ∑ k ∈ B, p k = (if (0 : Fin 4) ∈ B then p 0 else 0) +
          (if (1 : Fin 4) ∈ B then p 1 else 0) +
          (if (2 : Fin 4) ∈ B then p 2 else 0) +
          (if (3 : Fin 4) ∈ B then p 3 else 0) := by
        calc ∑ k ∈ B, p k = ∑ k : Fin 4, if k ∈ B then p k else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = _ := by rw [Fin.sum_univ_four]
      simp only [h0A, h1A, h2A, h3A, h0B, h1B, h2B, h3B, ↓reduceIte] at hAs hAp hBs hBp
      linarith
  -- Step 3: `C₂ = {q ∈ C₁ | q 2 + q 3 = P {2, 3}}` is nonempty and compact; minimize `q 1` over `C₂`
  let C₂ : Set (Fin 4 → ℝ) := {q ∈ C₁ | q 2 + q 3 = P {2, 3}}
  have hC₂_ne : C₂.Nonempty := ⟨q₁, hq₁C₁, hq₁_23⟩
  have hC₂_cpt : IsCompact C₂ :=
    hC₁_cpt.inter_right
      (isClosed_eq ((continuous_apply (2 : Fin 4)).add (continuous_apply (3 : Fin 4)))
        continuous_const)
  obtain ⟨q, hqC₂, hq_min⟩ :=
    hC₂_cpt.exists_isMinOn hC₂_ne (continuous_apply (1 : Fin 4)).continuousOn
  have hq_core : q ∈ eventCore M := hqC₂.1.1
  have hq3 : q 3 = P {3} := hqC₂.1.2
  have hq23 : q 2 + q 3 = P {2, 3} := hqC₂.2
  -- A positive transfer from 1 to 0 fixes `q 2, q 3` and lowers `q 1`.
  -- If it remained in the core, it would stay in `C₂`, contradicting minimality.
  have hno01 : ∀ ε : ℝ, 0 < ε →
      (fun k : Fin 4 => q k + (if k = 0 then ε else 0) - (if k = 1 then ε else 0)) ∉
        eventCore M := by
    intro ε hε hmem
    have hmemC₂ : (fun k : Fin 4 => q k + (if k = 0 then ε else 0) - (if k = 1 then ε else 0)) ∈ C₂ := by
      refine ⟨⟨hmem, ?_⟩, ?_⟩
      · simp [hq3]
      · simp [hq23]
    have hle : q 1 ≤
        q 1 + (if (1 : Fin 4) = 0 then ε else 0) - (if (1 : Fin 4) = 1 then ε else 0) :=
      hq_min hmemC₂
    simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, add_zero] at hle
    linarith
  obtain ⟨A, h1A, h0A, hAtight⟩ :=
    exists_tight_of_no_transfer hM hq_core (by decide : (0 : Fin 4) ≠ 1) hno01
  refine ⟨q, hq_core, hq3, hq23, le_antisymm ?_ (naturalExtension_le hM fourMidGamble hq_core)⟩
  refine le_naturalExtension hM fourMidGamble fun r hr => ?_
  have hr_A : ∑ k ∈ A, q k ≤ ∑ k ∈ A, r k := by rw [hAtight]; exact hr.2 A
  have hr_3 : q 3 ≤ r 3 := by
    have h := hr.2 {3}; simpa [P, hq3] using h
  have hr_23 : q 2 + q 3 ≤ r 2 + r 3 := by
    have h := hr.2 {2, 3}
    simpa [P, hq23, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] using h
  have hq_mid : ∑ k : Fin 4, q k * fourMidGamble k = (1 / 2) * q 1 + (1 / 2) * q 2 + q 3 := by
    rw [Fin.sum_univ_four]; simp [fourMidGamble]; ring
  have hr_mid : ∑ k : Fin 4, r k * fourMidGamble k = (1 / 2) * r 1 + (1 / 2) * r 2 + r 3 := by
    rw [Fin.sum_univ_four]; simp [fourMidGamble]; ring
  rw [hq_mid, hr_mid]
  have hAs : ∑ k ∈ A, q k = (if (0 : Fin 4) ∈ A then q 0 else 0) +
      (if (1 : Fin 4) ∈ A then q 1 else 0) +
      (if (2 : Fin 4) ∈ A then q 2 else 0) +
      (if (3 : Fin 4) ∈ A then q 3 else 0) := by
    calc ∑ k ∈ A, q k = ∑ k : Fin 4, if k ∈ A then q k else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = _ := by rw [Fin.sum_univ_four]
  have hAr : ∑ k ∈ A, r k = (if (0 : Fin 4) ∈ A then r 0 else 0) +
      (if (1 : Fin 4) ∈ A then r 1 else 0) +
      (if (2 : Fin 4) ∈ A then r 2 else 0) +
      (if (3 : Fin 4) ∈ A then r 3 else 0) := by
    calc ∑ k ∈ A, r k = ∑ k : Fin 4, if k ∈ A then r k else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = _ := by rw [Fin.sum_univ_four]
  by_cases h2A : (2 : Fin 4) ∈ A <;> by_cases h3A : (3 : Fin 4) ∈ A <;>
  · simp only [h0A, h1A, h2A, h3A, ↓reduceIte] at hAs hAr
    linarith

/-- Upper sub-triangle (`b + c ≥ 1`) witness in `eventCore M`: there exists `q ∈ eventCore M`
simultaneously attaining `q 1 + q 2 + q 3 = P {1, 2, 3}`, `q 2 + q 3 = P {2, 3}`, and
`∑ i, q i * fourMidGamble i = naturalExtension M fourMidGamble`. -/
lemma exists_core_witness_upper_triangle {M : Set (Fin 4 → ℝ)} (hM : IsCredalSet M) :
    ∃ q ∈ eventCore M,
      q 1 + q 2 + q 3 = lowerProb M {1, 2, 3} ∧
      q 2 + q 3 = lowerProb M {2, 3} ∧
      ∑ i : Fin 4, q i * fourMidGamble i = naturalExtension M fourMidGamble := by
  set P : Finset (Fin 4) → ℝ := lowerProb M
  have hC := isCredalSet_eventCore hM
  -- Step 1: `D₁ = {q ∈ eventCore M | q 1 + q 2 + q 3 = P {1, 2, 3}}` is nonempty and compact
  let D₁ : Set (Fin 4 → ℝ) := {q ∈ eventCore M | q 1 + q 2 + q 3 = P {1, 2, 3}}
  have hD₁_ne : D₁.Nonempty := by
    obtain ⟨p, hpM, hp⟩ := lowerProb_attained hM {1, 2, 3}
    refine ⟨p, subset_eventCore hM hpM, ?_⟩
    have hsum : ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), p i = p 1 + p 2 + p 3 := by
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
    rw [← hsum]
    exact hp.symm
  have hD₁_cpt : IsCompact D₁ :=
    hC.2.1.inter_right
      (isClosed_eq
        (((continuous_apply (1 : Fin 4)).add (continuous_apply (2 : Fin 4))).add
          (continuous_apply (3 : Fin 4)))
        continuous_const)
  -- Step 2: minimize `q 2 + q 3` on `D₁` and show the minimum equals `P {2, 3}`
  obtain ⟨q₁, hq₁D₁, hq₁_min⟩ :=
    hD₁_cpt.exists_isMinOn hD₁_ne
      ((continuous_apply (2 : Fin 4)).add (continuous_apply (3 : Fin 4))).continuousOn
  have hq₁_23 : q₁ 2 + q₁ 3 = P {2, 3} := by
    have hge : P {2, 3} ≤ q₁ 2 + q₁ 3 := by
      have h := hq₁D₁.1.2 {2, 3}
      simpa [P, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] using h
    by_contra hneq
    have hgt : P {2, 3} < q₁ 2 + q₁ 3 := lt_of_le_of_ne hge (Ne.symm hneq)
    -- Neither `(1, 2)` nor `(1, 3)` transfer can remain in `eventCore M`
    have hno12 : ∀ ε : ℝ, 0 < ε →
        (fun k : Fin 4 => q₁ k + (if k = 1 then ε else 0) - (if k = 2 then ε else 0)) ∉
          eventCore M := by
      intro ε hε hmem
      have hmemD₁ : (fun k : Fin 4 => q₁ k + (if k = 1 then ε else 0) - (if k = 2 then ε else 0)) ∈ D₁ := by
        refine ⟨hmem, ?_⟩
        simp only [show (1 : Fin 4) ≠ 2 by decide, show (2 : Fin 4) ≠ 1 by decide,
          show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte,
          add_zero, sub_zero]
        linarith [hq₁D₁.2]
      have hle : q₁ 2 + q₁ 3 ≤
          (q₁ 2 + (if (2 : Fin 4) = 1 then ε else 0) - (if (2 : Fin 4) = 2 then ε else 0)) +
          (q₁ 3 + (if (3 : Fin 4) = 1 then ε else 0) - (if (3 : Fin 4) = 2 then ε else 0)) :=
        hq₁_min hmemD₁
      simp only [show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte, add_zero, sub_zero] at hle
      linarith
    have hno13 : ∀ ε : ℝ, 0 < ε →
        (fun k : Fin 4 => q₁ k + (if k = 1 then ε else 0) - (if k = 3 then ε else 0)) ∉
          eventCore M := by
      intro ε hε hmem
      have hmemD₁ : (fun k : Fin 4 => q₁ k + (if k = 1 then ε else 0) - (if k = 3 then ε else 0)) ∈ D₁ := by
        refine ⟨hmem, ?_⟩
        simp only [show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 1 by decide,
          show (2 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 1 by decide, ↓reduceIte,
          add_zero, sub_zero]
        linarith [hq₁D₁.2]
      have hle : q₁ 2 + q₁ 3 ≤
          (q₁ 2 + (if (2 : Fin 4) = 1 then ε else 0) - (if (2 : Fin 4) = 3 then ε else 0)) +
          (q₁ 3 + (if (3 : Fin 4) = 1 then ε else 0) - (if (3 : Fin 4) = 3 then ε else 0)) :=
        hq₁_min hmemD₁
      simp only [show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
        show (3 : Fin 4) ≠ 1 by decide, ↓reduceIte, add_zero, sub_zero] at hle
      linarith
    obtain ⟨A, h2A, h1A, hAtight⟩ :=
      exists_tight_of_no_transfer hM hq₁D₁.1 (by decide : (1 : Fin 4) ≠ 2) hno12
    obtain ⟨B, h3B, h1B, hBtight⟩ :=
      exists_tight_of_no_transfer hM hq₁D₁.1 (by decide : (1 : Fin 4) ≠ 3) hno13
    obtain ⟨p, hpM, hp23⟩ := lowerProb_attained hM {2, 3}
    have hp23' : P {2, 3} = p 2 + p 3 := by
      simpa [P, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] using hp23
    have hsum_q₁ := hq₁D₁.1.1.2
    have hsum_p := (hM.2.2.2 p hpM).2
    simp only [Fin.sum_univ_four] at hsum_q₁ hsum_p
    have h123_le : q₁ 1 + q₁ 2 + q₁ 3 ≤ p 1 + p 2 + p 3 := by
      have h := lowerProb_le hM {1, 2, 3} hpM
      have hsum : ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), p i = p 1 + p 2 + p 3 := by
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
      rw [hsum] at h
      linarith [hq₁D₁.2]
    have hA_le : ∑ k ∈ A, q₁ k ≤ ∑ k ∈ A, p k := by
      rw [hAtight]; exact lowerProb_le hM A hpM
    have hB_le : ∑ k ∈ B, q₁ k ≤ ∑ k ∈ B, p k := by
      rw [hBtight]; exact lowerProb_le hM B hpM
    by_cases h0A : (0 : Fin 4) ∈ A <;> by_cases h3A : (3 : Fin 4) ∈ A <;>
    by_cases h0B : (0 : Fin 4) ∈ B <;> by_cases h2B : (2 : Fin 4) ∈ B <;>
    · have hAs : ∑ k ∈ A, q₁ k = (if (0 : Fin 4) ∈ A then q₁ 0 else 0) +
          (if (1 : Fin 4) ∈ A then q₁ 1 else 0) +
          (if (2 : Fin 4) ∈ A then q₁ 2 else 0) +
          (if (3 : Fin 4) ∈ A then q₁ 3 else 0) := by
        calc ∑ k ∈ A, q₁ k = ∑ k : Fin 4, if k ∈ A then q₁ k else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = _ := by rw [Fin.sum_univ_four]
      have hAp : ∑ k ∈ A, p k = (if (0 : Fin 4) ∈ A then p 0 else 0) +
          (if (1 : Fin 4) ∈ A then p 1 else 0) +
          (if (2 : Fin 4) ∈ A then p 2 else 0) +
          (if (3 : Fin 4) ∈ A then p 3 else 0) := by
        calc ∑ k ∈ A, p k = ∑ k : Fin 4, if k ∈ A then p k else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = _ := by rw [Fin.sum_univ_four]
      have hBs : ∑ k ∈ B, q₁ k = (if (0 : Fin 4) ∈ B then q₁ 0 else 0) +
          (if (1 : Fin 4) ∈ B then q₁ 1 else 0) +
          (if (2 : Fin 4) ∈ B then q₁ 2 else 0) +
          (if (3 : Fin 4) ∈ B then q₁ 3 else 0) := by
        calc ∑ k ∈ B, q₁ k = ∑ k : Fin 4, if k ∈ B then q₁ k else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = _ := by rw [Fin.sum_univ_four]
      have hBp : ∑ k ∈ B, p k = (if (0 : Fin 4) ∈ B then p 0 else 0) +
          (if (1 : Fin 4) ∈ B then p 1 else 0) +
          (if (2 : Fin 4) ∈ B then p 2 else 0) +
          (if (3 : Fin 4) ∈ B then p 3 else 0) := by
        calc ∑ k ∈ B, p k = ∑ k : Fin 4, if k ∈ B then p k else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = _ := by rw [Fin.sum_univ_four]
      simp only [h0A, h1A, h2A, h3A, h0B, h1B, h2B, h3B, ↓reduceIte] at hAs hAp hBs hBp
      linarith
  -- Step 3: `D₂ = {q ∈ D₁ | q 2 + q 3 = P {2, 3}}` is nonempty and compact; minimize `q 3` over `D₂`
  let D₂ : Set (Fin 4 → ℝ) := {q ∈ D₁ | q 2 + q 3 = P {2, 3}}
  have hD₂_ne : D₂.Nonempty := ⟨q₁, hq₁D₁, hq₁_23⟩
  have hD₂_cpt : IsCompact D₂ :=
    hD₁_cpt.inter_right
      (isClosed_eq ((continuous_apply (2 : Fin 4)).add (continuous_apply (3 : Fin 4)))
        continuous_const)
  obtain ⟨q, hqD₂, hq_min⟩ :=
    hD₂_cpt.exists_isMinOn hD₂_ne (continuous_apply (3 : Fin 4)).continuousOn
  have hq_core : q ∈ eventCore M := hqD₂.1.1
  have hq123 : q 1 + q 2 + q 3 = P {1, 2, 3} := hqD₂.1.2
  have hq23 : q 2 + q 3 = P {2, 3} := hqD₂.2
  -- A positive transfer from 3 to 2 preserves `q 1 + q 2 + q 3` and `q 2 + q 3` and lowers `q 3`.
  -- If it remained in the core, it would stay in `D₂`, contradicting minimality.
  have hno23 : ∀ ε : ℝ, 0 < ε →
      (fun k : Fin 4 => q k + (if k = 2 then ε else 0) - (if k = 3 then ε else 0)) ∉
        eventCore M := by
    intro ε hε hmem
    have hmemD₂ : (fun k : Fin 4 => q k + (if k = 2 then ε else 0) - (if k = 3 then ε else 0)) ∈ D₂ := by
      refine ⟨⟨hmem, ?_⟩, ?_⟩
      · simp only [show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte,
          add_zero, sub_zero]
        linarith [hq123]
      · simp only [show (2 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte,
          add_zero, sub_zero]
        linarith [hq23]
    have hle : q 3 ≤
        q 3 + (if (3 : Fin 4) = 2 then ε else 0) - (if (3 : Fin 4) = 3 then ε else 0) :=
      hq_min hmemD₂
    simp only [show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte, add_zero] at hle
    linarith
  obtain ⟨A, h3A, h2A, hAtight⟩ :=
    exists_tight_of_no_transfer hM hq_core (by decide : (2 : Fin 4) ≠ 3) hno23
  refine ⟨q, hq_core, hq123, hq23, le_antisymm ?_ (naturalExtension_le hM fourMidGamble hq_core)⟩
  refine le_naturalExtension hM fourMidGamble fun r hr => ?_
  have hr_A : ∑ k ∈ A, q k ≤ ∑ k ∈ A, r k := by rw [hAtight]; exact hr.2 A
  have hr_123 : q 1 + q 2 + q 3 ≤ r 1 + r 2 + r 3 := by
    have h := hr.2 {1, 2, 3}
    have hsum : ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), r i = r 1 + r 2 + r 3 := by
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
    rw [hsum] at h
    linarith [hq123]
  have hr_23 : q 2 + q 3 ≤ r 2 + r 3 := by
    have h := hr.2 {2, 3}
    simpa [P, hq23, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] using h
  have hsum_q := hq_core.1.2
  have hsum_r := hr.1.2
  simp only [Fin.sum_univ_four] at hsum_q hsum_r
  have hq_mid : ∑ k : Fin 4, q k * fourMidGamble k = (1 / 2) * q 1 + (1 / 2) * q 2 + q 3 := by
    rw [Fin.sum_univ_four]; simp [fourMidGamble]; ring
  have hr_mid : ∑ k : Fin 4, r k * fourMidGamble k = (1 / 2) * r 1 + (1 / 2) * r 2 + r 3 := by
    rw [Fin.sum_univ_four]; simp [fourMidGamble]; ring
  rw [hq_mid, hr_mid]
  have hAs : ∑ k ∈ A, q k = (if (0 : Fin 4) ∈ A then q 0 else 0) +
      (if (1 : Fin 4) ∈ A then q 1 else 0) +
      (if (2 : Fin 4) ∈ A then q 2 else 0) +
      (if (3 : Fin 4) ∈ A then q 3 else 0) := by
    calc ∑ k ∈ A, q k = ∑ k : Fin 4, if k ∈ A then q k else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = _ := by rw [Fin.sum_univ_four]
  have hAr : ∑ k ∈ A, r k = (if (0 : Fin 4) ∈ A then r 0 else 0) +
      (if (1 : Fin 4) ∈ A then r 1 else 0) +
      (if (2 : Fin 4) ∈ A then r 2 else 0) +
      (if (3 : Fin 4) ∈ A then r 3 else 0) := by
    calc ∑ k ∈ A, r k = ∑ k : Fin 4, if k ∈ A then r k else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = _ := by rw [Fin.sum_univ_four]
  by_cases h0A : (0 : Fin 4) ∈ A <;> by_cases h1A : (1 : Fin 4) ∈ A <;>
  · simp only [h0A, h1A, h2A, h3A, ↓reduceIte] at hAs hAr
    linarith

/-- Four-state upper bound: on 4 states, every credal set `M` and unit-range gamble
`f ∈ [0, 1]^4` satisfy `naturalExtension M f - choquetIntegral (lowerProb M) f ≤ 1 / 4`
(strictly below the arbitrary-credal-set ceiling `8 / 27`). -/
theorem pure_event_gap_four_le_quarter (M : Set (Fin 4 → ℝ)) (hM : IsCredalSet M)
    (f : Fin 4 → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    naturalExtension M f - choquetIntegral (lowerProb M) f ≤ 1 / 4 := by
  -- Sort `f` via `Tuple.sort f`
  let σ : Equiv.Perm (Fin 4) := Tuple.sort f
  let M' : Set (Fin 4 → ℝ) := permuteCredal σ M
  let g : Fin 4 → ℝ := f ∘ σ
  have hM' : IsCredalSet M' := isCredalSet_permuteCredal σ hM
  have hg_mono : Monotone g := Tuple.monotone_sort f
  have hg : ∀ i : Fin 4, 0 ≤ g i ∧ g i ≤ 1 := fun i => hf (σ i)
  rw [← naturalExtension_permuteCredal σ M f, ← choquetIntegral_permuteCredal σ M f]
  change naturalExtension M' g - choquetIntegral (lowerProb M') g ≤ 1 / 4
  have h03 : g 0 ≤ g 3 := hg_mono (by decide)
  rcases eq_or_lt_of_le h03 with heq | hlt
  · -- Constant gamble
    have hconst : g = fun _ => g 0 := by
      ext i
      have hle1 : g 0 ≤ g i := hg_mono (Fin.zero_le i)
      have hle2 : g i ≤ g 3 := hg_mono (by fin_cases i <;> decide)
      linarith
    rw [hconst, naturalExtension, lowerPrevision_const (isCredalSet_eventCore hM') (g 0),
      choquetIntegral_const (by omega : 0 < 4) _ (g 0), lowerProb_univ hM', mul_one, sub_self]
    norm_num
  · -- Normalize to `h i = (g i - g 0) / (g 3 - g 0)` with `h 0 = 0 ≤ h 1 ≤ h 2 ≤ h 3 = 1`
    set α : ℝ := g 3 - g 0
    have hα_pos : 0 < α := by linarith
    have hα_le1 : α ≤ 1 := by linarith [(hg 0).1, (hg 3).2]
    let h : Fin 4 → ℝ := fun i => (g i - g 0) / α
    have hh0 : h 0 = 0 := by simp [h]
    have hh3 : h 3 = 1 := by simp [h, α, div_self hα_pos.ne']
    have hh_mono : Monotone h := fun i j hij =>
      div_le_div_of_nonneg_right (sub_le_sub_right (hg_mono hij) _) hα_pos.le
    have hg_eq : g = fun i => α * h i + g 0 := by
      ext i; dsimp only [h]; field_simp [hα_pos.ne']; ring
    have hscale :
        naturalExtension M' g - choquetIntegral (lowerProb M') g =
          α * (naturalExtension M' h - choquetIntegral (lowerProb M') h) := by
      rw [hg_eq, naturalExtension, lowerPrevision_add_const (isCredalSet_eventCore hM') _ (g 0),
        lowerPrevision_smul_nonneg (isCredalSet_eventCore hM') h hα_pos.le,
        choquetIntegral_add_const (by omega : 0 < 4) _ (lowerProb_univ hM') _ (g 0),
        choquetIntegral_smul_pos (by omega : 0 < 4) _ h hα_pos]
      unfold naturalExtension
      ring
    have hgap_nn : 0 ≤ naturalExtension M' h - choquetIntegral (lowerProb M') h := by
      linarith [choquet_le_naturalExtension_real M' hM' h]
    suffices hh_le : naturalExtension M' h - choquetIntegral (lowerProb M') h ≤ 1 / 4 by
      rw [hscale]
      nlinarith
    -- Now prove the `1 / 4` bound for normalized `h` using the two sub-triangles
    have hmid_mono : Monotone fourMidGamble := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (dsimp [fourMidGamble]; norm_num)
    have hmid_choq :
        choquetIntegral (lowerProb M') fourMidGamble =
          (1 / 2) * lowerProb M' {1, 2, 3} + (1 / 2) * lowerProb M' {3} := by
      rw [choquetIntegral_four_monotone hM' hmid_mono rfl rfl]
      change (1 / 2 : ℝ) * lowerProb M' {1, 2, 3} +
          (1 / 2 - 1 / 2) * lowerProb M' {2, 3} + (1 - 1 / 2) * lowerProb M' {3} = _
      ring
    have hh_choq := choquetIntegral_four_monotone hM' hh_mono hh0 hh3
    have hmid_gap := fourMidGamble_gap_le_quarter hM'
    have hmid_nn : 0 ≤ naturalExtension M' fourMidGamble -
        choquetIntegral (lowerProb M') fourMidGamble := by
      linarith [choquet_le_naturalExtension_real M' hM' fourMidGamble]
    have hb0 : 0 ≤ h 1 := by rw [← hh0]; exact hh_mono (by decide)
    have hbc : h 1 ≤ h 2 := hh_mono (by decide)
    have hc1 : h 2 ≤ 1 := by rw [← hh3]; exact hh_mono (by decide)
    by_cases htri : h 1 + h 2 ≤ 1
    · -- Lower triangle `b + c ≤ 1`
      obtain ⟨q, hq_core, hq3, hq23, hq_mid⟩ := exists_core_witness_lower_triangle hM'
      have hnat_le : naturalExtension M' h ≤ ∑ i : Fin 4, q i * h i :=
        naturalExtension_le hM' h hq_core
      have hqh : ∑ i : Fin 4, q i * h i = q 1 * h 1 + q 2 * h 2 + q 3 := by
        rw [Fin.sum_univ_four, hh0, hh3]; ring
      have hqmid' : (1 / 2) * q 1 + (1 / 2) * q 2 + q 3 = naturalExtension M' fourMidGamble := by
        rw [← hq_mid, Fin.sum_univ_four]; simp [fourMidGamble]; ring
      have hident :
          (∑ i : Fin 4, q i * h i) - choquetIntegral (lowerProb M') h =
            (2 * h 1) * (naturalExtension M' fourMidGamble -
              choquetIntegral (lowerProb M') fourMidGamble) := by
        rw [hqh, hh_choq, hmid_choq, ← hqmid', ← hq3, ← hq23]
        ring
      have h2b_le1 : 2 * h 1 ≤ 1 := by linarith
      nlinarith
    · -- Upper triangle `b + c ≥ 1`
      push Not at htri
      obtain ⟨q, hq_core, hq123, hq23, hq_mid⟩ := exists_core_witness_upper_triangle hM'
      have hnat_le : naturalExtension M' h ≤ ∑ i : Fin 4, q i * h i :=
        naturalExtension_le hM' h hq_core
      have hqh : ∑ i : Fin 4, q i * h i = q 1 * h 1 + q 2 * h 2 + q 3 := by
        rw [Fin.sum_univ_four, hh0, hh3]; ring
      have hqmid' : (1 / 2) * q 1 + (1 / 2) * q 2 + q 3 = naturalExtension M' fourMidGamble := by
        rw [← hq_mid, Fin.sum_univ_four]; simp [fourMidGamble]; ring
      have hident :
          (∑ i : Fin 4, q i * h i) - choquetIntegral (lowerProb M') h =
            (2 - 2 * h 2) * (naturalExtension M' fourMidGamble -
              choquetIntegral (lowerProb M') fourMidGamble) := by
        rw [hqh, hh_choq, hmid_choq, ← hqmid', ← hq123, ← hq23]
        ring
      have h2c_le1 : 2 - 2 * h 2 ≤ 1 := by linarith
      nlinarith

/-! ### Explicit 4-state attainment of `1 / 4` -/

/-- Four-state attainment (existence-only comparison): there exist a credal set `M` on `Fin 4`
and a unit gamble `f ∈ [0, 1]^4` attaining `naturalExtension M f - choquetIntegral (lowerProb M) f = 1 / 4`
(proved here using `conv {(1/2, 0, 0, 1/2), (0, 1/2, 1/2, 0)}` and `fourMidGamble = (0, 1/2, 1/2, 1)`). -/
theorem pure_event_gap_four_attained :
    ∃ (M : Set (Fin 4 → ℝ)) (f : Fin 4 → ℝ),
      IsCredalSet M ∧
      (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
      naturalExtension M f - choquetIntegral (lowerProb M) f = 1 / 4 := by
  let v : Fin 2 → Fin 4 → ℝ := ![
    ![1 / 2, 0, 0, 1 / 2],
    ![0, 1 / 2, 1 / 2, 0]
  ]
  have hv : ∀ j : Fin 2, IsProbDist (v j) := by
    intro j
    fin_cases j
    · refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> simp [v]
      · simp [v, Fin.sum_univ_four]; norm_num
    · refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> simp [v]
      · simp [v, Fin.sum_univ_four]; norm_num
  let M : Set (Fin 4 → ℝ) := convexHull ℝ (Set.range v)
  have hM : IsCredalSet M := isCredalSet_convexHull_range (by omega : 0 < 2) v hv
  have hf : ∀ i : Fin 4, 0 ≤ fourMidGamble i ∧ fourMidGamble i ≤ 1 := by
    intro i; fin_cases i <;> simp [fourMidGamble] <;> norm_num
  have hv0M : v 0 ∈ M := subset_convexHull ℝ _ ⟨0, rfl⟩
  have hv1M : v 1 ∈ M := subset_convexHull ℝ _ ⟨1, rfl⟩
  -- Lower probability bounds for `{1, 3}` and `{2, 3}` are both `≥ 1/2`
  have hP13 : (1 / 2 : ℝ) ≤ lowerProb M {1, 3} := by
    refine le_lowerProb hM {1, 3} fun p hp => ?_
    have hconv : Convex ℝ {p : Fin 4 → ℝ | (1 / 2 : ℝ) ≤ ∑ i ∈ ({1, 3} : Finset (Fin 4)), p i} := by
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      change (1 / 2 : ℝ) ≤ ∑ i ∈ ({1, 3} : Finset (Fin 4)), (a • p₁ + b • p₂) i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      calc (1 / 2 : ℝ) = (a + b) * (1 / 2) := by rw [hab, one_mul]
        _ = a * (1 / 2) + b * (1 / 2) := by ring
        _ ≤ a * ∑ i ∈ ({1, 3} : Finset (Fin 4)), p₁ i + b * ∑ i ∈ ({1, 3} : Finset (Fin 4)), p₂ i :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb)
    have hsub : M ⊆ {p : Fin 4 → ℝ | (1 / 2 : ℝ) ≤ ∑ i ∈ ({1, 3} : Finset (Fin 4)), p i} :=
      convexHull_min (by
        rintro _ ⟨j, rfl⟩
        change (1 / 2 : ℝ) ≤ ∑ i ∈ ({1, 3} : Finset (Fin 4)), v j i
        rw [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)]
        fin_cases j <;> simp [v]) hconv
    exact hsub hp
  have hP23 : (1 / 2 : ℝ) ≤ lowerProb M {2, 3} := by
    refine le_lowerProb hM {2, 3} fun p hp => ?_
    have hconv : Convex ℝ {p : Fin 4 → ℝ | (1 / 2 : ℝ) ≤ ∑ i ∈ ({2, 3} : Finset (Fin 4)), p i} := by
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      change (1 / 2 : ℝ) ≤ ∑ i ∈ ({2, 3} : Finset (Fin 4)), (a • p₁ + b • p₂) i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      calc (1 / 2 : ℝ) = (a + b) * (1 / 2) := by rw [hab, one_mul]
        _ = a * (1 / 2) + b * (1 / 2) := by ring
        _ ≤ a * ∑ i ∈ ({2, 3} : Finset (Fin 4)), p₁ i + b * ∑ i ∈ ({2, 3} : Finset (Fin 4)), p₂ i :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb)
    have hsub : M ⊆ {p : Fin 4 → ℝ | (1 / 2 : ℝ) ≤ ∑ i ∈ ({2, 3} : Finset (Fin 4)), p i} :=
      convexHull_min (by
        rintro _ ⟨j, rfl⟩
        change (1 / 2 : ℝ) ≤ ∑ i ∈ ({2, 3} : Finset (Fin 4)), v j i
        rw [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
        fin_cases j <;> simp [v]) hconv
    exact hsub hp
  -- Hence `naturalExtension M fourMidGamble ≥ 1/2`
  have hnat_ge : (1 / 2 : ℝ) ≤ naturalExtension M fourMidGamble := by
    refine le_naturalExtension hM fourMidGamble fun q hq => ?_
    have h13 : (1 / 2 : ℝ) ≤ q 1 + q 3 := by
      have h := hq.2 {1, 3}
      rw [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)] at h
      linarith
    have h23 : (1 / 2 : ℝ) ≤ q 2 + q 3 := by
      have h := hq.2 {2, 3}
      rw [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] at h
      linarith
    rw [Fin.sum_univ_four]
    simp only [fourMidGamble, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  -- Upper bounds on Choquet tails: `P {1, 2, 3} ≤ 1/2` (via `v 0`) and `P {3} ≤ 0` (via `v 1`)
  have hP123_le : lowerProb M {1, 2, 3} ≤ 1 / 2 := by
    have h := lowerProb_le hM {1, 2, 3} hv0M
    have hsum : ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), v 0 i = 1 / 2 := by
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp [v]
    linarith
  have hP3_le : lowerProb M {3} ≤ 0 := by
    have h := lowerProb_le hM {3} hv1M
    simpa [v] using h
  have hmid_mono : Monotone fourMidGamble := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp [fourMidGamble]; norm_num)
  have hchoq_le : choquetIntegral (lowerProb M) fourMidGamble ≤ 1 / 4 := by
    rw [choquetIntegral_four_monotone hM hmid_mono rfl rfl]
    change (1 / 2 : ℝ) * lowerProb M {1, 2, 3} +
        (1 / 2 - 1 / 2) * lowerProb M {2, 3} + (1 - 1 / 2) * lowerProb M {3} ≤ 1 / 4
    linarith
  have hub := pure_event_gap_four_le_quarter M hM fourMidGamble hf
  exact ⟨M, fourMidGamble, hM, hf, by linarith⟩

end CoherentPrevisionChoquetGap
