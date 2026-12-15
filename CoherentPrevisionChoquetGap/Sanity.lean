/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoherentPrevisionChoquetGap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses (`CoherentPrevisionChoquetGap.Sanity`)

Affirmative and negative unit tests for all 9 public definitions in `Challenge.lean`
(`IsProbDist`, `IsCredalSet`, `lowerProb`, `eventCore`, `lowerPrevision`, `naturalExtension`,
`choquetIntegral`, `tvDist`, `tvHausdorffCore`), plus explicit hypothesis-satisfiability
witnesses for every binder-bearing compared theorem in `Challenge.lean`.
-/

@[expose] public section

namespace CoherentPrevisionChoquetGap.Sanity

open CoherentPrevisionChoquetGap

/-! ### 1. `IsProbDist` affirmative & negative tests -/

theorem isProbDist_point_zero : IsProbDist (![(1 : ℝ), 0]) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]

theorem isProbDist_uniform_two : IsProbDist (![(1 / 2 : ℝ), 1 / 2]) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num

theorem not_isProbDist_neg_entry : ¬ IsProbDist (![(-1 : ℝ), 2]) := by
  rintro ⟨hnn, _⟩
  have h0 := hnn 0
  norm_num at h0

theorem not_isProbDist_bad_sum : ¬ IsProbDist (![(1 / 2 : ℝ), 1 / 3]) := by
  rintro ⟨_, hsum⟩
  simp [Fin.sum_univ_two] at hsum
  norm_num at hsum

/-! ### 2. `IsCredalSet` affirmative & negative tests -/

theorem isCredalSet_singleton_point : IsCredalSet ({![(1 : ℝ), 0]} : Set (Fin 2 → ℝ)) :=
  isCredalSet_singleton isProbDist_point_zero

theorem not_isCredalSet_empty : ¬ IsCredalSet (∅ : Set (Fin 2 → ℝ)) := by
  rintro ⟨hne, _, _, _⟩
  exact hne.ne_empty rfl

theorem not_isCredalSet_two_points :
    ¬ IsCredalSet ({![(1 : ℝ), 0], ![(0 : ℝ), 1]} : Set (Fin 2 → ℝ)) := by
  rintro ⟨_, _, hconv, _⟩
  have hmem := hconv (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rcases hmem with h1 | h2
  · have h0 := congr_fun h1 0; simp at h0
  · have h0 := congr_fun h2 0; simp at h0

/-! ### 3. `lowerProb` affirmative & negative tests -/

theorem lowerProb_singleton_event :
    lowerProb ({![(1 / 2 : ℝ), 1 / 2]} : Set (Fin 2 → ℝ)) {0} = 1 / 2 := by
  unfold lowerProb
  simp

theorem lowerProb_extremal_three_ne_one :
    lowerProb (extremalCredal 1) ({2} : Finset (Fin 3)) ≠ 1 := by
  have hle : lowerProb (extremalCredal 1) ({2} : Finset (Fin 3)) ≤
      ∑ i ∈ ({2} : Finset (Fin 3)), extremalVertex 1 0 i :=
    lowerProb_le (isCredalSet_extremalCredal le_rfl) {2} (subset_convexHull ℝ _ ⟨0, rfl⟩)
  have hv : ∑ i ∈ ({2} : Finset (Fin 3)), extremalVertex 1 0 i = 1 / 2 := by
    simp [extremalVertex, extremalRatio]
    norm_num
  linarith

/-! ### 4. `eventCore` affirmative & negative tests -/

theorem eventCore_contains_off_chain_witness :
    extremalCoreWitness 1 ∈ eventCore (extremalCredal 1) :=
  extremalCoreWitness_mem_eventCore le_rfl

theorem not_mem_eventCore_violating_singleton :
    (![(0 : ℝ), 1]) ∉ eventCore ({![(1 : ℝ), 0]} : Set (Fin 2 → ℝ)) := by
  rintro ⟨_, hdom⟩
  have h0 := hdom {0}
  rw [lowerProb] at h0
  simp at h0
  linarith

/-! ### 5. `lowerPrevision` affirmative & negative tests -/

theorem lowerPrevision_extremal_one :
    lowerPrevision (extremalCredal 1) (extremalGamble 1) = 1 / 2 := by
  rw [extremalCredal_lowerPrevision le_rfl]
  simp [extremalRatio]
  norm_num

theorem lowerPrevision_extremal_one_ne_zero :
    lowerPrevision (extremalCredal 1) (extremalGamble 1) ≠ 0 := by
  rw [lowerPrevision_extremal_one]
  norm_num

/-! ### 6. `naturalExtension` affirmative & negative tests -/

theorem naturalExtension_extremal_one :
    naturalExtension (extremalCredal 1) (extremalGamble 1) = 1 / 4 := by
  have h1 := extremalCredal_lowerPrevision (r := 1) le_rfl
  have h2 := (extremal_exact_identities (r := 1) le_rfl).2.1
  simp only [extremalRatio] at h1
  norm_num at h1 h2
  linarith

theorem naturalExtension_ne_lowerPrevision_extremal_one :
    naturalExtension (extremalCredal 1) (extremalGamble 1) ≠
      lowerPrevision (extremalCredal 1) (extremalGamble 1) := by
  rw [naturalExtension_extremal_one, lowerPrevision_extremal_one]
  norm_num

/-! ### 7. `choquetIntegral` affirmative & negative tests -/

theorem choquetIntegral_extremal_one :
    choquetIntegral (lowerProb (extremalCredal 1)) (extremalGamble 1) = 1 / 4 := by
  have h1 := extremalCredal_lowerPrevision (r := 1) le_rfl
  have h2 := (extremal_exact_identities (r := 1) le_rfl).1
  simp only [extremalRatio] at h1
  norm_num at h1 h2
  linarith

theorem choquetIntegral_additive_sanity :
    choquetIntegral (fun A : Finset (Fin 2) => ∑ i ∈ A, (![(1 / 3 : ℝ), 2 / 3]) i) ![0, 1] =
      2 / 3 := by
  rw [choquetIntegral_additive (by omega : 0 < 2)]
  simp [Fin.sum_univ_two]

theorem choquetIntegral_extremal_one_ne_lowerPrevision :
    choquetIntegral (lowerProb (extremalCredal 1)) (extremalGamble 1) ≠
      lowerPrevision (extremalCredal 1) (extremalGamble 1) := by
  rw [choquetIntegral_extremal_one, lowerPrevision_extremal_one]
  norm_num

theorem choquetIntegral_ne_naturalExtension_four_witness :
    ∃ (M : Set (Fin 4 → ℝ)) (f : Fin 4 → ℝ),
      IsCredalSet M ∧ choquetIntegral (lowerProb M) f ≠ naturalExtension M f := by
  obtain ⟨M, f, hM, _, hgap⟩ := pure_event_gap_four_attained
  exact ⟨M, f, hM, by linarith⟩

/-! ### 8. `tvDist` affirmative & negative tests -/

theorem tvDist_point_masses_eq_one :
    tvDist (![(1 : ℝ), 0]) (![(0 : ℝ), 1]) = 1 := by
  unfold tvDist
  simp [Fin.sum_univ_two]
  norm_num

theorem tvDist_self_eq_zero (p : Fin 2 → ℝ) : tvDist p p = 0 := by
  unfold tvDist
  simp

theorem tvDist_point_masses_ne_zero :
    tvDist (![(1 : ℝ), 0]) (![(0 : ℝ), 1]) ≠ 0 := by
  rw [tvDist_point_masses_eq_one]
  norm_num

/-! ### 9. `tvHausdorffCore` affirmative & negative tests -/

theorem tvHausdorffCore_extremal_one :
    tvHausdorffCore (extremalCredal 1) = 1 / 4 := by
  have h := (extremal_exact_identities (r := 1) le_rfl).2.2
  norm_num at h
  exact h

theorem tvHausdorffCore_extremal_one_ne_zero :
    tvHausdorffCore (extremalCredal 1) ≠ 0 := by
  rw [tvHausdorffCore_extremal_one]
  norm_num

/-! ### 10. Hypothesis-satisfiability witnesses for all binder-bearing theorems -/

theorem choquetIntegral_eq_sorted_perm_sum_nonvacuous :
    ∃ (m : ℕ) (P : Finset (Fin (m + 1)) → ℝ) (_ : P Finset.univ = 1)
      (f : Fin (m + 1) → ℝ) (σ : Equiv.Perm (Fin (m + 1))) (_ : Monotone (f ∘ σ)), True :=
  ⟨1, fun A => ∑ i ∈ A, (![(1 : ℝ), 0]) i, by simp [Fin.sum_univ_two], ![0, 1], Equiv.refl _,
    by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all, trivial⟩

theorem choquet_le_naturalExtension_nonvacuous :
    ∃ (n : ℕ) (M : Set (Fin n → ℝ)) (_ : IsCredalSet M)
      (f : Fin n → ℝ) (_ : ∀ i, 0 ≤ f i ∧ f i ≤ 1), True :=
  ⟨3, extremalCredal 1, isCredalSet_extremalCredal le_rfl, extremalGamble 1,
    extremalGamble_unit le_rfl, trivial⟩

theorem naturalExtension_le_lowerPrevision_nonvacuous :
    ∃ (n : ℕ) (M : Set (Fin n → ℝ)) (_ : IsCredalSet M)
      (f : Fin n → ℝ) (_ : ∀ i, 0 ≤ f i ∧ f i ≤ 1), True :=
  ⟨3, extremalCredal 1, isCredalSet_extremalCredal le_rfl, extremalGamble 1,
    extremalGamble_unit le_rfl, trivial⟩

theorem credal_choquet_gap_le_finite_range_nonvacuous :
    ∃ (n k : ℕ) (_ : 2 ≤ n) (_ : 2 ≤ k) (M : Set (Fin n → ℝ)) (_ : IsCredalSet M)
      (f : Fin n → ℝ) (_ : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
      (_ : (Finset.univ.image f).card ≤ k), True :=
  ⟨3, 3, by omega, by omega, extremalCredal 1, isCredalSet_extremalCredal le_rfl,
    extremalGamble 1, extremalGamble_unit le_rfl,
    by calc (Finset.univ.image (extremalGamble 1)).card ≤ (Finset.univ : Finset (Fin 3)).card :=
              Finset.card_image_le
          _ = 3 := by simp,
    trivial⟩

theorem credal_choquet_gap_le_exact_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (M : Set (Fin n → ℝ)) (_ : IsCredalSet M)
      (f : Fin n → ℝ) (_ : ∀ i, 0 ≤ f i ∧ f i ≤ 1), True :=
  ⟨3, by omega, extremalCredal 1, isCredalSet_extremalCredal le_rfl, extremalGamble 1,
    extremalGamble_unit le_rfl, trivial⟩

theorem tvHausdorff_duality_nonvacuous :
    ∃ (n : ℕ) (M : Set (Fin n → ℝ)) (_ : IsCredalSet M), True :=
  ⟨3, extremalCredal 1, isCredalSet_extremalCredal le_rfl, trivial⟩

theorem simultaneous_event_core_attainment_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨3, by omega, trivial⟩

theorem pure_event_gap_le_three_eq_zero_nonvacuous :
    ∃ (n : ℕ) (_ : n ≤ 3) (M : Set (Fin n → ℝ)) (_ : IsCredalSet M)
      (f : Fin n → ℝ) (_ : ∀ i, 0 ≤ f i ∧ f i ≤ 1), True :=
  ⟨3, le_rfl, extremalCredal 1, isCredalSet_extremalCredal le_rfl, extremalGamble 1,
    extremalGamble_unit le_rfl, trivial⟩

theorem pure_event_gap_four_le_quarter_nonvacuous :
    ∃ (M : Set (Fin 4 → ℝ)) (_ : IsCredalSet M)
      (f : Fin 4 → ℝ) (_ : ∀ i, 0 ≤ f i ∧ f i ≤ 1), True := by
  obtain ⟨M, f, hM, hf, _⟩ := pure_event_gap_four_attained
  exact ⟨M, hM, f, hf, trivial⟩

theorem rational_cyclic_replication_nonvacuous :
    ∃ (n : ℕ) (M : Set (Fin n → ℝ)) (_ : IsCredalSet M)
      (c d : Fin n → ℕ) (_ : ∀ i, 0 < d i) (_ : ∀ i, c i ≤ d i)
      (f : Fin n → ℝ) (_ : ∀ i, f i = (c i : ℝ) / (d i : ℝ)), True :=
  ⟨2, {![(1 : ℝ), 0]}, isCredalSet_singleton_point, ![0, 1], ![1, 2],
    fun i => by fin_cases i <;> decide,
    fun i => by fin_cases i <;> decide,
    ![(0 : ℝ), 1 / 2],
    fun i => by fin_cases i <;> simp,
    trivial⟩

theorem pure_event_family_attains_exact_nonvacuous :
    ∃ (r : ℕ) (_ : 1 ≤ r), True :=
  ⟨1, le_rfl, trivial⟩

theorem exists_tight_of_no_transfer_nonvacuous :
    ∃ (n : ℕ) (M : Set (Fin n → ℝ)) (_ : IsCredalSet M)
      (q : Fin n → ℝ) (_ : q ∈ eventCore M) (i j : Fin n) (_ : i ≠ j)
      (_ : ∀ ε : ℝ, 0 < ε →
        (fun k => q k + (if k = i then ε else 0) - (if k = j then ε else 0)) ∉ eventCore M),
      True := by
  refine ⟨2, {![(1 : ℝ), 0]}, isCredalSet_singleton_point, ![(1 : ℝ), 0],
    subset_eventCore isCredalSet_singleton_point (by simp), (0 : Fin 2), (1 : Fin 2),
    by decide, ?_, trivial⟩
  intro ε hε hmem
  have h1 := hmem.1.1 (1 : Fin 2)
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, show (1 : Fin 2) ≠ 0 by decide,
    ↓reduceIte] at h1
  linarith

end CoherentPrevisionChoquetGap.Sanity
