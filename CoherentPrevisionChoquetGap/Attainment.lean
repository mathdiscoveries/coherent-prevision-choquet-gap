/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import CoherentPrevisionChoquetGap.UpperBound
public import CoherentPrevisionChoquetGap.Duality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous Exact Event-Core Attainment and Finite Triple Equality

Constructs explicit witnesses for `simultaneous_event_core_attainment` (an existence-only
compared theorem): for every `n ≥ 3` (`n = r + 2`, `r ≥ 1`), an explicit `(r + 1)`-vertex
rational credal set `extremalCredal r`, unit-range gamble `extremalGamble r`, and event-core
witness `extremalCoreWitness r` (and a separate singleton point-mass witness for `n = 2`,
where `eventCore M = M` and the gap is `0`) simultaneously attaining `((n - 2) / (n - 1)) ^ (n - 1)`
for:
1. the credal-Choquet gap `lowerPrevision M_n f_n - choquetIntegral (lowerProb M_n) f_n`,
2. the credal-to-natural-extension gap `lowerPrevision M_n f_n - naturalExtension M_n f_n`, and
3. the directed total-variation Hausdorff distance `tvHausdorffCore M_n`.

The explicit `r`-parameterized witnesses (`n = r + 2`, `r ≥ 1`) are exported for reuse in the
rational cyclic replication construction of the pure-event `1 / e` family.
-/

@[expose] public section

namespace CoherentPrevisionChoquetGap

/-- Ratio parameter `a(r) = r / (r + 1)` for `r ≥ 1`. -/
noncomputable def extremalRatio (r : ℕ) : ℝ := (r : ℝ) / ((r : ℝ) + 1)

/-- Extremal rational gamble on `Fin (r + 2)`: `f(j) = 1 - a^j` for `0 ≤ j ≤ r`, `f(r + 1) = 1`. -/
noncomputable def extremalGamble (r : ℕ) : Fin (r + 2) → ℝ :=
  fun i => if i.1 ≤ r then 1 - (extremalRatio r) ^ i.1 else 1

/-- The `j`-th vertex distribution `p^(j) = a^(r - j) e_j + (1 - a^(r - j)) e_{r+1}` of the
extremal `(r + 1)`-vertex credal set on `Fin (r + 2)`. -/
noncomputable def extremalVertex (r : ℕ) (j : Fin (r + 1)) : Fin (r + 2) → ℝ :=
  fun i =>
    if i.1 = j.1 then (extremalRatio r) ^ (r - j.1)
    else if i.1 = r + 1 then 1 - (extremalRatio r) ^ (r - j.1)
    else 0

/-- Extremal `(r + 1)`-vertex rational credal set `M_{r+2} = conv {p^(0), ..., p^(r)}`. -/
noncomputable def extremalCredal (r : ℕ) : Set (Fin (r + 2) → ℝ) :=
  convexHull ℝ (Set.range (extremalVertex r))

/-- Off-chain event-core witness `q^*_{r+2}` on `Fin (r + 2)`:
`q^*(0) = a^r`, `q^*(i) = a^(r - i) (1 - a)` for `1 ≤ i ≤ r`, `q^*(r + 1) = 0`. -/
noncomputable def extremalCoreWitness (r : ℕ) : Fin (r + 2) → ℝ :=
  fun i =>
    if i.1 = 0 then (extremalRatio r) ^ r
    else if i.1 ≤ r then (extremalRatio r) ^ (r - i.1) * (1 - extremalRatio r)
    else 0

lemma extremalRatio_pos {r : ℕ} (hr : 1 ≤ r) : 0 < extremalRatio r := by
  unfold extremalRatio
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  positivity

lemma extremalRatio_lt_one (r : ℕ) : extremalRatio r < 1 := by
  unfold extremalRatio
  rw [div_lt_one (by positivity)]
  linarith

lemma one_sub_extremalRatio (r : ℕ) : 1 - extremalRatio r = 1 / ((r : ℝ) + 1) := by
  unfold extremalRatio
  have hne : (r : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]
  ring

lemma extremalGamble_unit {r : ℕ} (hr : 1 ≤ r) (i : Fin (r + 2)) :
    0 ≤ extremalGamble r i ∧ extremalGamble r i ≤ 1 := by
  have ha0 : 0 ≤ extremalRatio r := (extremalRatio_pos hr).le
  have ha1 : extremalRatio r ≤ 1 := (extremalRatio_lt_one r).le
  unfold extremalGamble
  split_ifs
  · exact ⟨by linarith [pow_le_one₀ ha0 ha1 (n := i.1)], by linarith [pow_nonneg ha0 i.1]⟩
  · exact ⟨zero_le_one, le_rfl⟩

lemma isProbDist_extremalVertex {r : ℕ} (hr : 1 ≤ r) (j : Fin (r + 1)) :
    IsProbDist (extremalVertex r j) := by
  have ha0 : 0 ≤ extremalRatio r := (extremalRatio_pos hr).le
  have ha1 : extremalRatio r ≤ 1 := (extremalRatio_lt_one r).le
  refine ⟨fun i => ?_, ?_⟩
  · unfold extremalVertex
    split_ifs
    · exact pow_nonneg ha0 _
    · linarith [pow_le_one₀ ha0 ha1 (n := r - j.1)]
    · exact le_rfl
  · let i₁ : Fin (r + 2) := ⟨j.1, by omega⟩
    let i₂ : Fin (r + 2) := Fin.last (r + 1)
    have hne : i₁ ≠ i₂ := by intro h; have := congr_arg Fin.val h; simp [i₁, i₂] at this; omega
    have hterm : ∀ i : Fin (r + 2),
        extremalVertex r j i =
          (if i = i₁ then (extremalRatio r) ^ (r - j.1) else 0) +
          (if i = i₂ then 1 - (extremalRatio r) ^ (r - j.1) else 0) := by
      intro i
      unfold extremalVertex
      by_cases h1 : i = i₁
      · subst h1
        have h1v : i₁.1 = j.1 := rfl
        simp [h1v, hne]
      · by_cases h2 : i = i₂
        · subst h2
          have h1v : r + 1 ≠ j.1 := by omega
          have h2v : i₂.1 = r + 1 := rfl
          simp [h2v, h1v, h1]
        · have h1v : i.1 ≠ j.1 := fun hv => h1 (Fin.ext hv)
          have h2v : i.1 ≠ r + 1 := fun hv => h2 (Fin.ext hv)
          simp [h1v, h2v, h1, h2]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

theorem isCredalSet_extremalCredal {r : ℕ} (hr : 1 ≤ r) :
    IsCredalSet (extremalCredal r) :=
  isCredalSet_convexHull_range (Nat.succ_pos r) (extremalVertex r)
    (isProbDist_extremalVertex hr)

lemma extremalVertex_expectation (r : ℕ) (j : Fin (r + 1)) :
    ∑ i : Fin (r + 2), extremalVertex r j i * extremalGamble r i =
      1 - (extremalRatio r) ^ r := by
  let i₁ : Fin (r + 2) := ⟨j.1, by omega⟩
  let i₂ : Fin (r + 2) := Fin.last (r + 1)
  have hne : i₁ ≠ i₂ := by intro h; have := congr_arg Fin.val h; simp [i₁, i₂] at this; omega
  have hterm : ∀ i : Fin (r + 2),
      extremalVertex r j i * extremalGamble r i =
        (if i = i₁ then (extremalRatio r) ^ (r - j.1) * (1 - (extremalRatio r) ^ j.1) else 0) +
        (if i = i₂ then 1 - (extremalRatio r) ^ (r - j.1) else 0) := by
    intro i
    unfold extremalVertex extremalGamble
    by_cases h1 : i = i₁
    · subst h1
      have hle : i₁.1 ≤ r := by simp [i₁]; omega
      simp [i₁, hle, hne]
    · by_cases h2 : i = i₂
      · subst h2
        have h1v : r + 1 ≠ j.1 := by omega
        have h2v : i₂.1 = r + 1 := rfl
        simp [h2v, h1v, h1]
      · have h1v : i.1 ≠ j.1 := fun hv => h1 (Fin.ext hv)
        have h2v : i.1 ≠ r + 1 := fun hv => h2 (Fin.ext hv)
        simp [h1v, h2v, h1, h2]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpow : (extremalRatio r) ^ (r - j.1) * (extremalRatio r) ^ j.1 = (extremalRatio r) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : j.1 ≤ r)]
  linarith [show (extremalRatio r) ^ (r - j.1) * (1 - (extremalRatio r) ^ j.1) =
    (extremalRatio r) ^ (r - j.1) - (extremalRatio r) ^ (r - j.1) * (extremalRatio r) ^ j.1 by ring]

theorem extremalCredal_lowerPrevision {r : ℕ} (hr : 1 ≤ r) :
    lowerPrevision (extremalCredal r) (extremalGamble r) = 1 - (extremalRatio r) ^ r := by
  have hM := isCredalSet_extremalCredal hr
  have hconv : Convex ℝ {p : Fin (r + 2) → ℝ |
      ∑ i, p i * extremalGamble r i = 1 - (extremalRatio r) ^ r} := by
    intro p₁ hp₁ p₂ hp₂ a b _ _ hab
    change ∑ i, (a • p₁ + b • p₂) i * extremalGamble r i = 1 - (extremalRatio r) ^ r
    have hsplit : ∑ i, (a • p₁ + b • p₂) i * extremalGamble r i =
        a * (∑ i, p₁ i * extremalGamble r i) + b * (∑ i, p₂ i * extremalGamble r i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring)
        (Finset.sum_congr rfl fun i _ => by ring)
    rw [hsplit, hp₁, hp₂]
    calc a * (1 - (extremalRatio r) ^ r) + b * (1 - (extremalRatio r) ^ r)
        = (a + b) * (1 - (extremalRatio r) ^ r) := by ring
      _ = 1 - (extremalRatio r) ^ r := by rw [hab, one_mul]
  have hsub : extremalCredal r ⊆
      {p : Fin (r + 2) → ℝ | ∑ i, p i * extremalGamble r i = 1 - (extremalRatio r) ^ r} :=
    convexHull_min (by rintro _ ⟨j, rfl⟩; exact extremalVertex_expectation r j) hconv
  obtain ⟨p, hpM, hp⟩ := lowerPrevision_attained hM (extremalGamble r)
  rw [hp]
  exact hsub hpM

lemma extremalCoreWitness_prefix_sum (r : ℕ) :
    ∀ k : ℕ, k ≤ r →
      ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 2) => i.1 ≤ k), extremalCoreWitness r i =
        (extremalRatio r) ^ (r - k)
  | 0, _ => by
    have hflt : Finset.univ.filter (fun i : Fin (r + 2) => i.1 ≤ 0) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_zero]
      omega
    rw [hflt, Finset.sum_singleton]
    simp [extremalCoreWitness]
  | k + 1, hk => by
    let idx : Fin (r + 2) := ⟨k + 1, by omega⟩
    have hflt : Finset.univ.filter (fun i : Fin (r + 2) => i.1 ≤ k + 1) =
        insert idx (Finset.univ.filter fun i : Fin (r + 2) => i.1 ≤ k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, idx]
      omega
    have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin (r + 2) => i.1 ≤ k) := by
      simp [idx]
    rw [hflt, Finset.sum_insert hnotmem, extremalCoreWitness_prefix_sum r k (by omega)]
    have hval : extremalCoreWitness r idx =
        (extremalRatio r) ^ (r - (k + 1)) * (1 - extremalRatio r) := by
      unfold extremalCoreWitness
      have hle : idx.1 ≤ r := hk
      simp [hle, idx]
    rw [hval]
    have hpow : (extremalRatio r) ^ (r - k) =
        (extremalRatio r) ^ (r - (k + 1)) * extremalRatio r := by
      have hexp : r - k = (r - (k + 1)) + 1 := by omega
      rw [hexp, pow_succ]
    rw [hpow]
    ring

lemma isProbDist_extremalCoreWitness {r : ℕ} (hr : 1 ≤ r) :
    IsProbDist (extremalCoreWitness r) := by
  have ha0 : 0 ≤ extremalRatio r := (extremalRatio_pos hr).le
  have ha1 : extremalRatio r ≤ 1 := (extremalRatio_lt_one r).le
  refine ⟨fun i => ?_, ?_⟩
  · unfold extremalCoreWitness
    split_ifs
    · exact pow_nonneg ha0 _
    · exact mul_nonneg (pow_nonneg ha0 _) (by linarith)
    · exact le_rfl
  · have hsplit : Finset.univ =
        insert (Fin.last (r + 1)) (Finset.univ.filter fun i : Fin (r + 2) => i.1 ≤ r) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
        Fin.ext_iff, Fin.val_last]
      omega
    have hnotmem : Fin.last (r + 1) ∉ Finset.univ.filter (fun i : Fin (r + 2) => i.1 ≤ r) := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem, extremalCoreWitness_prefix_sum r r le_rfl,
      Nat.sub_self, pow_zero]
    have hlast0 : extremalCoreWitness r (Fin.last (r + 1)) = 0 := by
      unfold extremalCoreWitness
      simp
    rw [hlast0, zero_add]

theorem extremalCoreWitness_mem_eventCore {r : ℕ} (hr : 1 ≤ r) :
    extremalCoreWitness r ∈ eventCore (extremalCredal r) := by
  have hM := isCredalSet_extremalCredal hr
  have hq_prob := isProbDist_extremalCoreWitness hr
  refine ⟨hq_prob, fun A => ?_⟩
  -- Equivalently exhibit `j : Fin (r + 1)` with `∑ i ∈ Aᶜ, q i ≤ ∑ i ∈ Aᶜ, extremalVertex r j i`
  suffices hex : ∃ j : Fin (r + 1),
      ∑ i ∈ Aᶜ, extremalCoreWitness r i ≤ ∑ i ∈ Aᶜ, extremalVertex r j i by
    obtain ⟨j, hj⟩ := hex
    have hpjM : extremalVertex r j ∈ extremalCredal r := subset_convexHull ℝ _ ⟨j, rfl⟩
    have hlp : lowerProb (extremalCredal r) A ≤ ∑ i ∈ A, extremalVertex r j i :=
      lowerProb_le hM A hpjM
    have hsum_p : (∑ i ∈ A, extremalVertex r j i) + (∑ i ∈ Aᶜ, extremalVertex r j i) = 1 := by
      rw [Finset.sum_add_sum_compl, (isProbDist_extremalVertex hr j).2]
    have hsum_q : (∑ i ∈ A, extremalCoreWitness r i) + (∑ i ∈ Aᶜ, extremalCoreWitness r i) = 1 := by
      rw [Finset.sum_add_sum_compl, hq_prob.2]
    linarith
  set B : Finset (Fin (r + 2)) := Aᶜ
  set T : Fin (r + 2) := Fin.last (r + 1)
  by_cases hnonT : ∃ i ∈ B, i ≠ T
  · by_cases hTB : T ∈ B
    · -- Case 1: `T ∈ B` and some `i ∈ B` with `i ≠ T`
      obtain ⟨i, hiB, hiT⟩ := hnonT
      have hi_le : i.1 ≤ r := by
        have hne : i.1 ≠ r + 1 := fun hv => hiT (Fin.ext hv)
        omega
      let j : Fin (r + 1) := ⟨i.1, by omega⟩
      refine ⟨j, ?_⟩
      have hpj_sum : ∑ k ∈ B, extremalVertex r j k = 1 := by
        have hsub : ({i, T} : Finset (Fin (r + 2))) ⊆ B := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption
        have hle1 : ∑ k ∈ B, extremalVertex r j k ≤ 1 :=
          isProbDist_sum_le_one (isProbDist_extremalVertex hr j) B
        have hge1 : 1 ≤ ∑ k ∈ B, extremalVertex r j k := by
          calc (1 : ℝ)
              = extremalVertex r j i + extremalVertex r j T := by
                unfold extremalVertex
                have hTv : r + 1 ≠ i.1 := by omega
                simp [j, T, hTv]
            _ = ∑ k ∈ ({i, T} : Finset (Fin (r + 2))), extremalVertex r j k := by
                rw [Finset.sum_pair hiT]
            _ ≤ ∑ k ∈ B, extremalVertex r j k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  fun k _ _ => (isProbDist_extremalVertex hr j).1 k
        linarith
      rw [hpj_sum]
      exact isProbDist_sum_le_one hq_prob B
    · -- Case 2: `T ∉ B` and `B` is nonempty
      obtain ⟨i₀, hi₀B, _⟩ := hnonT
      have hBne : B.Nonempty := ⟨i₀, hi₀B⟩
      set imax : Fin (r + 2) := B.max' hBne
      have himax_B : imax ∈ B := Finset.max'_mem B hBne
      have himax_neT : imax ≠ T := fun h => hTB (h ▸ himax_B)
      have himax_le : imax.1 ≤ r := by
        have hne : imax.1 ≠ r + 1 := fun hv => himax_neT (Fin.ext hv)
        omega
      let j : Fin (r + 1) := ⟨imax.1, by omega⟩
      refine ⟨j, ?_⟩
      have hB_sub : B ⊆ Finset.univ.filter (fun k : Fin (r + 2) => k.1 ≤ imax.1) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.le_max' B k hk
      calc ∑ k ∈ B, extremalCoreWitness r k
          ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (r + 2) => k.1 ≤ imax.1),
              extremalCoreWitness r k :=
            Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun k _ _ => hq_prob.1 k
        _ = (extremalRatio r) ^ (r - imax.1) :=
            extremalCoreWitness_prefix_sum r imax.1 himax_le
        _ = extremalVertex r j imax := by
            unfold extremalVertex
            simp [j]
        _ ≤ ∑ k ∈ B, extremalVertex r j k :=
            Finset.single_le_sum (fun k _ => (isProbDist_extremalVertex hr j).1 k) himax_B
  · -- Case 3: every element of `B` is `T` (`B ⊆ {T}`), so `∑ k ∈ B, q k = 0`
    push Not at hnonT
    refine ⟨0, ?_⟩
    have hq0 : ∑ k ∈ B, extremalCoreWitness r k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [hnonT k hk]
      unfold extremalCoreWitness
      simp [T]
    rw [hq0]
    exact isProbDist_sum_nonneg (isProbDist_extremalVertex hr 0) B

lemma extremalCoreWitness_expectation {r : ℕ} (hr : 1 ≤ r) :
    ∑ i : Fin (r + 2), extremalCoreWitness r i * extremalGamble r i =
      1 - (extremalRatio r) ^ r - (extremalRatio r) ^ (r + 1) := by
  have hq_prob := isProbDist_extremalCoreWitness hr
  have hcompl :
      ∑ i : Fin (r + 2), extremalCoreWitness r i * (1 - extremalGamble r i) =
        (extremalRatio r) ^ r + (extremalRatio r) ^ (r + 1) := by
    have hterm : ∀ i : Fin (r + 2),
        extremalCoreWitness r i * (1 - extremalGamble r i) =
          if i.1 = 0 then (extremalRatio r) ^ r
          else if i.1 ≤ r then (extremalRatio r) ^ r * (1 - extremalRatio r)
          else 0 := by
      intro i
      unfold extremalCoreWitness extremalGamble
      by_cases h0 : i.1 = 0
      · simp [h0]
      · by_cases hle : i.1 ≤ r
        · simp only [h0, ↓reduceIte, hle]
          have hpow : (extremalRatio r) ^ (r - i.1) * (extremalRatio r) ^ i.1 =
              (extremalRatio r) ^ r := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          calc (extremalRatio r) ^ (r - i.1) * (1 - extremalRatio r) *
                (1 - (1 - (extremalRatio r) ^ i.1))
              = ((extremalRatio r) ^ (r - i.1) * (extremalRatio r) ^ i.1) *
                (1 - extremalRatio r) := by ring
            _ = (extremalRatio r) ^ r * (1 - extremalRatio r) := by rw [hpow]
        · simp [h0, hle]
    simp only [hterm]
    -- Split `Finset.univ` into `{0}`, `{1..r}`, and `{r+1}`
    have hpart :
        ∑ i : Fin (r + 2),
          (if i.1 = 0 then (extremalRatio r) ^ r
           else if i.1 ≤ r then (extremalRatio r) ^ r * (1 - extremalRatio r)
           else 0) =
        (extremalRatio r) ^ r +
          (r : ℝ) * ((extremalRatio r) ^ r * (1 - extremalRatio r)) := by
      have huniv : (Finset.univ : Finset (Fin (r + 2))) =
          insert (0 : Fin (r + 2))
            (insert (Fin.last (r + 1))
              (Finset.univ.filter fun i : Fin (r + 2) => 1 ≤ i.1 ∧ i.1 ≤ r)) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
          Fin.ext_iff, Fin.val_zero, Fin.val_last]
        omega
      have h0_notin : (0 : Fin (r + 2)) ∉
          insert (Fin.last (r + 1))
            (Finset.univ.filter fun i : Fin (r + 2) => 1 ≤ i.1 ∧ i.1 ≤ r) := by
        simp [Fin.ext_iff]
      have hT_notin : Fin.last (r + 1) ∉
          Finset.univ.filter (fun i : Fin (r + 2) => 1 ≤ i.1 ∧ i.1 ≤ r) := by
        simp
      rw [huniv, Finset.sum_insert h0_notin, Finset.sum_insert hT_notin]
      have h0val : (if (0 : Fin (r + 2)).1 = 0 then (extremalRatio r) ^ r
          else if (0 : Fin (r + 2)).1 ≤ r then (extremalRatio r) ^ r * (1 - extremalRatio r)
          else 0) = (extremalRatio r) ^ r := by simp
      have hTval : (if (Fin.last (r + 1)).1 = 0 then (extremalRatio r) ^ r
          else if (Fin.last (r + 1)).1 ≤ r then (extremalRatio r) ^ r * (1 - extremalRatio r)
          else 0) = 0 := by simp
      have hmid :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 2) => 1 ≤ i.1 ∧ i.1 ≤ r),
            (if i.1 = 0 then (extremalRatio r) ^ r
             else if i.1 ≤ r then (extremalRatio r) ^ r * (1 - extremalRatio r)
             else 0) =
          (r : ℝ) * ((extremalRatio r) ^ r * (1 - extremalRatio r)) := by
        have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin (r + 2) => 1 ≤ i.1 ∧ i.1 ≤ r),
            (if i.1 = 0 then (extremalRatio r) ^ r
             else if i.1 ≤ r then (extremalRatio r) ^ r * (1 - extremalRatio r)
             else 0) = (extremalRatio r) ^ r * (1 - extremalRatio r) := by
          intro i hi
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
          have hne0 : i.1 ≠ 0 := by omega
          simp [hne0, h2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun i : Fin (r + 2) => 1 ≤ i.1 ∧ i.1 ≤ r)).card = r := by
          have hbij :
              (Finset.univ.filter (fun i : Fin (r + 2) => 1 ≤ i.1 ∧ i.1 ≤ r)).card =
                (Finset.Icc 1 r).card := by
            refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
            · intro i hi; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2
            · intro i₁ _ i₂ _ h; exact Fin.ext h
            · intro x hx
              have ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
              exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hx2⟩, rfl⟩
          rw [hbij, Nat.card_Icc]
          omega
        exact_mod_cast hcard
      rw [h0val, hTval, hmid, zero_add]
    rw [hpart, one_sub_extremalRatio]
    have hmul : (r : ℝ) * ((extremalRatio r) ^ r * (1 / ((r : ℝ) + 1))) =
        (extremalRatio r) ^ (r + 1) := by
      rw [pow_succ, extremalRatio]
      ring
    linarith
  have hrel :
      (∑ i : Fin (r + 2), extremalCoreWitness r i * (1 - extremalGamble r i)) +
        (∑ i : Fin (r + 2), extremalCoreWitness r i * extremalGamble r i) = 1 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin (r + 2),
        extremalCoreWitness r i * (1 - extremalGamble r i) +
          extremalCoreWitness r i * extremalGamble r i = extremalCoreWitness r i := fun i => by ring
    simp only [h1, hq_prob.2]
  linarith

theorem extremal_exact_identities {r : ℕ} (hr : 1 ≤ r) :
    lowerPrevision (extremalCredal r) (extremalGamble r) -
      choquetIntegral (lowerProb (extremalCredal r)) (extremalGamble r) =
        ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1) ∧
    lowerPrevision (extremalCredal r) (extremalGamble r) -
      naturalExtension (extremalCredal r) (extremalGamble r) =
        ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1) ∧
    tvHausdorffCore (extremalCredal r) =
      ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1) := by
  have hM := isCredalSet_extremalCredal hr
  have hf := extremalGamble_unit hr
  have hq := extremalCoreWitness_mem_eventCore hr
  have hlp := extremalCredal_lowerPrevision hr
  have hqe := extremalCoreWitness_expectation hr
  have hchoq_le := choquet_le_naturalExtension (extremalCredal r) hM (extremalGamble r) hf
  have hnat_le : naturalExtension (extremalCredal r) (extremalGamble r) ≤
      ∑ i, extremalCoreWitness r i * extremalGamble r i :=
    naturalExtension_le hM (extremalGamble r) hq
  have hupper := (credal_choquet_gap_le_exact (by omega : 2 ≤ r + 2)
    (extremalCredal r) hM (extremalGamble r) hf).1
  have hbound_eq :
      ((((r + 2 : ℕ) : ℝ) - 2) / (((r + 2 : ℕ) : ℝ) - 1)) ^ ((r + 2) - 1) =
        (extremalRatio r) ^ (r + 1) := by
    unfold extremalRatio
    push_cast
    ring_nf
  rw [hbound_eq] at hupper
  have hgap_choq :
      lowerPrevision (extremalCredal r) (extremalGamble r) -
        choquetIntegral (lowerProb (extremalCredal r)) (extremalGamble r) =
          (extremalRatio r) ^ (r + 1) := by
    linarith
  have hgap_nat :
      lowerPrevision (extremalCredal r) (extremalGamble r) -
        naturalExtension (extremalCredal r) (extremalGamble r) =
          (extremalRatio r) ^ (r + 1) := by
    linarith
  -- Compute `tvHausdorffCore (extremalCredal r)` via `tvHausdorff_duality`
  have htv : tvHausdorffCore (extremalCredal r) = (extremalRatio r) ^ (r + 1) := by
    rw [← tvHausdorff_duality (extremalCredal r) hM]
    set S : Set ℝ := {d : ℝ | ∃ g : Fin (r + 2) → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) ∧
      d = lowerPrevision (extremalCredal r) g - naturalExtension (extremalCredal r) g}
    have hmem : (extremalRatio r) ^ (r + 1) ∈ S :=
      ⟨extremalGamble r, hf, hgap_nat.symm⟩
    have hub : ∀ d ∈ S, d ≤ (extremalRatio r) ^ (r + 1) := by
      rintro d ⟨g, hg, rfl⟩
      have hc := choquet_le_naturalExtension (extremalCredal r) hM g hg
      have hu := (credal_choquet_gap_le_exact (by omega : 2 ≤ r + 2)
        (extremalCredal r) hM g hg).1
      rw [hbound_eq] at hu
      linarith
    exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)
  exact ⟨hgap_choq, hgap_nat, htv⟩

/-- Simultaneous Exact Event-Core Attainment & Exact Finite Triple Law (existence-only
comparison): for every `n ≥ 2`, there exist a credal set `M`, a unit-range gamble `f ∈ [0, 1]^n`,
and `q ∈ eventCore M` (forced outside `M` for `n ≥ 3` by positive distance) with `q · f = C(f)`
simultaneously attaining `((n - 2) / (n - 1)) ^ (n - 1)` for TV distance to `M`, `P - C`,
`P - E`, and `tvHausdorffCore M`. The compared type certifies existence only; this proof
supplies an extremal `(n - 1)`-vertex witness for `n ≥ 3` and a singleton witness for `n = 2`. -/
theorem simultaneous_event_core_attainment {n : ℕ} (hn : 2 ≤ n) :
    ∃ (M : Set (Fin n → ℝ)) (f q : Fin n → ℝ),
      IsCredalSet M ∧
      (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
      q ∈ eventCore M ∧
      ∑ i, q i * f i = choquetIntegral (lowerProb M) f ∧
      sInf ((fun p => tvDist p q) '' M) = (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ (n - 1) ∧
      lowerPrevision M f - choquetIntegral (lowerProb M) f =
        (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ (n - 1) ∧
      lowerPrevision M f - naturalExtension M f =
        (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ (n - 1) ∧
      tvHausdorffCore M = (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ (n - 1) := by
  by_cases hn2 : n = 2
  · subst hn2
    let p₀ : Fin 2 → ℝ := Pi.single 0 (1 : ℝ)
    have hp₀ : IsProbDist p₀ := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> simp [p₀]
      · simp [p₀]
    let M : Set (Fin 2 → ℝ) := {p₀}
    let f : Fin 2 → ℝ := ![0, 1]
    have hM : IsCredalSet M := isCredalSet_singleton hp₀
    have hf : ∀ i : Fin 2, 0 ≤ f i ∧ f i ≤ 1 := by
      intro i; fin_cases i <;> simp [f]
    have h0 : ((((2 : ℕ) : ℝ) - 2) / (((2 : ℕ) : ℝ) - 1)) ^ (2 - 1) = 0 := by norm_num
    have hgap_ub := (credal_choquet_gap_le_exact le_rfl M hM f hf).1
    have hchoq_le := choquet_le_naturalExtension M hM f hf
    have hnat_le := naturalExtension_le_lowerPrevision M hM f hf
    have hlp_p₀ : lowerPrevision M f = ∑ i, p₀ i * f i := by
      unfold lowerPrevision
      simp [M]
    have htv_p₀ : sInf ((fun p => tvDist p p₀) '' M) = 0 := by
      simp [M, tvDist]
    rw [h0] at hgap_ub ⊢
    refine ⟨M, f, p₀, hM, hf, subset_eventCore hM (Set.mem_singleton p₀),
      by linarith, htv_p₀, by linarith, by linarith, ?_⟩
    rw [← tvHausdorff_duality M hM]
    refine le_antisymm (csSup_le ?_ ?_) (le_csSup ?_ ?_)
    · exact ⟨0, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by
        rw [lowerPrevision_const hM 0, naturalExtension,
          lowerPrevision_const (isCredalSet_eventCore hM) 0, sub_self]⟩
    · rintro d ⟨g, hg, rfl⟩
      have hu := (credal_choquet_gap_le_exact le_rfl M hM g hg).1
      have hc := choquet_le_naturalExtension M hM g hg
      rw [h0] at hu
      linarith
    · refine ⟨0, ?_⟩
      rintro d ⟨g, hg, rfl⟩
      have hu := (credal_choquet_gap_le_exact le_rfl M hM g hg).1
      have hc := choquet_le_naturalExtension M hM g hg
      rw [h0] at hu
      linarith
    · exact ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by
        rw [lowerPrevision_const hM 0, naturalExtension,
          lowerPrevision_const (isCredalSet_eventCore hM) 0, sub_self]⟩
  · have hn3 : 3 ≤ n := by omega
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r + 2 := ⟨n - 2, by omega⟩
    have hr : 1 ≤ r := by omega
    obtain ⟨h1, h2, h3⟩ := extremal_exact_identities hr
    have hM := isCredalSet_extremalCredal hr
    have hf := extremalGamble_unit hr
    have hq := extremalCoreWitness_mem_eventCore hr
    have hlp := extremalCredal_lowerPrevision hr
    have hqe := extremalCoreWitness_expectation hr
    have hq_eq_choq : ∑ i, extremalCoreWitness r i * extremalGamble r i =
        choquetIntegral (lowerProb (extremalCredal r)) (extremalGamble r) := by
      unfold extremalRatio at hlp hqe
      linarith
    have htv_q : sInf ((fun p => tvDist p (extremalCoreWitness r)) '' extremalCredal r) =
        ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1) := by
      refine le_antisymm ?_ (le_csInf (hM.1.image _) ?_)
      · rw [← h3]
        refine le_csSup ?_ ⟨extremalCoreWitness r, hq, rfl⟩
        refine ⟨1, ?_⟩
        rintro _ ⟨q', hq', rfl⟩
        obtain ⟨p₀, hp₀⟩ := hM.1
        have hbdd : BddBelow ((fun p => tvDist p q') '' extremalCredal r) :=
          ⟨0, by rintro _ ⟨p, _, rfl⟩; exact tvDist_nonneg p q'⟩
        exact (csInf_le hbdd ⟨p₀, hp₀, rfl⟩).trans (tvDist_le_one (hM.2.2.2 p₀ hp₀) hq'.1)
      · rintro _ ⟨p, hp, rfl⟩
        have hdiff := sum_sub_mul_le_tvDist (hM.2.2.2 p hp) hq.1 hf
        have hsplit : ∑ i, (p i - extremalCoreWitness r i) * extremalGamble r i =
            (∑ i, p i * extremalGamble r i) -
              (∑ i, extremalCoreWitness r i * extremalGamble r i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hlp_le : lowerPrevision (extremalCredal r) (extremalGamble r) ≤
            ∑ i, p i * extremalGamble r i :=
          lowerPrevision_le hM (extremalGamble r) hp
        unfold extremalRatio at hlp hqe
        linarith
    have hbound : (((r + 2 : ℕ) : ℝ) - 2) / (((r + 2 : ℕ) : ℝ) - 1) =
        (r : ℝ) / ((r : ℝ) + 1) := by
      push_cast; ring_nf
    have hexp : r + 2 - 1 = r + 1 := by omega
    refine ⟨extremalCredal r, extremalGamble r, extremalCoreWitness r,
      hM, hf, hq, hq_eq_choq, ?_, ?_, ?_, ?_⟩ <;>
    · rwa [hbound, hexp]

end CoherentPrevisionChoquetGap
