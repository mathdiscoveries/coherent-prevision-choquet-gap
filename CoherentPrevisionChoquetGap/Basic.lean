/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import CoherentPrevisionChoquetGap.Defs
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Properties of Credal Sets, Event Cores, and Choquet Integrals

Establishes compactness and convexity of the probability simplex and, for a credal set `M`,
of `eventCore M`. It proves attainment of `lowerProb`, `lowerPrevision` and `naturalExtension`
for credal sets. The continuity and compactness lemmas here support the proof of nearest-point
attainment for `tvDist` in `Duality.lean`.

On nonempty spaces the Choquet identities cover additive weights, positive scaling, and,
for `P univ = 1`, constant shifts and the sorted-chain formula. Simultaneous relabeling of
the credal set and gamble preserves the Choquet integral of the gamble against the lower
probability.
For every credal set `M` and real gamble `f`, the ordering is
`choquetIntegral (lowerProb M) f ≤ naturalExtension M f ≤ lowerPrevision M f`.
-/

@[expose] public section

namespace CoherentPrevisionChoquetGap

/-! ### Helper lemmas on probability distributions and credal sets -/

theorem isProbDist_pos_dim {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p) : 0 < n := by
  by_contra h
  have hn : n = 0 := Nat.eq_zero_of_not_pos h
  subst hn
  have hsum := hp.2
  simp at hsum

theorem isProbDist_le_one {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p) (i : Fin n) : p i ≤ 1 := by
  have hle : p i ≤ ∑ j : Fin n, p j :=
    Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
  linarith [hp.2]

theorem isProbDist_sum_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p) (A : Finset (Fin n)) :
    0 ≤ ∑ i ∈ A, p i :=
  Finset.sum_nonneg fun i _ => hp.1 i

theorem isProbDist_sum_le_one {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p) (A : Finset (Fin n)) :
    ∑ i ∈ A, p i ≤ 1 := by
  have hle : ∑ i ∈ A, p i ≤ ∑ i : Fin n, p i :=
    Finset.sum_le_univ_sum_of_nonneg hp.1
  linarith [hp.2]

theorem convex_isProbDist (n : ℕ) : Convex ℝ {p : Fin n → ℝ | IsProbDist p} := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hp.1 i, hq.1 i]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hp.2, hq.2]
    linarith

theorem isClosed_isProbDist (n : ℕ) : IsClosed {p : Fin n → ℝ | IsProbDist p} := by
  have h1 : IsClosed (⋂ i : Fin n, {p : Fin n → ℝ | 0 ≤ p i}) :=
    isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {p : Fin n → ℝ | ∑ i : Fin n, p i = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have heq : {p : Fin n → ℝ | IsProbDist p} =
      (⋂ i : Fin n, {p : Fin n → ℝ | 0 ≤ p i}) ∩ {p : Fin n → ℝ | ∑ i : Fin n, p i = 1} := by
    ext p
    simp [IsProbDist]
  rw [heq]
  exact h1.inter h2

theorem isCompact_isProbDist (n : ℕ) : IsCompact {p : Fin n → ℝ | IsProbDist p} := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_isProbDist n) ?_
  intro p hp i _
  exact ⟨hp.1 i, isProbDist_le_one hp i⟩

theorem isCredalSet_pos_dim {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M) : 0 < n := by
  obtain ⟨p, hp⟩ := hM.1
  exact isProbDist_pos_dim (hM.2.2.2 p hp)

theorem isCredalSet_convexHull_range {n m : ℕ} (hm : 0 < m) (v : Fin m → Fin n → ℝ)
    (hv : ∀ j, IsProbDist (v j)) :
    IsCredalSet (convexHull ℝ (Set.range v)) := by
  have hne : (Set.range v).Nonempty := ⟨v ⟨0, hm⟩, ⟨0, hm⟩, rfl⟩
  refine ⟨hne.convexHull, (Set.finite_range v).isCompact_convexHull ℝ,
    convex_convexHull ℝ _, ?_⟩
  have hsub : convexHull ℝ (Set.range v) ⊆ {p : Fin n → ℝ | IsProbDist p} :=
    convexHull_min (by rintro _ ⟨j, rfl⟩; exact hv j) (convex_isProbDist n)
  exact fun p hp => hsub hp

theorem isCredalSet_singleton {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p) :
    IsCredalSet ({p} : Set (Fin n → ℝ)) := by
  refine ⟨Set.singleton_nonempty p, isCompact_singleton, convex_singleton p, ?_⟩
  rintro q rfl
  exact hp

/-! ### Continuous linear functionals and attainment on compact credal sets -/

theorem continuous_eval_sum {n : ℕ} (A : Finset (Fin n)) :
    Continuous (fun p : Fin n → ℝ => ∑ i ∈ A, p i) :=
  continuous_finsetSum _ fun i _ => continuous_apply i

theorem continuous_eval_gamble {n : ℕ} (f : Fin n → ℝ) :
    Continuous (fun p : Fin n → ℝ => ∑ i, p i * f i) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

theorem continuous_tvDist_left {n : ℕ} (q : Fin n → ℝ) :
    Continuous (fun p : Fin n → ℝ => tvDist p q) := by
  unfold tvDist
  exact continuous_const.mul
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).abs)

theorem compact_image_sInf_attained {n : ℕ} {M : Set (Fin n → ℝ)} (hne : M.Nonempty)
    (hcpt : IsCompact M) {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) :
    ∃ p ∈ M, sInf (g '' M) = g p := by
  obtain ⟨p, hpM, hpmin⟩ := hcpt.exists_isMinOn hne hg.continuousOn
  refine ⟨p, hpM, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨g p, by rintro _ ⟨r, hr, rfl⟩; exact hpmin hr⟩ ⟨p, hpM, rfl⟩
  · exact le_csInf (hne.image g) (by rintro _ ⟨r, hr, rfl⟩; exact hpmin hr)

theorem compact_image_sSup_attained {n : ℕ} {M : Set (Fin n → ℝ)} (hne : M.Nonempty)
    (hcpt : IsCompact M) {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) :
    ∃ p ∈ M, sSup (g '' M) = g p := by
  obtain ⟨p, hpM, hpmax⟩ := hcpt.exists_isMaxOn hne hg.continuousOn
  refine ⟨p, hpM, le_antisymm ?_ ?_⟩
  · exact csSup_le (hne.image g) (by rintro _ ⟨r, hr, rfl⟩; exact hpmax hr)
  · exact le_csSup ⟨g p, by rintro _ ⟨r, hr, rfl⟩; exact hpmax hr⟩ ⟨p, hpM, rfl⟩

/-! ### Properties of `lowerProb`, `eventCore`, `lowerPrevision`, `naturalExtension` -/

theorem lowerProb_attained {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    (A : Finset (Fin n)) :
    ∃ p ∈ M, lowerProb M A = ∑ i ∈ A, p i :=
  compact_image_sInf_attained hM.1 hM.2.1 (continuous_eval_sum A)

theorem lowerProb_le {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    (A : Finset (Fin n)) {p : Fin n → ℝ} (hp : p ∈ M) :
    lowerProb M A ≤ ∑ i ∈ A, p i := by
  obtain ⟨p₀, _, hp₀⟩ := lowerProb_attained hM A
  exact csInf_le ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact isProbDist_sum_nonneg (hM.2.2.2 r hr) A⟩
    ⟨p, hp, rfl⟩

theorem le_lowerProb {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    (A : Finset (Fin n)) {r : ℝ} (hr : ∀ p ∈ M, r ≤ ∑ i ∈ A, p i) :
    r ≤ lowerProb M A :=
  le_csInf (hM.1.image _) (by rintro _ ⟨p, hp, rfl⟩; exact hr p hp)

theorem lowerProb_empty {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M) :
    lowerProb M ∅ = 0 := by
  obtain ⟨p, _, hp⟩ := lowerProb_attained hM ∅
  simpa using hp

theorem lowerProb_univ {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M) :
    lowerProb M Finset.univ = 1 := by
  obtain ⟨p, hpM, hp⟩ := lowerProb_attained hM Finset.univ
  rw [hp, (hM.2.2.2 p hpM).2]

theorem lowerProb_nonneg {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    (A : Finset (Fin n)) : 0 ≤ lowerProb M A :=
  le_lowerProb hM A fun p hp => isProbDist_sum_nonneg (hM.2.2.2 p hp) A

theorem lowerProb_le_one {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    (A : Finset (Fin n)) : lowerProb M A ≤ 1 := by
  obtain ⟨p, hpM⟩ := hM.1
  exact (lowerProb_le hM A hpM).trans (isProbDist_sum_le_one (hM.2.2.2 p hpM) A)

theorem lowerProb_mono {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    lowerProb M A ≤ lowerProb M B := by
  obtain ⟨p, hpM, hp⟩ := lowerProb_attained hM B
  rw [hp]
  exact (lowerProb_le hM A hpM).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hAB fun i _ _ => (hM.2.2.2 p hpM).1 i)

theorem subset_eventCore {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M) :
    M ⊆ eventCore M :=
  fun p hp => ⟨hM.2.2.2 p hp, fun A => lowerProb_le hM A hp⟩

theorem isCredalSet_eventCore {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M) :
    IsCredalSet (eventCore M) := by
  refine ⟨hM.1.mono (subset_eventCore hM), ?_, ?_, fun q hq => hq.1⟩
  · have hclosed : IsClosed (eventCore M) := by
      have heq : eventCore M = {q : Fin n → ℝ | IsProbDist q} ∩
          ⋂ A : Finset (Fin n), {q : Fin n → ℝ | lowerProb M A ≤ ∑ i ∈ A, q i} := by
        ext q
        simp [eventCore]
      rw [heq]
      exact (isClosed_isProbDist n).inter
        (isClosed_iInter fun A => isClosed_le continuous_const (continuous_eval_sum A))
    exact (isCompact_isProbDist n).of_isClosed_subset hclosed fun q hq => hq.1
  · intro p hp q hq a b ha hb hab
    refine ⟨convex_isProbDist n hp.1 hq.1 ha hb hab, fun A => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc lowerProb M A = (a + b) * lowerProb M A := by rw [hab, one_mul]
      _ = a * lowerProb M A + b * lowerProb M A := by ring
      _ ≤ a * ∑ i ∈ A, p i + b * ∑ i ∈ A, q i :=
        add_le_add (mul_le_mul_of_nonneg_left (hp.2 A) ha)
          (mul_le_mul_of_nonneg_left (hq.2 A) hb)

theorem lowerProb_eventCore {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    (A : Finset (Fin n)) :
    lowerProb (eventCore M) A = lowerProb M A := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hpM, hp⟩ := lowerProb_attained hM A
    rw [hp]
    exact lowerProb_le (isCredalSet_eventCore hM) A (subset_eventCore hM hpM)
  · exact le_lowerProb (isCredalSet_eventCore hM) A fun q hq => hq.2 A

theorem lowerPrevision_attained {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    (f : Fin n → ℝ) :
    ∃ p ∈ M, lowerPrevision M f = ∑ i, p i * f i :=
  compact_image_sInf_attained hM.1 hM.2.1 (continuous_eval_gamble f)

theorem lowerPrevision_le {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    (f : Fin n → ℝ) {p : Fin n → ℝ} (hp : p ∈ M) :
    lowerPrevision M f ≤ ∑ i, p i * f i := by
  obtain ⟨p₀, hp₀M, hp₀⟩ := lowerPrevision_attained hM f
  have hbdd : BddBelow ((fun p : Fin n → ℝ => ∑ i, p i * f i) '' M) := by
    refine ⟨lowerPrevision M f, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact csInf_le (hM.2.1.image (continuous_eval_gamble f)).bddBelow ⟨r, hr, rfl⟩
  exact csInf_le hbdd ⟨p, hp, rfl⟩

theorem le_lowerPrevision {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    (f : Fin n → ℝ) {r : ℝ} (hr : ∀ p ∈ M, r ≤ ∑ i, p i * f i) :
    r ≤ lowerPrevision M f :=
  le_csInf (hM.1.image _) (by rintro _ ⟨p, hp, rfl⟩; exact hr p hp)

theorem naturalExtension_attained {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    (f : Fin n → ℝ) :
    ∃ q ∈ eventCore M, naturalExtension M f = ∑ i, q i * f i :=
  lowerPrevision_attained (isCredalSet_eventCore hM) f

theorem naturalExtension_le {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    (f : Fin n → ℝ) {q : Fin n → ℝ} (hq : q ∈ eventCore M) :
    naturalExtension M f ≤ ∑ i, q i * f i :=
  lowerPrevision_le (isCredalSet_eventCore hM) f hq

theorem le_naturalExtension {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    (f : Fin n → ℝ) {r : ℝ} (hr : ∀ q ∈ eventCore M, r ≤ ∑ i, q i * f i) :
    r ≤ naturalExtension M f :=
  le_lowerPrevision (isCredalSet_eventCore hM) f hr

theorem lowerPrevision_const {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M) (c : ℝ) :
    lowerPrevision M (fun _ => c) = c := by
  obtain ⟨p, hpM, hp⟩ := lowerPrevision_attained hM (fun _ => c)
  rw [hp, ← Finset.sum_mul, (hM.2.2.2 p hpM).2, one_mul]

theorem lowerPrevision_add_const {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    (f : Fin n → ℝ) (c : ℝ) :
    lowerPrevision M (fun i => f i + c) = lowerPrevision M f + c := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hpM, hp⟩ := lowerPrevision_attained hM f
    have hle := lowerPrevision_le hM (fun i => f i + c) hpM
    have hsum : ∑ i, p i * (f i + c) = (∑ i, p i * f i) + c := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hM.2.2.2 p hpM).2, one_mul]
    linarith
  · refine le_lowerPrevision hM (fun i => f i + c) fun p hp => ?_
    have hle := lowerPrevision_le hM f hp
    have hsum : ∑ i, p i * (f i + c) = (∑ i, p i * f i) + c := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hM.2.2.2 p hp).2, one_mul]
    linarith

theorem lowerPrevision_smul_nonneg {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    (f : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    lowerPrevision M (fun i => α * f i) = α * lowerPrevision M f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hpM, hp⟩ := lowerPrevision_attained hM f
    have hle := lowerPrevision_le hM (fun i => α * f i) hpM
    have hsum : ∑ i, p i * (α * f i) = α * ∑ i, p i * f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    nlinarith
  · refine le_lowerPrevision hM (fun i => α * f i) fun p hp => ?_
    have hle := lowerPrevision_le hM f hp
    have hsum : ∑ i, p i * (α * f i) = α * ∑ i, p i * f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    nlinarith

theorem lowerPrevision_one_sub {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    (f : Fin n → ℝ) :
    lowerPrevision M f = 1 - sSup ((fun p : Fin n → ℝ => ∑ i, p i * (1 - f i)) '' M) := by
  obtain ⟨p₁, hp₁M, hp₁⟩ := lowerPrevision_attained hM f
  obtain ⟨p₂, hp₂M, hp₂⟩ :=
    compact_image_sSup_attained hM.1 hM.2.1 (continuous_eval_gamble (fun i => 1 - f i))
  have h1 : ∀ p ∈ M, ∑ i, p i * (1 - f i) = 1 - ∑ i, p i * f i := by
    intro p hp
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, (hM.2.2.2 p hp).2]
  have hle1 : lowerPrevision M f ≤ ∑ i, p₂ i * f i := lowerPrevision_le hM f hp₂M
  have hle2 : ∑ i, p₁ i * (1 - f i) ≤ sSup ((fun p : Fin n → ℝ => ∑ i, p i * (1 - f i)) '' M) :=
    le_csSup (hM.2.1.image (continuous_eval_gamble (fun i => 1 - f i))).bddAbove ⟨p₁, hp₁M, rfl⟩
  linarith [h1 p₁ hp₁M, h1 p₂ hp₂M]

theorem lowerProb_compl {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    (A : Finset (Fin n)) :
    lowerProb M Aᶜ = 1 - sSup ((fun p : Fin n → ℝ => ∑ i ∈ A, p i) '' M) := by
  obtain ⟨p₁, hp₁M, hp₁⟩ := lowerProb_attained hM Aᶜ
  obtain ⟨p₂, hp₂M, hp₂⟩ :=
    compact_image_sSup_attained hM.1 hM.2.1 (continuous_eval_sum A)
  have hcomp : ∀ p ∈ M, (∑ i ∈ Aᶜ, p i) + (∑ i ∈ A, p i) = 1 := by
    intro p hp
    rw [Finset.sum_compl_add_sum, (hM.2.2.2 p hp).2]
  have hle1 : lowerProb M Aᶜ ≤ ∑ i ∈ Aᶜ, p₂ i := lowerProb_le hM Aᶜ hp₂M
  have hle2 : ∑ i ∈ A, p₁ i ≤ sSup ((fun p : Fin n → ℝ => ∑ i ∈ A, p i) '' M) :=
    le_csSup (hM.2.1.image (continuous_eval_sum A)).bddAbove ⟨p₁, hp₁M, rfl⟩
  linarith [hcomp p₁ hp₁M, hcomp p₂ hp₂M]

/-! ### Choquet integral helper lemmas -/

lemma sort_image_pairwise_lt {n : ℕ} (f : Fin n → ℝ) :
    ((Finset.univ.image f).sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : ((Finset.univ.image f).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort (Finset.univ.image f) (· ≤ ·)
  have hnd : ((Finset.univ.image f).sort (· ≤ ·)).Nodup :=
    Finset.sort_nodup (Finset.univ.image f) (· ≤ ·)
  exact (hle.and hnd).imp fun {a b} ⟨hab, hne⟩ => lt_of_le_of_ne hab hne

lemma sort_image_nonempty {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    ((Finset.univ.image f).sort (· ≤ ·)) ≠ [] := by
  intro h
  have hmem : f ⟨0, hn⟩ ∈ (Finset.univ.image f).sort (· ≤ ·) := by
    rw [Finset.mem_sort]
    exact Finset.mem_image_of_mem f (Finset.mem_univ _)
  rw [h] at hmem
  cases hmem

lemma zipWith_sum_eq_zero_of_all_lt {x : ℝ} :
    ∀ (v₀ : ℝ) (vs : List ℝ),
      (∀ b ∈ vs, x < b) →
      ((v₀ :: vs).zipWith (fun a b => if b ≤ x then b - a else 0) vs).sum = 0
  | _, [], _ => by simp
  | v₀, v₁ :: vs', hlt => by
    have hv₁ : ¬ v₁ ≤ x := not_le.mpr (hlt v₁ (List.mem_cons_self ..))
    have hrest : ∀ b ∈ vs', x < b := fun b hb => hlt b (List.mem_cons_of_mem v₁ hb)
    simp only [List.zipWith_cons_cons, hv₁, ↓reduceIte, List.sum_cons, zero_add]
    exact zipWith_sum_eq_zero_of_all_lt v₁ vs' hrest

lemma list_zipWith_indicator_sum (x : ℝ) :
    ∀ (v₀ : ℝ) (vs : List ℝ),
      (v₀ :: vs).Pairwise (· < ·) →
      x ∈ v₀ :: vs →
      v₀ + ((v₀ :: vs).zipWith (fun a b => if b ≤ x then b - a else 0) vs).sum = x
  | v₀, [], _, hx => by
    simp only [List.mem_singleton] at hx
    simp [hx]
  | v₀, v₁ :: vs', hpw, hx => by
    have hpw_tail : (v₁ :: vs').Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hv₀_lt : ∀ b ∈ v₁ :: vs', v₀ < b := (List.pairwise_cons.mp hpw).1
    rcases List.mem_cons.mp hx with rfl | hx_tail
    · simp only [zipWith_sum_eq_zero_of_all_lt x (v₁ :: vs') hv₀_lt, add_zero]
    · have hv₁_le : v₁ ≤ x := by
        rcases List.mem_cons.mp hx_tail with rfl | hx'
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hpw_tail).1 x hx')
      simp only [List.zipWith_cons_cons, hv₁_le, ↓reduceIte, List.sum_cons]
      have ih := list_zipWith_indicator_sum x v₁ vs' hpw_tail hx_tail
      linarith

lemma zipWith_sum_swap {n : ℕ} (p f : Fin n → ℝ) :
    ∀ (l₁ l₂ : List ℝ),
      (l₁.zipWith (fun a b => (b - a) * ∑ i ∈ Finset.univ.filter (fun i => b ≤ f i), p i) l₂).sum =
        ∑ i : Fin n, p i * (l₁.zipWith (fun a b => if b ≤ f i then b - a else 0) l₂).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l₁, b :: l₂ => by
    simp only [List.zipWith_cons_cons, List.sum_cons]
    rw [zipWith_sum_swap p f l₁ l₂]
    have hhead :
        (b - a) * ∑ i ∈ Finset.univ.filter (fun i => b ≤ f i), p i =
          ∑ i : Fin n, p i * (if b ≤ f i then b - a else 0) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hhead, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

theorem choquetIntegral_additive {n : ℕ} (hn : 0 < n) (p f : Fin n → ℝ) :
    choquetIntegral (fun A => ∑ i ∈ A, p i) f = ∑ i, p i * f i := by
  unfold choquetIntegral
  have hne := sort_image_nonempty hn f
  have hpw := sort_image_pairwise_lt f
  generalize hsort : (Finset.univ.image f).sort (· ≤ ·) = l at hne hpw ⊢
  cases l with
  | nil => exact absurd rfl hne
  | cons v₀ vs =>
    simp only
    rw [zipWith_sum_swap p f (v₀ :: vs) vs]
    have hfirst : v₀ * ∑ i : Fin n, p i = ∑ i : Fin n, p i * v₀ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfirst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmem : f i ∈ v₀ :: vs := by
      rw [← hsort, Finset.mem_sort]
      exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    have htel := list_zipWith_indicator_sum (f i) v₀ vs hpw hmem
    rw [← mul_add, htel]

lemma zipWith_sum_le_of_pairwise_lt {n : ℕ} {P₁ P₂ : Finset (Fin n) → ℝ} (f : Fin n → ℝ)
    (hP : ∀ A, P₁ A ≤ P₂ A) :
    ∀ (v₀ : ℝ) (vs : List ℝ),
      (v₀ :: vs).Pairwise (· < ·) →
      ((v₀ :: vs).zipWith
        (fun a b => (b - a) * P₁ (Finset.univ.filter fun i => b ≤ f i)) vs).sum ≤
      ((v₀ :: vs).zipWith
        (fun a b => (b - a) * P₂ (Finset.univ.filter fun i => b ≤ f i)) vs).sum
  | _, [], _ => by simp
  | v₀, v₁ :: vs', hpw => by
    have hlt : v₀ < v₁ := (List.pairwise_cons.mp hpw).1 v₁ (List.mem_cons_self ..)
    have hpw_tail : (v₁ :: vs').Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    simp only [List.zipWith_cons_cons, List.sum_cons]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hP _) (sub_nonneg.mpr (le_of_lt hlt)))
      (zipWith_sum_le_of_pairwise_lt f hP v₁ vs' hpw_tail)

theorem choquetIntegral_mono_capacity {n : ℕ} {P₁ P₂ : Finset (Fin n) → ℝ} (f : Fin n → ℝ)
    (huniv : P₁ Finset.univ = P₂ Finset.univ) (hP : ∀ A, P₁ A ≤ P₂ A) :
    choquetIntegral P₁ f ≤ choquetIntegral P₂ f := by
  unfold choquetIntegral
  have hpw := sort_image_pairwise_lt f
  generalize (Finset.univ.image f).sort (· ≤ ·) = l at hpw ⊢
  cases l with
  | nil => exact le_rfl
  | cons v₀ vs =>
    simp only [huniv]
    exact add_le_add le_rfl (zipWith_sum_le_of_pairwise_lt f hP v₀ vs hpw)

/-! ### Ordering (paper Propositions 6 and 7) `Ch_P(f) ≤ E_P(f) ≤ E_M(f)` -/

theorem choquet_le_naturalExtension_real {n : ℕ} (M : Set (Fin n → ℝ)) (hM : IsCredalSet M)
    (f : Fin n → ℝ) :
    choquetIntegral (lowerProb M) f ≤ naturalExtension M f := by
  have hn := isCredalSet_pos_dim hM
  refine le_naturalExtension hM f fun q hq => ?_
  rw [← choquetIntegral_additive hn q f]
  exact choquetIntegral_mono_capacity f (by rw [lowerProb_univ hM, hq.1.2]) hq.2

theorem naturalExtension_le_lowerPrevision_real {n : ℕ} (M : Set (Fin n → ℝ)) (hM : IsCredalSet M)
    (f : Fin n → ℝ) :
    naturalExtension M f ≤ lowerPrevision M f := by
  obtain ⟨p, hpM, hp⟩ := lowerPrevision_attained hM f
  rw [hp]
  exact naturalExtension_le hM f (subset_eventCore hM hpM)

/-- For every credal set `M` and unit-range gamble `f : Fin n → ℝ`, the Choquet integral
with respect to `lowerProb M` is at most the event natural extension `naturalExtension M f`. -/
theorem choquet_le_naturalExtension {n : ℕ} (M : Set (Fin n → ℝ)) (hM : IsCredalSet M)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    choquetIntegral (lowerProb M) f ≤ naturalExtension M f := by
  have _ := hf
  exact choquet_le_naturalExtension_real M hM f

/-- For every credal set `M` and unit-range gamble `f : Fin n → ℝ`, the event natural
extension `naturalExtension M f` is at most the coherent lower prevision `lowerPrevision M f`. -/
theorem naturalExtension_le_lowerPrevision {n : ℕ} (M : Set (Fin n → ℝ)) (hM : IsCredalSet M)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    naturalExtension M f ≤ lowerPrevision M f := by
  have _ := hf
  exact naturalExtension_le_lowerPrevision_real M hM f

/-! ### Equivariance and permutation invariance of `choquetIntegral` -/

lemma list_eq_of_perm_of_pairwise_le :
    ∀ {l₁ l₂ : List ℝ}, l₁.Perm l₂ → l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hperm, _, _ => absurd hperm.length_eq (by simp)
  | _ :: _, [], hperm, _, _ => absurd hperm.length_eq (by simp)
  | a :: t₁, b :: t₂, hperm, hp₁, hp₂ => by
    have hab : a = b := by
      have ha_mem : a ∈ b :: t₂ := hperm.subset (List.mem_cons_self ..)
      have hb_mem : b ∈ a :: t₁ := hperm.symm.subset (List.mem_cons_self ..)
      have h1 : a ≤ b := by
        rcases List.mem_cons.mp hb_mem with rfl | hb'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp₁).1 b hb'
      have h2 : b ≤ a := by
        rcases List.mem_cons.mp ha_mem with rfl | ha'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp₂).1 a ha'
      exact le_antisymm h1 h2
    subst hab
    congr 1
    exact list_eq_of_perm_of_pairwise_le (hperm.cons_inv)
      (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2

lemma list_zipWith_congr {α β γ : Type*} {f g : α → β → γ} (h : ∀ a b, f a b = g a b) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.zipWith f l₂ = l₁.zipWith g l₂
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: t₁, b :: t₂ => by
    simp only [List.zipWith_cons_cons, h a b, list_zipWith_congr h t₁ t₂]

lemma sort_eq_of_strictMono_map {s : Finset ℝ} {g : ℝ → ℝ} (hg : StrictMono g) :
    (s.image g).sort (· ≤ ·) = (s.sort (· ≤ ·)).map g := by
  refine list_eq_of_perm_of_pairwise_le ?_ (Finset.pairwise_sort _ _) ?_
  · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      ((Finset.sort_nodup _ _).map hg.injective)]
    intro y
    simp only [Finset.mem_sort, Finset.mem_image, List.mem_map]
  · exact ((Finset.pairwise_sort s (· ≤ ·)).map g (fun _ _ h => hg.monotone h))

theorem choquetIntegral_const {n : ℕ} (hn : 0 < n) (P : Finset (Fin n) → ℝ) (c : ℝ) :
    choquetIntegral P (fun _ => c) = c * P Finset.univ := by
  unfold choquetIntegral
  have himg : Finset.univ.image (fun _ : Fin n => c) = {c} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, hn⟩, h.symm⟩⟩
  rw [himg, Finset.sort_singleton]
  simp

theorem choquetIntegral_add_const {n : ℕ} (hn : 0 < n) (P : Finset (Fin n) → ℝ)
    (hP : P Finset.univ = 1) (f : Fin n → ℝ) (c : ℝ) :
    choquetIntegral P (fun i => f i + c) = choquetIntegral P f + c := by
  unfold choquetIntegral
  have himg : Finset.univ.image (fun i => f i + c) =
      (Finset.univ.image f).image (fun x => x + c) := by
    rw [Finset.image_image]; rfl
  have hsm : StrictMono (fun x : ℝ => x + c) := fun _ _ h => by linarith
  rw [himg, sort_eq_of_strictMono_map hsm]
  have hne := sort_image_nonempty hn f
  generalize (Finset.univ.image f).sort (· ≤ ·) = l at hne ⊢
  cases l with
  | nil => exact absurd rfl hne
  | cons v₀ vs =>
    simp only [List.map_cons, hP, mul_one]
    have hzip :
        (((v₀ + c) :: vs.map (· + c)).zipWith
          (fun a b => (b - a) * P (Finset.univ.filter fun i => b ≤ f i + c))
          (vs.map (· + c))) =
        ((v₀ :: vs).zipWith
          (fun a b => (b - a) * P (Finset.univ.filter fun i => b ≤ f i))
          vs) := by
      have hmc : (v₀ + c) :: vs.map (· + c) = (v₀ :: vs).map (· + c) := rfl
      rw [hmc, List.zipWith_map_left, List.zipWith_map_right]
      refine list_zipWith_congr (fun a b => ?_) _ _
      have hflt : (Finset.univ.filter fun i => b + c ≤ f i + c) =
          Finset.univ.filter fun i => b ≤ f i := by
        ext i; simp
      rw [hflt]
      ring
    rw [hzip]
    ring

theorem choquetIntegral_smul_pos {n : ℕ} (hn : 0 < n) (P : Finset (Fin n) → ℝ)
    (f : Fin n → ℝ) {α : ℝ} (hα : 0 < α) :
    choquetIntegral P (fun i => α * f i) = α * choquetIntegral P f := by
  unfold choquetIntegral
  have himg : Finset.univ.image (fun i => α * f i) =
      (Finset.univ.image f).image (fun x => α * x) := by
    rw [Finset.image_image]; rfl
  rw [himg, sort_eq_of_strictMono_map (strictMono_mul_left_of_pos hα)]
  have hne := sort_image_nonempty hn f
  generalize (Finset.univ.image f).sort (· ≤ ·) = l at hne ⊢
  cases l with
  | nil => exact absurd rfl hne
  | cons v₀ vs =>
    simp only [List.map_cons]
    have hzip :
        ((α * v₀ :: vs.map (α * ·)).zipWith
          (fun a b => (b - a) * P (Finset.univ.filter fun i => b ≤ α * f i))
          (vs.map (α * ·))) =
        ((v₀ :: vs).zipWith
          (fun a b => (b - a) * P (Finset.univ.filter fun i => b ≤ f i))
          vs).map (α * ·) := by
      have hmc : α * v₀ :: vs.map (α * ·) = (v₀ :: vs).map (α * ·) := rfl
      rw [hmc, List.zipWith_map_left, List.zipWith_map_right, List.map_zipWith]
      refine list_zipWith_congr (fun a b => ?_) _ _
      have hflt : (Finset.univ.filter fun i => α * b ≤ α * f i) =
          Finset.univ.filter fun i => b ≤ f i := by
        ext i; simp [mul_le_mul_iff_right₀ hα]
      rw [hflt]
      ring
    rw [hzip, List.sum_map_mul_left]
    simp only [List.map_id']
    ring

/-! ### Relabeling invariance under permutations `σ : Equiv.Perm (Fin n)` -/

def permuteCredal {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  (fun p : Fin n → ℝ => p ∘ σ) '' M

theorem isProbDist_comp_equiv {n : ℕ} (σ : Equiv.Perm (Fin n)) {p : Fin n → ℝ}
    (hp : IsProbDist p) : IsProbDist (p ∘ σ) := by
  refine ⟨fun i => hp.1 (σ i), ?_⟩
  simpa [Function.comp] using (Equiv.sum_comp σ p).trans hp.2

theorem isCredalSet_permuteCredal {n : ℕ} (σ : Equiv.Perm (Fin n)) {M : Set (Fin n → ℝ)}
    (hM : IsCredalSet M) : IsCredalSet (permuteCredal σ M) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun p => p ∘ σ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcont : Continuous L := continuous_pi fun i => continuous_apply (σ i)
  refine ⟨hM.1.image _, hM.2.1.image hcont, hM.2.2.1.linear_image L, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact isProbDist_comp_equiv σ (hM.2.2.2 p hp)

theorem lowerProb_permuteCredal {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Set (Fin n → ℝ))
    (A : Finset (Fin n)) :
    lowerProb (permuteCredal σ M) A = lowerProb M (A.map σ.toEmbedding) := by
  unfold lowerProb permuteCredal
  congr 1
  ext y
  simp only [Set.mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p, hp, ?_⟩
    simp [Finset.sum_map]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p, hp, ?_⟩
    simp [Finset.sum_map]

theorem eventCore_permuteCredal {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Set (Fin n → ℝ)) :
    eventCore (permuteCredal σ M) = permuteCredal σ (eventCore M) := by
  ext q
  simp only [eventCore, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hq, hdom⟩
    refine ⟨q ∘ σ.symm, ⟨isProbDist_comp_equiv σ.symm hq, fun A => ?_⟩, ?_⟩
    · have hA := hdom (A.map σ.symm.toEmbedding)
      rw [lowerProb_permuteCredal] at hA
      have hmap : (A.map σ.symm.toEmbedding).map σ.toEmbedding = A := by
        ext i; simp
      rw [hmap] at hA
      simpa [Finset.sum_map] using hA
    · ext i; simp
  · rintro ⟨r, ⟨hr, hdom⟩, rfl⟩
    refine ⟨isProbDist_comp_equiv σ hr, fun A => ?_⟩
    rw [lowerProb_permuteCredal]
    simpa [Finset.sum_map] using hdom (A.map σ.toEmbedding)

theorem lowerPrevision_permuteCredal {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Set (Fin n → ℝ))
    (f : Fin n → ℝ) :
    lowerPrevision (permuteCredal σ M) (f ∘ σ) = lowerPrevision M f := by
  unfold lowerPrevision permuteCredal
  congr 1
  ext y
  simp only [Set.mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, (Equiv.sum_comp σ (fun i => p i * f i)).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, Equiv.sum_comp σ (fun i => p i * f i)⟩

theorem naturalExtension_permuteCredal {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Set (Fin n → ℝ))
    (f : Fin n → ℝ) :
    naturalExtension (permuteCredal σ M) (f ∘ σ) = naturalExtension M f := by
  unfold naturalExtension
  rw [eventCore_permuteCredal, lowerPrevision_permuteCredal]

theorem choquetIntegral_permuteCredal {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Set (Fin n → ℝ))
    (f : Fin n → ℝ) :
    choquetIntegral (lowerProb (permuteCredal σ M)) (f ∘ σ) =
      choquetIntegral (lowerProb M) f := by
  unfold choquetIntegral
  have himg : Finset.univ.image (f ∘ σ) = Finset.univ.image f := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
  rw [himg]
  generalize (Finset.univ.image f).sort (· ≤ ·) = l
  cases l with
  | nil => rfl
  | cons v₀ vs =>
    simp only
    have huniv : lowerProb (permuteCredal σ M) Finset.univ = lowerProb M Finset.univ := by
      rw [lowerProb_permuteCredal]
      congr 1
      ext i; simp
    rw [huniv]
    congr 1
    congr 1
    refine list_zipWith_congr (fun a b => ?_) _ _
    rw [lowerProb_permuteCredal]
    congr 2
    ext i
    simp

/-! ### Sorted-vector formula for `choquetIntegral` -/

/-- For any monotone gamble `f : Fin n → ℝ` (with `0 < n`), `choquetIntegral P f` equals the
standard sorted-chain formula `f 0 * P univ + ∑ k, (f (k+1) - f k) * P {i | f (k+1) ≤ f i}`. -/
theorem choquetIntegral_eq_monotone_sum {n : ℕ} (hn : 0 < n) (P : Finset (Fin n) → ℝ)
    (f : Fin n → ℝ) (hf : Monotone f) :
    choquetIntegral P f =
      f ⟨0, hn⟩ * P Finset.univ +
        ∑ k : Fin (n - 1),
          (f ⟨k.1 + 1, by omega⟩ - f ⟨k.1, by omega⟩) *
            P (Finset.univ.filter fun i => f ⟨k.1 + 1, by omega⟩ ≤ f i) := by
  -- Prove by comparing both sides on the strictly increasing list of distinct values of `f`.
  -- Induct on the last index `m < n` of the prefix, then take `m = n - 1`.
  suffices hgen : ∀ (m : ℕ) (hm : m < n),
      let S_m := (Finset.univ.filter fun i : Fin n => i.1 ≤ m).image f
      (match S_m.sort (· ≤ ·) with
       | [] => 0
       | v₀ :: vs =>
         v₀ * P Finset.univ +
           ((v₀ :: vs).zipWith
             (fun a b => (b - a) * P (Finset.univ.filter fun i => b ≤ f i))
             vs).sum) =
        f ⟨0, hn⟩ * P Finset.univ +
          ∑ k : Fin m,
            (f ⟨k.1 + 1, by omega⟩ - f ⟨k.1, by omega⟩) *
              P (Finset.univ.filter fun i => f ⟨k.1 + 1, by omega⟩ ≤ f i) by
    have htop := hgen (n - 1) (by omega)
    have hflt : (Finset.univ.filter fun i : Fin n => i.1 ≤ n - 1) = Finset.univ := by
      ext i; simp; omega
    rw [hflt] at htop
    exact htop
  intro m hm
  induction m with
  | zero =>
    dsimp only
    have himg : ((Finset.univ.filter fun i : Fin n => i.1 ≤ 0).image f) = {f ⟨0, hn⟩} := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have : i = ⟨0, hn⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
        rw [this]
      · rintro rfl
        exact ⟨⟨0, hn⟩, le_rfl, rfl⟩
    rw [himg, Finset.sort_singleton]
    simp
  | succ m ih =>
    dsimp only at ih ⊢
    have hm' : m < n := by omega
    have ih' := ih hm'
    have hstep : f ⟨m, hm'⟩ ≤ f ⟨m + 1, hm⟩ := hf (by simp [Fin.le_def])
    have hS_eq :
        (Finset.univ.filter fun i : Fin n => i.1 ≤ m + 1).image f =
          insert (f ⟨m + 1, hm⟩) ((Finset.univ.filter fun i : Fin n => i.1 ≤ m).image f) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.le_succ_iff.mp hi with hle | heq
        · exact Or.inr ⟨i, hle, rfl⟩
        · left
          congr 1
          exact Fin.ext heq
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨⟨m + 1, hm⟩, le_rfl, rfl⟩
        · exact ⟨i, Nat.le_succ_of_le hi, rfl⟩
    have hsum_succ :
        ∑ k : Fin (m + 1),
          (f ⟨k.1 + 1, by omega⟩ - f ⟨k.1, by omega⟩) *
            P (Finset.univ.filter fun i => f ⟨k.1 + 1, by omega⟩ ≤ f i) =
        (∑ k : Fin m,
          (f ⟨k.1 + 1, by omega⟩ - f ⟨k.1, by omega⟩) *
            P (Finset.univ.filter fun i => f ⟨k.1 + 1, by omega⟩ ≤ f i)) +
        (f ⟨m + 1, hm⟩ - f ⟨m, hm'⟩) *
          P (Finset.univ.filter fun i => f ⟨m + 1, hm⟩ ≤ f i) := by
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsum_succ, ← add_assoc, ← ih']
    rcases lt_or_eq_of_le hstep with hlt | heq
    · -- Strict jump: `f ⟨m+1⟩` is strictly greater than every element in `S_m`, so it appends to the end!
      set S_m := (Finset.univ.filter fun i : Fin n => i.1 ≤ m).image f
      have hall_lt : ∀ x ∈ S_m, x < f ⟨m + 1, hm⟩ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        have hi_le : i ≤ ⟨m, hm'⟩ := (Finset.mem_filter.mp hi).2
        exact lt_of_le_of_lt (hf hi_le) hlt
      have hmax_mem : f ⟨m, hm'⟩ ∈ S_m :=
        Finset.mem_image.mpr ⟨⟨m, hm'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩
      have hsort_append :
          (insert (f ⟨m + 1, hm⟩) S_m).sort (· ≤ ·) =
            S_m.sort (· ≤ ·) ++ [f ⟨m + 1, hm⟩] := by
        refine list_eq_of_perm_of_pairwise_le ?_ (Finset.pairwise_sort _ _) ?_
        · have hnotmem : f ⟨m + 1, hm⟩ ∉ S_m := fun h => lt_irrefl _ (hall_lt _ h)
          have hnd2 : (S_m.sort (· ≤ ·) ++ [f ⟨m + 1, hm⟩]).Nodup := by
            rw [List.nodup_append]
            refine ⟨Finset.sort_nodup _ _, List.nodup_singleton _, ?_⟩
            intro x hx y hy
            simp only [List.mem_singleton] at hy
            subst hy
            rw [Finset.mem_sort] at hx
            exact ne_of_lt (hall_lt x hx)
          rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd2]
          intro y
          simp [Finset.mem_sort, or_comm]
        · rw [List.pairwise_append]
          refine ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _, ?_⟩
          intro x hx y hy
          simp only [List.mem_singleton] at hy
          subst hy
          rw [Finset.mem_sort] at hx
          exact le_of_lt (hall_lt x hx)
      rw [hS_eq, hsort_append]
      -- Identify the last element of `S_m.sort (· ≤ ·)` as `f ⟨m, hm'⟩`
      have hne_Sm : S_m.sort (· ≤ ·) ≠ [] := by
        intro h
        have : f ⟨m, hm'⟩ ∈ S_m.sort (· ≤ ·) := (Finset.mem_sort _).mpr hmax_mem
        rw [h] at this; cases this
      have hlast : (S_m.sort (· ≤ ·)).getLast hne_Sm = f ⟨m, hm'⟩ := by
        have hmem_last : (S_m.sort (· ≤ ·)).getLast hne_Sm ∈ S_m :=
          (Finset.mem_sort _).mp (List.getLast_mem hne_Sm)
        have hle1 : (S_m.sort (· ≤ ·)).getLast hne_Sm ≤ f ⟨m, hm'⟩ := by
          rcases Finset.mem_image.mp hmem_last with ⟨i, hi, he⟩
          rw [← he]
          exact hf (Finset.mem_filter.mp hi).2
        have hle2 : f ⟨m, hm'⟩ ≤ (S_m.sort (· ≤ ·)).getLast hne_Sm := by
          have hpw := Finset.pairwise_sort S_m (· ≤ ·)
          have hmem' : f ⟨m, hm'⟩ ∈ S_m.sort (· ≤ ·) := (Finset.mem_sort _).mpr hmax_mem
          have hlast_eq : ∀ (l : List ℝ) (hl : l ≠ []), l.Pairwise (· ≤ ·) →
              ∀ x ∈ l, x ≤ l.getLast hl := by
            intro l
            induction l with
            | nil => intro hl; exact absurd rfl hl
            | cons a t iht =>
              intro _ hpwl x hx
              cases t with
              | nil =>
                simp only [List.mem_singleton] at hx
                simp [hx]
              | cons b t' =>
                simp only [List.getLast_cons_cons]
                rcases List.mem_cons.mp hx with rfl | hxt
                · exact (List.pairwise_cons.mp hpwl).1 _ (List.getLast_mem (List.cons_ne_nil b t'))
                · exact iht (List.cons_ne_nil b t') (List.pairwise_cons.mp hpwl).2 x hxt
          exact hlast_eq _ hne_Sm hpw _ hmem'
        exact le_antisymm hle1 hle2
      have hzip_append : ∀ (g : ℝ → ℝ → ℝ) (v₀ : ℝ) (vs : List ℝ) (w : ℝ),
          ((v₀ :: (vs ++ [w])).zipWith g (vs ++ [w])).sum =
            ((v₀ :: vs).zipWith g vs).sum + g ((v₀ :: vs).getLast (List.cons_ne_nil v₀ vs)) w := by
        intro g v₀ vs w
        induction vs generalizing v₀ with
        | nil => simp
        | cons v₁ vs' ihvs =>
          simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons,
            List.getLast_cons_cons]
          rw [ihvs v₁, add_assoc]
      cases hls : S_m.sort (· ≤ ·) with
      | nil => exact absurd hls hne_Sm
      | cons v₀ vs =>
        simp only [List.cons_append]
        rw [hzip_append]
        have hlast' : (v₀ :: vs).getLast (List.cons_ne_nil v₀ vs) = f ⟨m, hm'⟩ := by
          simpa [hls] using hlast
        rw [hlast']
        ring
    · -- Tied value: `f ⟨m+1⟩ = f ⟨m⟩`, so `insert` leaves `S_m` unchanged and the increment is 0!
      have hmem : f ⟨m + 1, hm⟩ ∈ (Finset.univ.filter fun i : Fin n => i.1 ≤ m).image f := by
        rw [← heq]
        exact Finset.mem_image.mpr ⟨⟨m, hm'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩
      rw [hS_eq, Finset.insert_eq_of_mem hmem, heq, sub_self, zero_mul, add_zero]

/-- For any normalized capacity `P` (`P Finset.univ = 1`), gamble `f : Fin (m + 1) → ℝ`, and
any sorting permutation `σ : Equiv.Perm (Fin (m + 1))` with `Monotone (f ∘ σ)`, the canonical
`choquetIntegral P f` coincides with the standard sorted-vector Choquet formula, establishing
tie-invariance across all sorting permutations. -/
theorem choquetIntegral_eq_sorted_perm_sum {m : ℕ} (P : Finset (Fin (m + 1)) → ℝ)
    (hP : P Finset.univ = 1) (f : Fin (m + 1) → ℝ)
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : Monotone (f ∘ σ)) :
    choquetIntegral P f =
      f (σ 0) +
        ∑ k : Fin m,
          (f (σ k.succ) - f (σ k.castSucc)) *
            P (Finset.univ.filter fun i => f (σ k.succ) ≤ f i) := by
  let P' : Finset (Fin (m + 1)) → ℝ := fun A => P (A.map σ.toEmbedding)
  have hchoq_eq : choquetIntegral P' (f ∘ σ) = choquetIntegral P f := by
    unfold choquetIntegral
    have himg : Finset.univ.image (f ∘ σ) = Finset.univ.image f := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
      exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
    rw [himg]
    generalize (Finset.univ.image f).sort (· ≤ ·) = l
    cases l with
    | nil => rfl
    | cons v₀ vs =>
      simp only
      have huniv : P' Finset.univ = P Finset.univ := by
        dsimp only [P']
        congr 1; ext i; simp
      rw [huniv]
      congr 1; congr 1
      refine list_zipWith_congr (fun a b => ?_) _ _
      dsimp only [P']
      congr 2; ext i; simp
  rw [← hchoq_eq, choquetIntegral_eq_monotone_sum (Nat.succ_pos m) P' (f ∘ σ) hσ]
  have hP'_univ : P' Finset.univ = 1 := by
    dsimp only [P']
    have hmap : Finset.univ.map σ.toEmbedding = Finset.univ := by ext i; simp
    rw [hmap, hP]
  rw [hP'_univ, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [P', Function.comp]
  congr 2
  ext i
  have hks : (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) = k.succ := Fin.ext rfl
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩; rwa [hks] at hj
  · intro hi; exact ⟨σ.symm i, by rw [hks]; simpa using hi, σ.apply_symm_apply i⟩

end CoherentPrevisionChoquetGap
