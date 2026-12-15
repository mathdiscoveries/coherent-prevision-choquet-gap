/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import CoherentPrevisionChoquetGap.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise Total-Variation Hausdorff Duality

Proves `tvHausdorff_duality`: for every nonempty compact convex credal set `M` on `Fin n`,
`sSup {d | ∃ f ∈ [0, 1]^n, d = lowerPrevision M f - naturalExtension M f} = tvHausdorffCore M`.

This pointwise duality adapts the total-variation Hausdorff metric identity of Škulj and Hable
(2009, Theorem 1; 2013, who attribute a similar statement to Lemma 6.7 of R. Hable's 2009 doctoral
thesis) to the event core `eventCore M` and unit-range gambles `[0, 1]^n`. The proof here uses
finite-dimensional Hahn-Banach separation (`geometric_hahn_banach_compact_closed`) between
the compact convex set `{p - q | p ∈ M}` and closed total-variation balls around `0`.
-/

@[expose] public section

namespace CoherentPrevisionChoquetGap

theorem tvDist_nonneg {n : ℕ} (p q : Fin n → ℝ) : 0 ≤ tvDist p q := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => abs_nonneg _)

theorem tvDist_le_one {n : ℕ} {p q : Fin n → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    tvDist p q ≤ 1 := by
  unfold tvDist
  have hsum : ∑ i : Fin n, |p i - q i| ≤ 2 := by
    calc ∑ i : Fin n, |p i - q i|
        ≤ ∑ i : Fin n, (p i + q i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_le]
          exact ⟨by linarith [hp.1 i, hq.1 i], by linarith [hp.1 i, hq.1 i]⟩
      _ = (∑ i, p i) + (∑ i, q i) := Finset.sum_add_distrib
      _ = 2 := by rw [hp.2, hq.2]; norm_num
  linarith

/-- Total-variation bound on expectation differences for unit-range gambles:
for probability distributions `p, q` and `f : Fin n → [0, 1]`,
`∑ i, (p i - q i) * f i ≤ tvDist p q`. -/
theorem sum_sub_mul_le_tvDist {n : ℕ} {p q : Fin n → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    ∑ i, (p i - q i) * f i ≤ tvDist p q := by
  have hzero : ∑ i : Fin n, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
  have hshift : ∑ i : Fin n, (p i - q i) * f i = ∑ i : Fin n, (p i - q i) * (f i - 1 / 2) := by
    have hsplit : ∑ i : Fin n, (p i - q i) * f i =
        (∑ i : Fin n, (p i - q i) * (f i - 1 / 2)) + (1 / 2 : ℝ) * ∑ i : Fin n, (p i - q i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, hzero, mul_zero, add_zero]
  rw [hshift]
  unfold tvDist
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hf_abs : |f i - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [(hf i).1], by linarith [(hf i).2]⟩
  calc (p i - q i) * (f i - 1 / 2)
      ≤ |(p i - q i) * (f i - 1 / 2)| := le_abs_self _
    _ = |p i - q i| * |f i - 1 / 2| := abs_mul _ _
    _ ≤ |p i - q i| * (1 / 2) := mul_le_mul_of_nonneg_left hf_abs (abs_nonneg _)
    _ = (1 / 2) * |p i - q i| := mul_comm _ _

lemma tvDist_sInf_attained {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M) (q : Fin n → ℝ) :
    ∃ p ∈ M, sInf ((fun p => tvDist p q) '' M) = tvDist p q :=
  compact_image_sInf_attained hM.1 hM.2.1 (continuous_tvDist_left q)

lemma bddAbove_tvHausdorff_set {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M) :
    BddAbove ((fun q => sInf ((fun p => tvDist p q) '' M)) '' eventCore M) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨p, hpM, hp⟩ := tvDist_sInf_attained hM q
  dsimp only
  rw [hp]
  exact tvDist_le_one (hM.2.2.2 p hpM) hq.1

lemma fin_vec_eq_sum_single {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

/-- Pointwise Total-Variation Hausdorff Duality (adapting Škulj & Hable 2009 Theorem 1 / 2013,
who attribute a similar statement to R. Hable's 2009 thesis, to `eventCore M` and `[0, 1]^n`): for
every nonempty compact convex credal set `M` on `Fin n`,
`sup_{f ∈ [0, 1]^n} (lowerPrevision M f - naturalExtension M f) = tvHausdorffCore M`. -/
theorem tvHausdorff_duality {n : ℕ} (M : Set (Fin n → ℝ)) (hM : IsCredalSet M) :
    sSup {d : ℝ | ∃ f : Fin n → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
      d = lowerPrevision M f - naturalExtension M f} = tvHausdorffCore M := by
  set S : Set ℝ := {d : ℝ | ∃ f : Fin n → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
    d = lowerPrevision M f - naturalExtension M f}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [lowerPrevision_const hM 0, naturalExtension,
      lowerPrevision_const (isCredalSet_eventCore hM) 0, sub_self]
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  -- Direction 1: every `d ∈ S` is bounded above by `tvHausdorffCore M`
  have hS_le : ∀ d ∈ S, d ≤ tvHausdorffCore M := by
    rintro d ⟨f, hf, rfl⟩
    obtain ⟨q, hq, hnat⟩ := naturalExtension_attained hM f
    obtain ⟨p, hpM, htv⟩ := tvDist_sInf_attained hM q
    have hlp : lowerPrevision M f ≤ ∑ i, p i * f i := lowerPrevision_le hM f hpM
    have hdiff : lowerPrevision M f - naturalExtension M f ≤ ∑ i, (p i - q i) * f i := by
      rw [hnat]
      have hsub : (∑ i, p i * f i) - (∑ i, q i * f i) = ∑ i, (p i - q i) * f i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have htv_le : tvDist p q ≤ tvHausdorffCore M := by
      unfold tvHausdorffCore
      rw [← htv]
      exact le_csSup (bddAbove_tvHausdorff_set hM) ⟨q, hq, rfl⟩
    exact hdiff.trans ((sum_sub_mul_le_tvDist (hM.2.2.2 p hpM) hq.1 hf).trans htv_le)
  have hS_bdd : BddAbove S := ⟨tvHausdorffCore M, hS_le⟩
  refine le_antisymm (csSup_le hS_ne hS_le) ?_
  -- Direction 2: `tvHausdorffCore M ≤ sSup S` via Hahn-Banach separation
  unfold tvHausdorffCore
  refine csSup_le ((isCredalSet_eventCore hM).1.image _) ?_
  rintro _ ⟨q, hq, rfl⟩
  dsimp only
  set δ : ℝ := sInf ((fun p => tvDist p q) '' M)
  have h0_le_sSup : (0 : ℝ) ≤ sSup S := le_csSup hS_bdd h0S
  by_contra hlt
  push Not at hlt
  set r : ℝ := (sSup S + δ) / 2 with hr_def
  have hr0 : 0 < r := by linarith [hr_def]
  have hr : r < δ := by linarith [hr_def]
  have hsr : sSup S < r := by linarith [hr_def]
  -- Strictly separate compact convex `K = {p - q | p ∈ M}` from closed convex TV ball `B` of radius `r`
  let K : Set (Fin n → ℝ) := (fun p => p - q) '' M
  let B : Set (Fin n → ℝ) := {v : Fin n → ℝ | (1 / 2 : ℝ) * ∑ i, |v i| ≤ r}
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ a b ha hb hab
    refine ⟨a • p₁ + b • p₂, hM.2.2.1 hp₁ hp₂ ha hb hab, ?_⟩
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * p₁ i + b * p₂ i - q i
        = a * p₁ i + b * p₂ i - (a + b) * q i := by rw [hab, one_mul]
      _ = a * (p₁ i - q i) + b * (p₂ i - q i) := by ring
  have hK_cpt : IsCompact K := hM.2.1.image (continuous_id.sub continuous_const)
  have hB_conv : Convex ℝ B := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    change (1 / 2 : ℝ) * ∑ i, |(a • v₁ + b • v₂) i| ≤ r
    have hsum : ∑ i : Fin n, |(a • v₁ + b • v₂) i| ≤
        a * ∑ i, |v₁ i| + b * ∑ i, |v₂ i| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc |a * v₁ i + b * v₂ i|
          ≤ |a * v₁ i| + |b * v₂ i| := abs_add_le _ _
        _ = |a| * |v₁ i| + |b| * |v₂ i| := by rw [abs_mul, abs_mul]
        _ = a * |v₁ i| + b * |v₂ i| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    have hv₁' : (1 / 2 : ℝ) * ∑ i, |v₁ i| ≤ r := hv₁
    have hv₂' : (1 / 2 : ℝ) * ∑ i, |v₂ i| ≤ r := hv₂
    calc (1 / 2 : ℝ) * ∑ i, |(a • v₁ + b • v₂) i|
        ≤ a * ((1 / 2 : ℝ) * ∑ i, |v₁ i|) + b * ((1 / 2 : ℝ) * ∑ i, |v₂ i|) := by linarith
      _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hv₁' ha)
          (mul_le_mul_of_nonneg_left hv₂' hb)
      _ = (a + b) * r := by ring
      _ = r := by rw [hab, one_mul]
  have hB_closed : IsClosed B :=
    isClosed_le (continuous_const.mul
      (continuous_finsetSum _ fun i _ => (continuous_apply i).abs)) continuous_const
  have hdisj : Disjoint K B := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hpM, rfl⟩ hmemB
    have htv_le_r : tvDist p q ≤ r := hmemB
    have hδ_le : δ ≤ tvDist p q := by
      obtain ⟨p₀, hp₀M, hp₀⟩ := tvDist_sInf_attained hM q
      have hbdd : BddBelow ((fun p => tvDist p q) '' M) :=
        ⟨0, by rintro _ ⟨_, _, rfl⟩; exact tvDist_nonneg _ _⟩
      exact csInf_le hbdd ⟨p, hpM, rfl⟩
    linarith
  obtain ⟨L₀, u, v, hK_lt, huv, hB_gt⟩ :=
    geometric_hahn_banach_compact_closed hK_conv hK_cpt hB_conv hB_closed hdisj
  let L : (Fin n → ℝ) →L[ℝ] ℝ := -L₀
  set t : ℝ := -v
  have hB_lt : ∀ b ∈ B, L b < t := fun b hb => by
    change -L₀ b < -v
    linarith [hB_gt b hb]
  have hK_gt : ∀ w ∈ K, t < L w := fun w hw => by
    change -v < -L₀ w
    linarith [hK_lt w hw, huv]
  have h0B : (0 : Fin n → ℝ) ∈ B := by
    change (1 / 2 : ℝ) * ∑ i : Fin n, |(0 : ℝ)| ≤ r
    simp [hr0.le]
  have ht_pos : 0 < t := by
    have h0 := hB_lt 0 h0B
    rw [map_zero] at h0
    exact h0
  let c : Fin n → ℝ := fun i => L (Pi.single i (1 : ℝ))
  have hL_eval : ∀ w : Fin n → ℝ, L w = ∑ i : Fin n, w i * c i := by
    intro w
    conv_lhs => rw [fin_vec_eq_sum_single w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  -- Pairwise difference bound: `r * (c i - c j) < t` for all `i, j`
  have hdiff_lt : ∀ i j : Fin n, r * (c i - c j) < t := by
    intro i j
    let d : Fin n → ℝ := r • (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
    have hdB : d ∈ B := by
      change (1 / 2 : ℝ) * ∑ k : Fin n, |d k| ≤ r
      by_cases hij : i = j
      · subst hij
        have hd0 : d = 0 := by simp [d]
        rw [hd0]
        simp [hr0.le]
      · have hsum_d : ∑ k : Fin n, |d k| = 2 * r := by
          have hterm : ∀ k : Fin n,
              |d k| = (if k = i then r else 0) + (if k = j then r else 0) := by
            intro k
            simp only [d, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
            by_cases hki : k = i
            · subst hki
              simp [hij, abs_of_pos hr0]
            · by_cases hkj : k = j
              · subst hkj
                simp [hki, abs_neg, abs_of_pos hr0]
              · simp [hki, hkj]
          simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        rw [hsum_d]
        linarith
    have hLd := hB_lt d hdB
    have hLd_eq : L d = r * (c i - c j) := by
      simp only [d, map_smul, map_sub, smul_eq_mul, c]
    linarith
  -- Construct unit-range separating gamble `f`
  let g : Fin n → ℝ := fun i => (r / t) * c i
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, isCredalSet_pos_dim hM⟩, Finset.mem_univ _⟩
  set m₀ : ℝ := Finset.univ.inf' hne_univ g
  let f : Fin n → ℝ := fun i => g i - m₀
  have hf : ∀ i : Fin n, 0 ≤ f i ∧ f i ≤ 1 := by
    intro i
    refine ⟨sub_nonneg.mpr (Finset.inf'_le g (Finset.mem_univ i)), ?_⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' hne_univ g
    have hgdiff : g i - g j₀ < 1 := by
      dsimp only [g]
      have h1 : r * (c i - c j₀) < t := hdiff_lt i j₀
      rw [show (r / t) * c i - (r / t) * c j₀ = (r * (c i - c j₀)) / t by ring]
      exact (div_lt_one ht_pos).mpr h1
    dsimp only [f]
    linarith
  have hsep : ∀ p ∈ M, r + ∑ i, q i * f i ≤ ∑ i, p i * f i := by
    intro p hpM
    have hLp : t < L (p - q) := hK_gt (p - q) ⟨p, hpM, rfl⟩
    rw [hL_eval] at hLp
    have hzero : ∑ i : Fin n, (p i - q i) = 0 := by
      rw [Finset.sum_sub_distrib, (hM.2.2.2 p hpM).2, hq.1.2, sub_self]
    have hsum_eq : ∑ i : Fin n, (p i - q i) * f i = (r / t) * ∑ i : Fin n, (p i - q i) * c i := by
      have h1 : ∑ i : Fin n, (p i - q i) * f i =
          (r / t) * (∑ i : Fin n, (p i - q i) * c i) - m₀ * ∑ i : Fin n, (p i - q i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [f, g]
        ring
      rw [h1, hzero, mul_zero, sub_zero]
    have hgt : r < ∑ i : Fin n, (p i - q i) * f i := by
      rw [hsum_eq]
      have hrt : 0 < r / t := div_pos hr0 ht_pos
      have hmul : (r / t) * t < (r / t) * ∑ i : Fin n, (p i - q i) * c i :=
        mul_lt_mul_of_pos_left hLp hrt
      have hrt_t : (r / t) * t = r := div_mul_cancel₀ r ht_pos.ne'
      linarith
    have hsplit : ∑ i : Fin n, (p i - q i) * f i = (∑ i, p i * f i) - (∑ i, q i * f i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hlp_ge : r + ∑ i, q i * f i ≤ lowerPrevision M f := le_lowerPrevision hM f hsep
  have hnat_le : naturalExtension M f ≤ ∑ i, q i * f i := naturalExtension_le hM f hq
  have hgap_ge : r ≤ lowerPrevision M f - naturalExtension M f := by linarith
  have hr_le : r ≤ sSup S := hgap_ge.trans (le_csSup hS_bdd ⟨f, hf, rfl⟩)
  linarith

end CoherentPrevisionChoquetGap
