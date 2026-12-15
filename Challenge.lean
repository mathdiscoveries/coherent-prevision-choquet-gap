/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Palomar Challenge: Exact Finite-Space Bounds and Pure-Event 1/e Law for Coherent Lower Previsions, Event Sufficiency, and Choquet Integration

Definitions verbatim as in `CoherentPrevisionChoquetGap/Defs.lean`; 15 compared theorems
matched by `Solution.lean` via `comparator.json`.
-/

@[expose] public section

namespace CoherentPrevisionChoquetGap

/-- A probability distribution on `Fin n`: nonnegative entries summing to `1`. -/
def IsProbDist {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- A credal set on `Fin n`: a nonempty, compact, convex set of probability distributions. -/
def IsCredalSet {n : ℕ} (M : Set (Fin n → ℝ)) : Prop :=
  M.Nonempty ∧ IsCompact M ∧ Convex ℝ M ∧ ∀ p ∈ M, IsProbDist p

/-- The coherent lower probability of an event `A` induced by a credal set `M`:
`lowerProb M A = inf_{p ∈ M} ∑ i ∈ A, p i`. -/
noncomputable def lowerProb {n : ℕ} (M : Set (Fin n → ℝ)) (A : Finset (Fin n)) : ℝ :=
  sInf ((fun p : Fin n → ℝ => ∑ i ∈ A, p i) '' M)

/-- The event core (envelope) of a credal set `M`: all probability distributions dominating
the lower probability `lowerProb M` on every event `A ⊆ Fin n`. -/
def eventCore {n : ℕ} (M : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {q | IsProbDist q ∧ ∀ A : Finset (Fin n), lowerProb M A ≤ ∑ i ∈ A, q i}

/-- The coherent lower prevision of a gamble `f : Fin n → ℝ` induced by a credal set `M`:
`lowerPrevision M f = inf_{p ∈ M} ∑ i, p i * f i`. -/
noncomputable def lowerPrevision {n : ℕ} (M : Set (Fin n → ℝ)) (f : Fin n → ℝ) : ℝ :=
  sInf ((fun p : Fin n → ℝ => ∑ i, p i * f i) '' M)

/-- The natural extension of the event lower probability `lowerProb M` to a gamble `f`,
equal to the coherent lower prevision over the event core `eventCore M`. -/
noncomputable def naturalExtension {n : ℕ} (M : Set (Fin n → ℝ)) (f : Fin n → ℝ) : ℝ :=
  lowerPrevision (eventCore M) f

/-- The Choquet integral of a gamble `f : Fin n → ℝ` with respect to a set function
`P : Finset (Fin n) → ℝ`, defined canonically via the sorted distinct values of `f`:
if `v₀ < v₁ < ... < vₘ` are the sorted values of `f`, then
`choquetIntegral P f = v₀ * P univ + ∑_{j=1}^m (vⱼ - v_{j-1}) * P {i | vⱼ ≤ f i}`. -/
noncomputable def choquetIntegral {n : ℕ} (P : Finset (Fin n) → ℝ) (f : Fin n → ℝ) : ℝ :=
  match (Finset.univ.image f).sort (· ≤ ·) with
  | [] => 0
  | v₀ :: vs =>
    v₀ * P Finset.univ +
      ((v₀ :: vs).zipWith
        (fun a b => (b - a) * P (Finset.univ.filter fun i => b ≤ f i))
        vs).sum

/-- Total-variation distance between two distributions on `Fin n`. -/
noncomputable def tvDist {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, |p i - q i|

/-- Directed total-variation Hausdorff distance from the event core `eventCore M` to `M`:
`sup_{q ∈ eventCore M} inf_{p ∈ M} tvDist p q`. -/
noncomputable def tvHausdorffCore {n : ℕ} (M : Set (Fin n → ℝ)) : ℝ :=
  sSup ((fun q => sInf ((fun p => tvDist p q) '' M)) '' eventCore M)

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
  sorry

/-- For every credal set `M` and unit-range gamble `f : Fin n → ℝ`, the Choquet integral
with respect to `lowerProb M` is at most the event natural extension `naturalExtension M f`. -/
theorem choquet_le_naturalExtension {n : ℕ} (M : Set (Fin n → ℝ)) (hM : IsCredalSet M)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    choquetIntegral (lowerProb M) f ≤ naturalExtension M f := by
  sorry

/-- For every credal set `M` and unit-range gamble `f : Fin n → ℝ`, the event natural
extension `naturalExtension M f` is at most the coherent lower prevision `lowerPrevision M f`. -/
theorem naturalExtension_le_lowerPrevision {n : ℕ} (M : Set (Fin n → ℝ)) (hM : IsCredalSet M)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    naturalExtension M f ≤ lowerPrevision M f := by
  sorry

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
  sorry

/-- Exact Finite-Space Credal-Choquet Upper Bound: specialization of
`credal_choquet_gap_le_finite_range` to `k = n`. -/
theorem credal_choquet_gap_le_exact {n : ℕ} (hn : 2 ≤ n)
    (M : Set (Fin n → ℝ)) (hM : IsCredalSet M)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    lowerPrevision M f - choquetIntegral (lowerProb M) f ≤
      (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ (n - 1) ∧
    (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ (n - 1) < Real.exp (-1) := by
  sorry

/-- Pointwise Total-Variation Hausdorff Duality (adapting Škulj & Hable 2009 Theorem 1 / 2013,
who attribute a similar statement to R. Hable's 2009 thesis, to `eventCore M` and `[0, 1]^n`): for
every nonempty compact convex credal set `M` on `Fin n`,
`sup_{f ∈ [0, 1]^n} (lowerPrevision M f - naturalExtension M f) = tvHausdorffCore M`. -/
theorem tvHausdorff_duality {n : ℕ} (M : Set (Fin n → ℝ)) (hM : IsCredalSet M) :
    sSup {d : ℝ | ∃ f : Fin n → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
      d = lowerPrevision M f - naturalExtension M f} = tvHausdorffCore M := by
  sorry

/-- Simultaneous Exact Event-Core Attainment & Exact Finite Triple Law (existence-only
comparison): for every `n ≥ 2`, there exist a credal set `M`, a unit-range gamble `f ∈ [0, 1]^n`,
and `q ∈ eventCore M` (forced outside `M` for `n ≥ 3` by positive distance) with `q · f = C(f)`
simultaneously attaining `((n - 2) / (n - 1)) ^ (n - 1)` for TV distance to `M`, `P - C`,
`P - E`, and `tvHausdorffCore M`. The compared type certifies existence only; the Solution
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
  sorry

/-- On spaces of size `n ≤ 3`, the pure-event natural extension coincides identically with the
Choquet integral. -/
theorem pure_event_gap_le_three_eq_zero {n : ℕ} (hn : n ≤ 3)
    (M : Set (Fin n → ℝ)) (hM : IsCredalSet M)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    naturalExtension M f - choquetIntegral (lowerProb M) f = 0 := by
  sorry

/-- Core perturbation transfer lemma: if `q ∈ eventCore M` cannot be perturbed by transferring
positive mass from state `j` to state `i` (`i ≠ j`) without leaving `eventCore M`, then some event
`A` containing `j` and omitting `i` must be tight (`∑ k ∈ A, q k = lowerProb M A`). -/
theorem exists_tight_of_no_transfer {n : ℕ} {M : Set (Fin n → ℝ)} (hM : IsCredalSet M)
    {q : Fin n → ℝ} (hq : q ∈ eventCore M) {i j : Fin n} (hij : i ≠ j)
    (hno : ∀ ε : ℝ, 0 < ε →
      (fun k => q k + (if k = i then ε else 0) - (if k = j then ε else 0)) ∉ eventCore M) :
    ∃ A : Finset (Fin n), j ∈ A ∧ i ∉ A ∧ ∑ k ∈ A, q k = lowerProb M A := by
  sorry

/-- Four-state upper bound: on 4 states, every credal set `M` and unit-range gamble
`f ∈ [0, 1]^4` satisfy `naturalExtension M f - choquetIntegral (lowerProb M) f ≤ 1 / 4`
(strictly below the arbitrary-credal-set ceiling `8 / 27`). -/
theorem pure_event_gap_four_le_quarter (M : Set (Fin 4 → ℝ)) (hM : IsCredalSet M)
    (f : Fin 4 → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    naturalExtension M f - choquetIntegral (lowerProb M) f ≤ 1 / 4 := by
  sorry

/-- Four-state attainment (existence-only comparison): there exist a credal set `M` on `Fin 4`
and a unit gamble `f ∈ [0, 1]^4` attaining `naturalExtension M f - choquetIntegral (lowerProb M) f = 1 / 4`
(proved in the Solution using `conv {(1/2, 0, 0, 1/2), (0, 1/2, 1/2, 0)}` and `(0, 1/2, 1/2, 1)`). -/
theorem pure_event_gap_four_attained :
    ∃ (M : Set (Fin 4 → ℝ)) (f : Fin 4 → ℝ),
      IsCredalSet M ∧
      (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
      naturalExtension M f - choquetIntegral (lowerProb M) f = 1 / 4 := by
  sorry

/-- General Rational-Gamble Cyclic Replication Theorem (existence-only comparison): given any
credal set `M` on `Fin n` and rational gamble `f i = c i / d i ∈ [0, 1]` (`d i > 0`, `c i ≤ d i`),
there exist a credal set `M_lift` and unit-range gamble `f_lift` on `∑ i, d i` states satisfying
`choquetIntegral (lowerProb M_lift) f_lift = choquetIntegral (lowerProb M) f` and
`naturalExtension M_lift f_lift = lowerPrevision M f`. The compared type does not pin the lift;
the Solution supplies a uniform block lift (preserving level probabilities; `L = lcm d` cyclic events give the lower bound on `naturalExtension`). -/
theorem rational_cyclic_replication {n : ℕ} (M : Set (Fin n → ℝ)) (hM : IsCredalSet M)
    (c d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (hc : ∀ i, c i ≤ d i)
    (f : Fin n → ℝ) (hf : ∀ i, f i = (c i : ℝ) / (d i : ℝ)) :
    ∃ (M_lift : Set (Fin (∑ i, d i) → ℝ)) (f_lift : Fin (∑ i, d i) → ℝ),
      IsCredalSet M_lift ∧
      (∀ ω, 0 ≤ f_lift ω ∧ f_lift ω ≤ 1) ∧
      choquetIntegral (lowerProb M_lift) f_lift = choquetIntegral (lowerProb M) f ∧
      naturalExtension M_lift f_lift = lowerPrevision M f := by
  sorry

/-- Exact Pure-Event Family (existence-only comparison): for every `r ≥ 1`, on
`N_r = 2 + ∑ j ∈ Finset.Icc 1 r, (r + 1) ^ j` states, there exist a credal set `M` and unit-range
gamble `f` attaining `naturalExtension M f - choquetIntegral (lowerProb M) f = (r / (r + 1)) ^ (r + 1)`
(supplied in the Solution by applying `rational_cyclic_replication` to the `r`-extremal witness). -/
theorem pure_event_family_attains_exact {r : ℕ} (hr : 1 ≤ r) :
    ∃ (M : Set (Fin (2 + ∑ j ∈ Finset.Icc 1 r, (r + 1) ^ j) → ℝ))
      (f : Fin (2 + ∑ j ∈ Finset.Icc 1 r, (r + 1) ^ j) → ℝ),
      IsCredalSet M ∧
      (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
      naturalExtension M f - choquetIntegral (lowerProb M) f =
        ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1) := by
  sorry

/-- Asymptotic Pure-Event `1 / e` Limit: `(r / (r + 1)) ^ (r + 1) → exp (-1)` as `r → ∞`. -/
theorem pure_event_supremum_tendsto_inv_e :
    Filter.Tendsto (fun r : ℕ => ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1))
      Filter.atTop (nhds (Real.exp (-1))) := by
  sorry

/-- Global Pure-Event `1 / e` Supremum and Nonattainment: over all finite state spaces `Fin n`,
credal sets `M`, and unit-range gambles `f : Fin n → [0, 1]`, the set of pure-event gaps
`naturalExtension M f - choquetIntegral (lowerProb M) f` has least upper bound `Real.exp (-1)`
and does not attain `Real.exp (-1)`. -/
theorem pure_event_supremum_isLUB_and_unattained :
    let S : Set ℝ :=
      {d | ∃ (n : ℕ) (M : Set (Fin n → ℝ)) (f : Fin n → ℝ),
        IsCredalSet M ∧ (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
        d = naturalExtension M f - choquetIntegral (lowerProb M) f}
    IsLUB S (Real.exp (-1)) ∧ Real.exp (-1) ∉ S := by
  sorry

end CoherentPrevisionChoquetGap
