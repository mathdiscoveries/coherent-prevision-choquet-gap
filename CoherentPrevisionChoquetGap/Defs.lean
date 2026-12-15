/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Core Definitions (`CoherentPrevisionChoquetGap.Defs`)

Finite-space probability distributions, nonempty compact convex credal sets, coherent lower
probabilities, event cores, coherent lower previsions, natural extensions from events,
Choquet integrals, total-variation distance, and directed total-variation Hausdorff distance
from the event core to the credal set.

Definitions in this file match `Challenge.lean` verbatim.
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

end CoherentPrevisionChoquetGap
