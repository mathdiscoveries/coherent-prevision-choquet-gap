/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import CoherentPrevisionChoquetGap.Attainment
public import CoherentPrevisionChoquetGap.SmallSpace
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational-Gamble Cyclic Replication and the Pure-Event `1 / e` Law

Proves the cyclic replication and pure-event `1 / e` results:
1. `rational_cyclic_replication` (existence-only comparison) takes a credal set `M` on
   `Fin n`, natural numbers `c i` and `d i` with `0 < d i` and `c i ≤ d i` at each state,
   and a real gamble `f i = c i / d i`. It proves the existence of a credal set
   `M_lift` and unit-range gamble `f_lift` on `∑ i, d i` states with
   `choquetIntegral (lowerProb M_lift) f_lift = choquetIntegral (lowerProb M) f` and
   `naturalExtension M_lift f_lift = lowerPrevision M f`. The proof constructs the uniform
   block-replicated lift: Choquet preservation follows directly because block replication
   preserves all upper-level event lower probabilities, while the lifted natural-extension
   equality combines `naturalExtension_le_lowerPrevision` (upper bound, via lifted prevision
   preservation) with `L = lcm_i d_i` balanced cyclic events (lower bound).
2. `pure_event_family_attains_exact` (existence-only comparison): specializes the replication
   construction to `extremalCredal r` and `extremalGamble r`, proving for every `r ≥ 1` the
   existence of a credal set and unit-range gamble on `N_r = 2 + ∑ j ∈ Icc 1 r, (r + 1)^j`
   states with exact pure-event gap `(r / (r + 1))^(r + 1)`.
3. `pure_event_supremum_tendsto_inv_e` and `pure_event_supremum_isLUB_and_unattained`: prove
   `(r / (r + 1))^(r + 1) → exp (-1)` as `r → ∞` and deduce that the global finite-space
   pure-event supremum over credal sets and unit-range gambles equals `exp (-1)` and is
   never attained.
-/

@[expose] public section

namespace CoherentPrevisionChoquetGap

/-! ### Cyclic residue-counting lemmas -/

lemma card_mod_add_lt {m c : ℕ} (hm : 0 < m) (hc : c ≤ m) (s : ℕ) :
    (Finset.univ.filter fun j : Fin m => (j.1 + s) % m < c).card = c := by
  let φ : Fin m → Fin m := fun j => ⟨(j.1 + s) % m, Nat.mod_lt _ hm⟩
  let ψ : Fin m → Fin m := fun k => ⟨(k.1 + (m - s % m)) % m, Nat.mod_lt _ hm⟩
  have hleft : ∀ j : Fin m, ψ (φ j) = j := by
    intro j
    apply Fin.ext
    dsimp only [φ, ψ]
    have hsm : s % m ≤ m := (Nat.mod_lt s hm).le
    have hdm : m * (s / m) + s % m = s := Nat.div_add_mod s m
    have hsum_eq : j.1 + s + (m - s % m) = j.1 + m * (s / m + 1) := by
      have : s + (m - s % m) = m * (s / m + 1) := by rw [mul_add, mul_one]; omega
      omega
    calc ((j.1 + s) % m + (m - s % m)) % m
        = (j.1 + s + (m - s % m)) % m := by rw [Nat.mod_add_mod]
      _ = (j.1 + m * (s / m + 1)) % m := by rw [hsum_eq]
      _ = j.1 % m := Nat.add_mul_mod_self_left j.1 m (s / m + 1)
      _ = j.1 := Nat.mod_eq_of_lt j.2
  have hright : ∀ k : Fin m, φ (ψ k) = k := by
    intro k
    apply Fin.ext
    dsimp only [φ, ψ]
    have hsm : s % m ≤ m := (Nat.mod_lt s hm).le
    have hdm : m * (s / m) + s % m = s := Nat.div_add_mod s m
    have hsum_eq : k.1 + (m - s % m) + s = k.1 + m * (s / m + 1) := by
      have : (m - s % m) + s = m * (s / m + 1) := by rw [mul_add, mul_one]; omega
      omega
    calc ((k.1 + (m - s % m)) % m + s) % m
        = (k.1 + (m - s % m) + s) % m := by rw [Nat.mod_add_mod]
      _ = (k.1 + m * (s / m + 1)) % m := by rw [hsum_eq]
      _ = k.1 % m := Nat.add_mul_mod_self_left k.1 m (s / m + 1)
      _ = k.1 := Nat.mod_eq_of_lt k.2
  have hbij :
      (Finset.univ.filter fun j : Fin m => (j.1 + s) % m < c).card =
        (Finset.univ : Finset (Fin c)).card := by
    refine Finset.card_bij (fun j hj => ⟨(j.1 + s) % m, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro j₁ _ j₂ _ heq
      have hφ : φ j₁ = φ j₂ := Fin.ext (congr_arg (Fin.val (n := c)) heq)
      have := congr_arg ψ hφ
      rwa [hleft, hleft] at this
    · intro k _
      let k' : Fin m := ⟨k.1, lt_of_lt_of_le k.2 hc⟩
      refine ⟨ψ k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hr : (φ (ψ k')).1 = k.1 := congr_arg Fin.val (hright k')
        change (φ (ψ k')).1 < c
        rw [hr]
        exact k.2
      · apply Fin.ext
        exact congr_arg (Fin.val (n := m)) (hright k')
  simpa using hbij

lemma card_mod_add_lt_mul {m c q : ℕ} (hm : 0 < m) (hc : c ≤ m) (j : ℕ) :
    (Finset.univ.filter fun s : Fin (q * m) => (j + s.1) % m < c).card = q * c := by
  let e : Fin q × Fin m ≃ Fin (q * m) := finProdFinEquiv
  have he_val : ∀ (a : Fin q) (b : Fin m), (e (a, b)).1 = m * a.1 + b.1 := by
    intro a b
    simp only [e, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
    ring
  have hbij :
      (Finset.univ.filter fun s : Fin (q * m) => (j + s.1) % m < c).card =
        ((Finset.univ : Finset (Fin q)) ×ˢ
          (Finset.univ.filter fun b : Fin m => (b.1 + j) % m < c)).card := by
    refine Finset.card_bij (fun s _ => e.symm s) ?_ ?_ ?_
    · intro s hs
      have hlt : (j + s.1) % m < c := (Finset.mem_filter.mp hs).2
      rw [Finset.mem_product]
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hse : e (e.symm s) = s := e.apply_symm_apply s
      have hsval : s.1 = m * (e.symm s).1.1 + (e.symm s).2.1 := by
        conv_lhs => rw [← hse]
        exact he_val (e.symm s).1 (e.symm s).2
      rw [hsval] at hlt
      have hmod : (j + (m * (e.symm s).1.1 + (e.symm s).2.1)) % m = ((e.symm s).2.1 + j) % m := by
        rw [show j + (m * (e.symm s).1.1 + (e.symm s).2.1) =
          ((e.symm s).2.1 + j) + m * (e.symm s).1.1 by ring, Nat.add_mul_mod_self_left]
      rwa [hmod] at hlt
    · intro s₁ _ s₂ _ h; exact e.symm.injective h
    · intro ab hab
      rw [Finset.mem_product] at hab
      have hlt : (ab.2.1 + j) % m < c := (Finset.mem_filter.mp hab.2).2
      refine ⟨e ab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply ab⟩
      rw [he_val]
      have hmod : (j + (m * ab.1.1 + ab.2.1)) % m = (ab.2.1 + j) % m := by
        rw [show j + (m * ab.1.1 + ab.2.1) = (ab.2.1 + j) + m * ab.1.1 by ring,
          Nat.add_mul_mod_self_left]
      rwa [hmod]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, card_mod_add_lt hm hc j]

/-! ### General Rational-Gamble Cyclic Replication Theorem -/

/-- General Rational-Gamble Cyclic Replication Theorem (existence-only comparison): given any
credal set `M` on `Fin n` and rational gamble `f i = c i / d i ∈ [0, 1]` (`d i > 0`, `c i ≤ d i`),
there exist a credal set `M_lift` and unit-range gamble `f_lift` on `∑ i, d i` states satisfying
`choquetIntegral (lowerProb M_lift) f_lift = choquetIntegral (lowerProb M) f` and
`naturalExtension M_lift f_lift = lowerPrevision M f`. The compared type does not pin the lift;
this proof constructs the uniform block-replicated lift (preserving upper-level event lower
probabilities for the Choquet equality, and pairing lifted prevision equality with `L = lcm d`
balanced cyclic events for the natural-extension equality). -/
theorem rational_cyclic_replication {n : ℕ} (M : Set (Fin n → ℝ)) (hM : IsCredalSet M)
    (c d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (hc : ∀ i, c i ≤ d i)
    (f : Fin n → ℝ) (hf : ∀ i, f i = (c i : ℝ) / (d i : ℝ)) :
    ∃ (M_lift : Set (Fin (∑ i, d i) → ℝ)) (f_lift : Fin (∑ i, d i) → ℝ),
      IsCredalSet M_lift ∧
      (∀ ω, 0 ≤ f_lift ω ∧ f_lift ω ≤ 1) ∧
      choquetIntegral (lowerProb M_lift) f_lift = choquetIntegral (lowerProb M) f ∧
      naturalExtension M_lift f_lift = lowerPrevision M f := by
  set N : ℕ := ∑ i : Fin n, d i
  let e : (i : Fin n) × Fin (d i) ≃ Fin N := finSigmaFinEquiv
  let liftL : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun p ω => p (e.symm ω).1 / (d (e.symm ω).1 : ℝ)
      map_add' := fun p q => by ext ω; simp [add_div]
      map_smul' := fun a p => by ext ω; simp [mul_div_assoc] }
  let M_lift : Set (Fin N → ℝ) := liftL '' M
  let f_lift : Fin N → ℝ := fun ω => f (e.symm ω).1
  -- Reusable block-summation identity
  have hsum_block : ∀ g : Fin n → ℝ,
      ∑ ω : Fin N, g (e.symm ω).1 / (d (e.symm ω).1 : ℝ) = ∑ i : Fin n, g i := by
    intro g
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdi_ne : (d i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd i).ne'
    exact mul_div_cancel₀ (g i) hdi_ne
  -- 1. `IsCredalSet M_lift`
  have hcont : Continuous liftL :=
    continuous_pi fun ω => (continuous_apply (e.symm ω).1).div_const _
  have hM_lift : IsCredalSet M_lift := by
    refine ⟨hM.1.image _, hM.2.1.image hcont, hM.2.2.1.linear_image liftL, ?_⟩
    rintro _ ⟨p, hpM, rfl⟩
    refine ⟨fun ω => div_nonneg ((hM.2.2.2 p hpM).1 _) (Nat.cast_nonneg _), ?_⟩
    exact (hsum_block p).trans (hM.2.2.2 p hpM).2
  -- 2. `f_lift ∈ [0, 1]^N`
  have hf_lift : ∀ ω : Fin N, 0 ≤ f_lift ω ∧ f_lift ω ≤ 1 := by
    intro ω
    dsimp only [f_lift]
    rw [hf]
    have hdi_pos : (0 : ℝ) < (d (e.symm ω).1 : ℝ) := Nat.cast_pos.mpr (hd _)
    exact ⟨div_nonneg (Nat.cast_nonneg _) hdi_pos.le,
      (div_le_one hdi_pos).mpr (Nat.cast_le.mpr (hc _))⟩
  -- 3. `choquetIntegral (lowerProb M_lift) f_lift = choquetIntegral (lowerProb M) f`
  have himg_eq : Finset.univ.image f_lift = Finset.univ.image f := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, f_lift]
    constructor
    · rintro ⟨ω, rfl⟩; exact ⟨(e.symm ω).1, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨e ⟨i, ⟨0, hd i⟩⟩, ?_⟩
      simp
  have hlevel_prob : ∀ v : ℝ,
      lowerProb M_lift (Finset.univ.filter fun ω => v ≤ f_lift ω) =
        lowerProb M (Finset.univ.filter fun i => v ≤ f i) := by
    intro v
    unfold lowerProb
    congr 1
    ext y
    simp only [M_lift, Set.mem_image, exists_exists_and_eq_and]
    have hsum_eq : ∀ p : Fin n → ℝ,
        ∑ ω ∈ Finset.univ.filter (fun ω => v ≤ f_lift ω), liftL p ω =
          ∑ i ∈ Finset.univ.filter (fun i => v ≤ f i), p i := by
      intro p
      rw [Finset.sum_filter, Finset.sum_filter]
      have h1 : ∀ ω : Fin N,
          (if v ≤ f_lift ω then liftL p ω else 0) =
            (if v ≤ f (e.symm ω).1 then p (e.symm ω).1 else 0) / (d (e.symm ω).1 : ℝ) := by
        intro ω; dsimp only [liftL, f_lift, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> simp
      simp only [h1]
      exact hsum_block (fun i => if v ≤ f i then p i else 0)
    simp only [hsum_eq]
  have hchoq_eq : choquetIntegral (lowerProb M_lift) f_lift = choquetIntegral (lowerProb M) f := by
    unfold choquetIntegral
    rw [himg_eq]
    generalize (Finset.univ.image f).sort (· ≤ ·) = l
    cases l with
    | nil => rfl
    | cons v₀ vs =>
      simp only [lowerProb_univ hM_lift, lowerProb_univ hM]
      congr 1
      congr 1
      exact list_zipWith_congr (fun a b => by rw [hlevel_prob b]) _ _
  -- 4. `lowerPrevision M_lift f_lift = lowerPrevision M f`
  have hlp_eq : lowerPrevision M_lift f_lift = lowerPrevision M f := by
    unfold lowerPrevision
    congr 1
    ext y
    simp only [M_lift, Set.mem_image, exists_exists_and_eq_and]
    have hsum_eq : ∀ p : Fin n → ℝ, ∑ ω : Fin N, liftL p ω * f_lift ω = ∑ i : Fin n, p i * f i := by
      intro p
      have h1 : ∀ ω : Fin N,
          liftL p ω * f_lift ω = (p (e.symm ω).1 * f (e.symm ω).1) / (d (e.symm ω).1 : ℝ) := by
        intro ω; dsimp only [liftL, f_lift, LinearMap.coe_mk, AddHom.coe_mk]; ring
      simp only [h1]
      exact hsum_block (fun i => p i * f i)
    simp only [hsum_eq]
  -- 5. `naturalExtension M_lift f_lift = lowerPrevision M f` via `L = lcm d` cyclic events
  have hnat_le : naturalExtension M_lift f_lift ≤ lowerPrevision M f := by
    rw [← hlp_eq]
    exact naturalExtension_le_lowerPrevision M_lift hM_lift f_lift hf_lift
  set L : ℕ := Finset.univ.lcm d
  have hL_pos : 0 < L := by
    refine Nat.pos_of_ne_zero ?_
    intro h0
    have hmem := Finset.lcm_eq_zero_iff.mp h0
    rcases hmem with ⟨i, _, hi⟩
    exact (hd i).ne' hi
  have hL_dvd : ∀ i : Fin n, d i ∣ L := fun i => Finset.dvd_lcm (Finset.mem_univ i)
  let B : Fin L → Finset (Fin N) := fun s =>
    Finset.univ.filter fun ω : Fin N => ((e.symm ω).2.1 + s.1) % d (e.symm ω).1 < c (e.symm ω).1
  -- Every lifted law `liftL p` assigns `B s` probability exactly `∑ i, p i * f i`
  have hBs_prob : ∀ (s : Fin L) (p : Fin n → ℝ),
      ∑ ω ∈ B s, liftL p ω = ∑ i : Fin n, p i * f i := by
    intro s p
    rw [Finset.sum_filter, ← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner :
        ∑ j : Fin (d i),
          (if (j.1 + s.1) % d i < c i then liftL p (e ⟨i, j⟩) else 0) =
        ((Finset.univ.filter fun j : Fin (d i) => (j.1 + s.1) % d i < c i).card : ℝ) *
          (p i / (d i : ℝ)) := by
      rw [← Finset.sum_filter]
      have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin (d i) => (j.1 + s.1) % d i < c i),
          liftL p (e ⟨i, j⟩) = p i / (d i : ℝ) := by
        intro j _; simp [liftL]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hsymm : ∀ x : Fin (d i), (e.symm (e ⟨i, x⟩)).2.1 = x.1 := fun x => by
      rw [e.symm_apply_apply]
    simp_rw [hsymm]
    rw [hinner, card_mod_add_lt (hd i) (hc i) s.1, hf i]
    ring
  have hBs_lower : ∀ s : Fin L, lowerProb M_lift (B s) = lowerPrevision M f := by
    intro s
    unfold lowerProb lowerPrevision
    congr 1
    ext y
    simp only [M_lift, Set.mem_image, exists_exists_and_eq_and, hBs_prob]
  -- Coordinatewise balance: `∑ s : Fin L, 1_{ω ∈ B s} = L * f_lift ω`
  have hbalance : ∀ ω : Fin N,
      ∑ s : Fin L, (if ω ∈ B s then (1 : ℝ) else 0) = (L : ℝ) * f_lift ω := by
    intro ω
    set i : Fin n := (e.symm ω).1
    set j : Fin (d i) := (e.symm ω).2
    obtain ⟨q, hqL⟩ := hL_dvd i
    have hL_eq : L = q * d i := by rw [hqL, mul_comm]
    have hcount :
        (Finset.univ.filter fun s : Fin L => ω ∈ B s).card = q * c i := by
      have hcast :
          (Finset.univ.filter fun s : Fin L => ω ∈ B s).card =
            (Finset.univ.filter fun s : Fin (q * d i) => (j.1 + s.1) % d i < c i).card := by
        refine Finset.card_bij (fun s _ => ⟨s.1, by omega⟩) ?_ ?_ ?_
        · intro s hs
          have hmem := (Finset.mem_filter.mp hs).2
          simpa [B, i, j] using hmem
        · intro s₁ _ s₂ _ h; exact Fin.ext (congr_arg (Fin.val (n := q * d i)) h)
        · intro s hs
          refine ⟨⟨s.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
          have hmem := (Finset.mem_filter.mp hs).2
          simpa [B, i, j] using hmem
      rw [hcast]
      exact card_mod_add_lt_mul (hd i) (hc i) j.1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcount]
    have hdi_ne : (d i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd i).ne'
    dsimp only [f_lift]
    change ((q * c i : ℕ) : ℝ) = (L : ℝ) * f i
    rw [hL_eq, hf i]
    push_cast
    field_simp [hdi_ne]
  -- Lower bound `lowerPrevision M f ≤ naturalExtension M_lift f_lift`
  have hnat_ge : lowerPrevision M f ≤ naturalExtension M_lift f_lift := by
    refine le_naturalExtension hM_lift f_lift fun q hq => ?_
    have hL_pos_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    suffices hmul : (L : ℝ) * lowerPrevision M f ≤ (L : ℝ) * ∑ ω : Fin N, q ω * f_lift ω by
      exact le_of_mul_le_mul_left hmul hL_pos_real
    calc (L : ℝ) * lowerPrevision M f
        = ∑ s : Fin L, lowerPrevision M f := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ s : Fin L, lowerProb M_lift (B s) := by simp_rw [hBs_lower]
      _ ≤ ∑ s : Fin L, ∑ ω ∈ B s, q ω := Finset.sum_le_sum fun s _ => hq.2 (B s)
      _ = ∑ s : Fin L, ∑ ω : Fin N, (if ω ∈ B s then q ω else 0) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ ω : Fin N, ∑ s : Fin L, (if ω ∈ B s then q ω else 0) := Finset.sum_comm
      _ = ∑ ω : Fin N, q ω * ∑ s : Fin L, (if ω ∈ B s then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            split_ifs <;> ring
      _ = ∑ ω : Fin N, q ω * ((L : ℝ) * f_lift ω) := by simp_rw [hbalance]
      _ = (L : ℝ) * ∑ ω : Fin N, q ω * f_lift ω := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => by ring
  exact ⟨M_lift, f_lift, hM_lift, hf_lift, hchoq_eq, le_antisymm hnat_le hnat_ge⟩

/-! ### Exact Pure-Event Family and `1 / e` Supremum Limit -/

/-- Exact Pure-Event Family (existence-only comparison): for every `r ≥ 1`, on
`N_r = 2 + ∑ j ∈ Finset.Icc 1 r, (r + 1) ^ j` states, there exist a credal set `M` and unit-range
gamble `f` attaining `naturalExtension M f - choquetIntegral (lowerProb M) f = (r / (r + 1)) ^ (r + 1)`
(proved here by applying `rational_cyclic_replication` to `extremalCredal r` and `extremalGamble r`). -/
theorem pure_event_family_attains_exact {r : ℕ} (hr : 1 ≤ r) :
    ∃ (M : Set (Fin (2 + ∑ j ∈ Finset.Icc 1 r, (r + 1) ^ j) → ℝ))
      (f : Fin (2 + ∑ j ∈ Finset.Icc 1 r, (r + 1) ^ j) → ℝ),
      IsCredalSet M ∧
      (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
      naturalExtension M f - choquetIntegral (lowerProb M) f =
        ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1) := by
  let d : Fin (r + 2) → ℕ := fun i =>
    if i.1 = 0 then 1
    else if i.1 ≤ r then (r + 1) ^ i.1
    else 1
  let c : Fin (r + 2) → ℕ := fun i =>
    if i.1 = 0 then 0
    else if i.1 ≤ r then (r + 1) ^ i.1 - r ^ i.1
    else 1
  have hd : ∀ i : Fin (r + 2), 0 < d i := by
    intro i; dsimp only [d]; split_ifs <;> positivity
  have hc : ∀ i : Fin (r + 2), c i ≤ d i := by
    intro i; dsimp only [c, d]; split_ifs <;> omega
  have hf : ∀ i : Fin (r + 2), extremalGamble r i = (c i : ℝ) / (d i : ℝ) := by
    intro i
    dsimp only [extremalGamble, extremalRatio, c, d]
    by_cases h0 : i.1 = 0
    · simp [h0]
    · by_cases hle : i.1 ≤ r
      · simp only [h0, ↓reduceIte, hle]
        have hpow_le : r ^ i.1 ≤ (r + 1) ^ i.1 := Nat.pow_le_pow_left (by omega) i.1
        rw [Nat.cast_sub hpow_le, div_pow]
        push_cast
        have hne : ((r : ℝ) + 1) ^ i.1 ≠ 0 := by positivity
        field_simp [hne]
      · simp [h0, hle]
  have hN : ∑ i : Fin (r + 2), d i = 2 + ∑ j ∈ Finset.Icc 1 r, (r + 1) ^ j := by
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
    have hd0 : d 0 = 1 := by simp [d]
    have hdT : d (Fin.last (r + 1)) = 1 := by simp [d]
    have hmid :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 2) => 1 ≤ i.1 ∧ i.1 ≤ r), d i =
          ∑ j ∈ Finset.Icc 1 r, (r + 1) ^ j := by
      refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj
        have ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩, rfl⟩
      · intro i hi
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        have hne0 : i ≠ 0 := fun h => by subst h; simp at h1
        simp [d, hne0, h2]
    rw [hd0, hdT, hmid]
    omega
  rw [← hN]
  obtain ⟨M_lift, f_lift, hMl, hfl, hchoq, hnat⟩ :=
    rational_cyclic_replication (extremalCredal r) (isCredalSet_extremalCredal hr)
      c d hd hc (extremalGamble r) hf
  refine ⟨M_lift, f_lift, hMl, hfl, ?_⟩
  rw [hnat, hchoq]
  exact (extremal_exact_identities hr).1

/-- Asymptotic Pure-Event `1 / e` Limit: `(r / (r + 1)) ^ (r + 1) → exp (-1)` as `r → ∞`. -/
theorem pure_event_supremum_tendsto_inv_e :
    Filter.Tendsto (fun r : ℕ => ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1))
      Filter.atTop (nhds (Real.exp (-1))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (-1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  refine h.congr fun r => ?_
  dsimp only [Function.comp]
  push_cast
  congr 1
  have hne : (r : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]
  ring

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
  dsimp only
  set S : Set ℝ :=
    {d | ∃ (n : ℕ) (M : Set (Fin n → ℝ)) (f : Fin n → ℝ),
      IsCredalSet M ∧ (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
      d = naturalExtension M f - choquetIntegral (lowerProb M) f}
  have h_lt : ∀ d ∈ S, d < Real.exp (-1) := by
    rintro d ⟨n, M, f, hM, hf, rfl⟩
    by_cases hn : n ≤ 3
    · rw [pure_event_gap_le_three_eq_zero hn M hM f hf]
      exact Real.exp_pos (-1)
    · have hn2 : 2 ≤ n := by omega
      have hne := naturalExtension_le_lowerPrevision M hM f hf
      have hcap := credal_choquet_gap_le_exact hn2 M hM f hf
      linarith [hcap.1, hcap.2]
  refine ⟨⟨fun d hd => le_of_lt (h_lt d hd), fun b hb => ?_⟩,
    fun hmem => lt_irrefl _ (h_lt _ hmem)⟩
  refine le_of_tendsto pure_event_supremum_tendsto_inv_e ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with r hr
  obtain ⟨M, f, hM, hf, hgap⟩ := pure_event_family_attains_exact hr
  exact hb ⟨2 + ∑ j ∈ Finset.Icc 1 r, (r + 1) ^ j, M, f, hM, hf, hgap.symm⟩

end CoherentPrevisionChoquetGap
