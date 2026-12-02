/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxReconstruction

/-!
# Bridge choices and the signed weight law

Labels reconstruct from their increments along addresses. A finite equivalence with
uniform choices above each shape transfers the corresponding weighted law.
-/

noncomputable section
namespace BGW.RandomMaps

open BGW.PlaneTree
open scoped BigOperators ENNReal NNReal LabelBridge

private theorem labelOfChoices_labelBridgeAt (L : WellLabelledPlaneTree) (u : L.tree.Vertex) :
    labelOfChoices (labelBridgeAt L) u = L.label u := by
  obtain ⟨a, ha⟩ := u
  induction a using List.reverseRecOn with
  | nil => rw [labelOfChoices_root, L.label_root]
  | append_singleton a i ih =>
    let u : L.tree.Vertex := ⟨a, ha.prefix⟩
    let j : Fin (outdegree u) := ⟨i, (isVertex_append_singleton_iff (fringe_subtree u) i).mp ha⟩
    change labelOfChoices (labelBridgeAt L) (childVertex u j) = L.label (childVertex u j)
    let v : InternalVertex L.tree := ⟨u, j.pos⟩
    rw [labelOfChoices_child, ih u.2]
    have he := (labelBridgeAt_value L v).2 j
    change L.label u + (labelBridgeAt L v).value j.succ = L.label (childVertex u j)
    rw [he]
    change L.label u + (L.label (childVertex u j) - L.label u) = _
    omega

private theorem card_BridgeChoices_product (t : PlaneTree) :
    (Nat.card (BridgeChoices t) : ℝ≥0) =
      ∏ u : t.Vertex, (Nat.card (LabelBridge (outdegree u)) : ℝ≥0) := by
  classical
  rw [Nat.card_pi, Nat.cast_prod]
  let a (u : t.Vertex) := (Nat.card (LabelBridge (outdegree u)) : ℝ≥0)
  change (∏ u : InternalVertex t, a u.1) = ∏ u : t.Vertex, a u
  calc
    _ = ∏ u ∈ Finset.univ.filter ((0 < ·) ∘ outdegree), a u := by
      symm
      exact Finset.prod_subtype _ (fun _ => by simp) _
    _ = _ := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro u _
      by_cases h : 0 < outdegree u
      · simp [h]
      · have hz : outdegree u = 0 := by omega
        simp only [Function.comp_apply, a, hz, card_labelBridge_zero, Nat.cast_one, ite_self]

private def labelledOfBridges {t : PlaneTree} (b : BridgeChoices t) : WellLabelledPlaneTree where
  tree := t
  label := labelOfChoices b
  label_root := labelOfChoices_root b
  label_first := labelOfChoices_first b
  label_step := labelOfChoices_step b
  label_last := labelOfChoices_last b

private theorem labelBridgeAt_labelledOfBridges {t : PlaneTree} (b : BridgeChoices t) :
    labelBridgeAt (labelledOfBridges b) = b := by
  funext u
  change InternalVertex t at u
  apply labelBridge_ext_values
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (labelBridgeAt_value (labelledOfBridges b) u).1.trans (b u).start.symm
  · rw [(labelBridgeAt_value (labelledOfBridges b) u).2 i]
    change labelOfChoices b (childVertex u.1 i) - labelOfChoices b u.1 = _
    exact sub_eq_iff_eq_add.mpr ((labelOfChoices_child (t := t) b u.1 i).trans (add_comm _ _))

private def bridgeSignEquiv (n K : ℕ) :
    (Σ s : {t : PlaneTree // t.size = n ∧ t.degreeCount 0 = K}, BridgeChoices s.1 × Bool) ≃
      OrientedLabelledMobileCell n K where
  toFun x := (⟨labelledOfBridges x.2.1, x.1.2⟩, x.2.2)
  invFun x := ⟨⟨x.1.1.tree, x.1.2⟩, labelBridgeAt x.1.1, x.2⟩
  left_inv := by
    rintro ⟨s, b, ε⟩
    change (⟨s, labelBridgeAt (labelledOfBridges b), ε⟩ :
      Σ s : {t : PlaneTree // t.size = n ∧ t.degreeCount 0 = K}, BridgeChoices s.1 × Bool) = _
    rw [labelBridgeAt_labelledOfBridges]
  right_inv := by
    rintro ⟨⟨L, hL⟩, ε⟩
    have he : labelledOfBridges (labelBridgeAt L) = L := by
      apply wellLabelled_ext_address (L := labelledOfBridges (labelBridgeAt L)) (M := L) rfl
      intro a _ hb
      exact labelOfChoices_labelBridgeAt L ⟨a, hb⟩
    exact Prod.ext (Subtype.ext he) rfl

/-- Under the signed-choice atom identity, total target mass is twice total source mass. -/
theorem sum_signed_choices {S X : Type*} {B : S → Type*}
    [Fintype S] [Fintype X] [∀ s, Fintype (B s)] [∀ s, Nonempty (B s)]
    (e : (Σ s, B s × Bool) ≃ X) (W : S → ℝ≥0) (V : X → ℝ≥0)
    (h : ∀ a, W a.1 = V (e a) * Nat.card (B a.1)) :
    ∑ x, V x = 2 * ∑ s, W s := by
  have hv (s : S) (b : B s) (ε : Bool) : V (e ⟨s, b, ε⟩) = W s / Nat.card (B s) := by
    apply (eq_div_iff (by exact_mod_cast (Nat.card_pos (α := B s)).ne')).mpr
    exact (h ⟨s, b, ε⟩).symm
  rw [← Equiv.sum_comp e V, Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type]
  simp only [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  have hB : (Nat.card (B s) : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := B s)).ne'
  rw [mul_left_comm, mul_div_cancel₀ _ hB, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Nat.cast_ofNat]

private theorem uniform_signed_choices_law {S X : Type*} {B : S → Type*}
    [Fintype S] [Fintype X] [∀ s, Fintype (B s)] [∀ s, Nonempty (B s)]
    (e : (Σ s, B s × Bool) ≃ X) (W : S → ℝ≥0) (V : X → ℝ≥0)
    (hW : 0 < ∑ s, W s) (hV : 0 < ∑ x, V x)
    (h : ∀ a, W a.1 = V (e a) * Nat.card (B a.1)) :
    (BGW.Probability.weightedFinitePMFNNReal W hW).bind (fun s =>
      (uniformFinitePMF (B s)).bind fun b =>
        (uniformFinitePMF Bool).map fun ε => e ⟨s, b, ε⟩) =
      BGW.Probability.weightedFinitePMFNNReal V hV := by
  classical
  let μ := BGW.Probability.weightedFinitePMFNNReal W hW
  let ν (s : S) := uniformFinitePMF (B s)
  let ρ := uniformFinitePMF Bool
  have hv (s : S) (b : B s) (ε : Bool) : V (e ⟨s, b, ε⟩) = W s / Nat.card (B s) := by
    apply (eq_div_iff (by exact_mod_cast (Nat.card_pos (α := B s)).ne')).mpr
    exact (h ⟨s, b, ε⟩).symm
  have hsum := sum_signed_choices e W V h
  ext y
  obtain ⟨a, rfl⟩ := e.surjective y
  change μ.bind (fun s => (ν s).bind fun b => ρ.map fun ε => e ⟨s, b, ε⟩) (e a) = _
  calc
    _ = ∑' x : Σ s, B s × Bool, if e a = e x then μ x.1 * ν x.1 x.2.1 * ρ x.2.2 else 0 := by
      simp only [PMF.bind_apply, PMF.map_apply, ENNReal.tsum_sigma', ENNReal.tsum_prod']
      simp_rw [← ENNReal.tsum_mul_left, mul_ite, mul_zero, mul_assoc]
    _ = μ a.1 * ν a.1 a.2.1 * ρ a.2.2 := by
      rw [tsum_eq_single a (fun x hx => ite_eq_right (fun h => hx (e.injective h.symm))),
        ite_eq_left rfl]
    _ = _ := by
      dsimp only [μ, ν, ρ]
      rw [uniformFinitePMF_apply, uniformFinitePMF_apply, Nat.card_eq_fintype_card (α := Bool),
        Fintype.card_bool]
      unfold BGW.Probability.weightedFinitePMFNNReal
      rw [BGW.Probability.weightedFinitePMF_apply, BGW.Probability.weightedFinitePMF_apply,
        ← ENNReal.ofNNReal_finsetSum, ← ENNReal.ofNNReal_finsetSum, hsum, h a,
        ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat]
      have hB : (Nat.card (B a.1) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := B a.1)).ne'
      simp only [ENNReal.coe_natCast, ENNReal.div_eq_inv_mul]
      rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp))]
      calc
        _ = (↑(∑ s, W s))⁻¹ * ↑(V (e a)) *
            ((Nat.card (B a.1) : ℝ≥0∞) * (Nat.card (B a.1) : ℝ≥0∞)⁻¹) *
              (2 : ℝ≥0∞)⁻¹ := by
          ac_rfl
        _ = _ := by
          rw [ENNReal.mul_inv_cancel hB (by simp), mul_one]
          ac_rfl

end BGW.RandomMaps
