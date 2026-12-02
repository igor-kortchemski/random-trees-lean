/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.JansonStefansson
public import BGW.Tree.SimplyGenerated

/-!
# Geometric reduction through the Janson–Stefánsson collapse

Alternating weights with a geometric even-degree factor are transported without a constant by
the direct Janson–Stefánsson collapse. The resulting identities hold for individual trees, for
fixed-size normalizers and laws, and for the unrestricted extended-real weight sums.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace BGW.Multitype.TwoType

/-- Alternating weights whose even component has geometric degree factor `a * b^k` and whose odd
component is arbitrary. -/
def geometricWeights (a b : ℝ≥0) (μ : ℕ → ℝ≥0) : VertexType → ℕ → ℝ≥0
  | .even, k => a * b ^ k
  | .odd, k => μ k

/-- The reduced one-type offspring weights: output leaves have weight `a`, and an output vertex
with `k+1` children has weight `b * μ k`. -/
def jsReducedOffspring (a b : ℝ≥0) (μ : ℕ → ℝ≥0) : ℕ → ℝ≥0
  | 0 => a
  | k + 1 => b * μ k

private theorem coe_listProd (l : List ℝ≥0) :
    (l.prod : ℝ≥0∞) = (l.map ENNReal.ofNNRealHom).prod :=
  map_list_prod ENNReal.ofNNRealHom l

private theorem weight_appendLastChild_jsCollapseOdd (a b : ℝ≥0) (μ : ℕ → ℝ≥0)
    (s u : BGW.PlaneTree)
    (h : ∀ x ∈ s.children,
      ((parityWeights (geometricWeights a b μ .even) (geometricWeights a b μ .odd) x).1 :
        ℝ≥0∞) =
        BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞))
          (jsCollapseEven x)) :
    BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞))
        (appendLastChild (jsCollapseOdd s) u) =
      (b * (parityWeights (geometricWeights a b μ .even)
        (geometricWeights a b μ .odd) s).2 : ℝ≥0) *
        BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) u := by
  rw [← BGW.PlaneTree.node_children s, jsCollapseOdd_node, appendLastChild,
    BGW.PlaneTree.weight_node, parityWeights_odd_node]
  have hmap : (s.children.map fun x =>
      BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞))
        (jsCollapseEven x)) =
      s.children.map fun x =>
        ((parityWeights (geometricWeights a b μ .even) (geometricWeights a b μ .odd) x).1 :
          ℝ≥0∞) := List.map_congr_left fun x hx => (h x hx).symm
  simp only [BGW.PlaneTree.children_node, List.length_append, List.length_map,
    List.length_singleton, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, List.map_map, Function.comp_def, jsReducedOffspring,
    geometricWeights] at hmap ⊢
  rw [hmap]
  simp only [ENNReal.coe_mul, coe_listProd, List.map_map, Function.comp_def]
  ac_rfl

private theorem weight_jsChain_map_jsCollapseOdd (a b : ℝ≥0) (μ : ℕ → ℝ≥0)
    (ts : List BGW.PlaneTree)
    (h : ∀ s ∈ ts,
      ((parityWeights (geometricWeights a b μ .even) (geometricWeights a b μ .odd) s).1 :
        ℝ≥0∞) =
        BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞))
          (jsCollapseEven s))
    (hc : ∀ s ∈ ts, ∀ x ∈ s.children,
      ((parityWeights (geometricWeights a b μ .even) (geometricWeights a b μ .odd) x).1 :
        ℝ≥0∞) =
        BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞))
          (jsCollapseEven x)) :
    BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞))
        (jsChain (ts.map jsCollapseOdd)) =
      (a * b ^ ts.length *
        (ts.map fun s => (parityWeights (geometricWeights a b μ .even)
          (geometricWeights a b μ .odd) s).2).prod : ℝ≥0) := by
  induction ts with
  | nil => simp [jsChain, jsReducedOffspring]
  | cons s ts ih =>
    rw [List.map_cons, jsChain,
      weight_appendLastChild_jsCollapseOdd a b μ s _ (hc s (by simp))]
    rw [ih (fun t ht => h t (by simp [ht])) (fun t ht => hc t (by simp [ht]))]
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ, ENNReal.coe_mul,
      ENNReal.coe_pow, coe_listProd, List.map_map, Function.comp_def]
    ac_rfl

private theorem coe_parityWeights_geometric_jsCollapseEven_with_children
    (a b : ℝ≥0) (μ : ℕ → ℝ≥0) (t : BGW.PlaneTree) :
    ((parityWeights (geometricWeights a b μ .even) (geometricWeights a b μ .odd) t).1 :
      ℝ≥0∞) =
      BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞))
        (jsCollapseEven t) ∧
    ∀ s ∈ t.children,
      ((parityWeights (geometricWeights a b μ .even) (geometricWeights a b μ .odd) s).1 :
        ℝ≥0∞) =
        BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞))
          (jsCollapseEven s) := by
  induction t with
  | node ts ih =>
    constructor
    · rw [jsCollapseEven_node, parityWeights_even_node]
      simpa only [geometricWeights] using
        (weight_jsChain_map_jsCollapseOdd a b μ ts
          (fun s hs => (ih s (by simpa using hs)).1)
          (fun s hs => (ih s (by simpa using hs)).2)).symm
    · intro s hs
      exact (ih s (by simpa using hs)).1

/-- Constant-free transport of an even-rooted alternating weight under the direct JS collapse.
Only the even-root convention is asserted. -/
theorem coe_twoTypeWeight_geometric_jsCollapseEven (a b : ℝ≥0) (μ : ℕ → ℝ≥0)
    (t : BGW.PlaneTree) :
    (twoTypeWeight (geometricWeights a b μ) ⟨t, .even⟩ : ℝ≥0∞) =
      BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞))
        (jsCollapseEven t) := by
  exact (coe_parityWeights_geometric_jsCollapseEven_with_children a b μ t).1

/-- Constant-free inverse weight identity under the explicit JS expansion. This is the source's
product over leaves and nonleaves, with no additional normalizing factor. -/
theorem coe_twoTypeWeight_geometric_jsExpandEven (a b : ℝ≥0) (μ : ℕ → ℝ≥0)
    (t : BGW.PlaneTree) :
    (twoTypeWeight (geometricWeights a b μ) ⟨jsExpandEven t, .even⟩ : ℝ≥0∞) =
      BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t := by
  simpa only [jsCollapseEven_jsExpandEven] using
    coe_twoTypeWeight_geometric_jsCollapseEven a b μ (jsExpandEven t)

/-- Exact equality of fixed-size total weights under the JS size-cell equivalence. The right side
is a finite part of the reduced one-type weight sum, not a total probability equal to one. -/
theorem sum_twoTypeWeight_geometric_sizeCell (a b : ℝ≥0) (μ : ℕ → ℝ≥0) (n : ℕ) :
    (∑ t : SizeCell .even n, (twoTypeWeight (geometricWeights a b μ) t : ℝ≥0∞)) =
      ∑ t : {t : BGW.PlaneTree // t.size = n},
        BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1 := by
  classical
  calc
    (∑ t : SizeCell .even n, (twoTypeWeight (geometricWeights a b μ) t : ℝ≥0∞)) =
        ∑ t : SizeCell .even n,
          BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞))
            (jsCollapseEven t.1.tree) := by
      apply Finset.sum_congr rfl
      intro t _
      have ht : (t : TwoTypeTree) = ⟨t.1.tree, .even⟩ := by
        apply TwoTypeTree.ext
        · rfl
        · exact t.2.1
      rw [ht]
      exact coe_twoTypeWeight_geometric_jsCollapseEven a b μ t.1.tree
    _ = ∑ t : SizeCell .even n,
          BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞))
            (jsCollapseSizeEquiv n t).1 := by simp
    _ = _ := Equiv.sum_comp (jsCollapseSizeEquiv n)
      (fun t : {t : BGW.PlaneTree // t.size = n} =>
        BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1)

/-- At each fixed size, the NNReal two-type normalizer is positive exactly when the corresponding
extended-real one-type normalizer is nonzero. Both sides are finite sums over a finite size cell,
so the extended-real normalizer is automatically finite, and `≠ 0` is equivalent to `0 <`. This
supplies normalization in both directions. For `n = 0` both cells are empty and both sides are
false. -/
theorem sum_weight_jsReducedOffspring_pos_iff (a b : ℝ≥0) (μ : ℕ → ℝ≥0) (n : ℕ) :
    0 < ∑ t : SizeCell .even n, twoTypeWeight (geometricWeights a b μ) t ↔
      ∑ t : {t : BGW.PlaneTree // t.size = n},
        BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1 ≠ 0 := by
  rw [← sum_twoTypeWeight_geometric_sizeCell, ← ENNReal.ofNNReal_finsetSum]
  constructor
  · intro h
    exact_mod_cast h.ne'
  · intro h
    have hc : (0 : ℝ≥0∞) <
        (↑(∑ t : SizeCell .even n, twoTypeWeight (geometricWeights a b μ) t) : ℝ≥0∞) :=
      (pos_iff_ne_zero).2 h
    exact_mod_cast hc

/-- The size-conditioned two-type law transports constantly and exactly to the reduced simply
generated law. Both normalizer hypotheses are explicit; neither is manufactured when it fails. -/
theorem map_sizePMF_geometric_jsCollapse (a b : ℝ≥0) (μ : ℕ → ℝ≥0) (n : ℕ)
    (h : 0 < ∑ t : SizeCell .even n, twoTypeWeight (geometricWeights a b μ) t)
    (h' : ∑ t : {t : BGW.PlaneTree // t.size = n},
      BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1 ≠ 0) :
    (sizePMF (geometricWeights a b μ) .even n h).map (jsCollapseSizeEquiv n) =
      BGW.PlaneTree.simplyGeneratedPMF (jsReducedOffspring a b μ) n h' := by
  classical
  have hV : ∀ t : SizeCell .even n,
      BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞))
          (jsCollapseSizeEquiv n t).1 =
        (twoTypeWeight (geometricWeights a b μ) t : ℝ≥0∞) := by
    intro t
    have ht : (t : TwoTypeTree) = ⟨t.1.tree, .even⟩ := by
      apply TwoTypeTree.ext
      · rfl
      · exact t.2.1
    rw [ht]
    exact (coe_twoTypeWeight_geometric_jsCollapseEven a b μ t.1.tree).symm
  have h0 : (∑ t : SizeCell .even n,
      (twoTypeWeight (geometricWeights a b μ) t : ℝ≥0∞)) ≠ 0 := by
    rw [← ENNReal.ofNNReal_finsetSum]
    exact_mod_cast h.ne'
  have htop : (∑ t : SizeCell .even n,
      (twoTypeWeight (geometricWeights a b μ) t : ℝ≥0∞)) ≠ ∞ := by
    rw [← ENNReal.ofNNReal_finsetSum]
    exact ENNReal.coe_ne_top
  exact (BGW.Probability.map_weightedFinitePMF (jsCollapseSizeEquiv n)
    (fun t => (twoTypeWeight (geometricWeights a b μ) t : ℝ≥0∞))
    (fun t => BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1)
    hV h0 htop h'
    (BGW.PlaneTree.sum_weight_coe_ne_top (jsReducedOffspring a b μ) n)).2

/-- Reverse transport of the reduced simply generated law through the inverse size-cell JS map,
again with exact size preservation, both normalizers and no multiplicative constant. -/
theorem map_simplyGeneratedPMF_jsCollapse_symm (a b : ℝ≥0) (μ : ℕ → ℝ≥0) (n : ℕ)
    (h : 0 < ∑ t : SizeCell .even n, twoTypeWeight (geometricWeights a b μ) t)
    (h' : ∑ t : {t : BGW.PlaneTree // t.size = n},
      BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1 ≠ 0) :
    (BGW.PlaneTree.simplyGeneratedPMF (jsReducedOffspring a b μ) n h').map
        (jsCollapseSizeEquiv n).symm =
      sizePMF (geometricWeights a b μ) .even n h := by
  classical
  have hV : ∀ t : {t : BGW.PlaneTree // t.size = n},
      (twoTypeWeight (geometricWeights a b μ) ((jsCollapseSizeEquiv n).symm t) : ℝ≥0∞) =
        BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1 := by
    intro t
    exact coe_twoTypeWeight_geometric_jsExpandEven a b μ t.1
  have h0 : (∑ t : SizeCell .even n,
      (twoTypeWeight (geometricWeights a b μ) t : ℝ≥0∞)) ≠ 0 := by
    rw [← ENNReal.ofNNReal_finsetSum]
    exact_mod_cast h.ne'
  have htop : (∑ t : SizeCell .even n,
      (twoTypeWeight (geometricWeights a b μ) t : ℝ≥0∞)) ≠ ∞ := by
    rw [← ENNReal.ofNNReal_finsetSum]
    exact ENNReal.coe_ne_top
  exact (BGW.Probability.map_weightedFinitePMF (jsCollapseSizeEquiv n).symm
    (fun t => BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1)
    (fun t => (twoTypeWeight (geometricWeights a b μ) t : ℝ≥0∞)) hV h'
    (BGW.PlaneTree.sum_weight_coe_ne_top (jsReducedOffspring a b μ) n) h0 htop).2

/-- Normalization of input offspring weights gives normalization of the reduced offspring weights:
the zero term contributes `a`, and the shifted positive terms contribute `b * ∑' k, μ k = b`. -/
theorem hasSum_jsReducedOffspring {a b : ℝ≥0} {μ : ℕ → ℝ≥0}
    (hμ : HasSum μ 1) (hab : a + b = 1) :
    HasSum (jsReducedOffspring a b μ) 1 := by
  have hb : HasSum (fun k => b * μ k) b := by
    simpa using hμ.mul_left b
  have hs : HasSum (fun n => jsReducedOffspring a b μ (n + 1)) b := by
    simpa only [jsReducedOffspring] using hb
  simpa only [jsReducedOffspring, hab] using hs.zero_add

/-- The direct JS collapse and explicit expansion form a global equivalence of one-type plane
trees. It is not restricted to a finite size cell. -/
def jsCollapseEquiv : BGW.PlaneTree ≃ BGW.PlaneTree where
  toFun := jsCollapseEven
  invFun := jsExpandEven
  left_inv := jsExpandEven_jsCollapseEven
  right_inv := jsCollapseEven_jsExpandEven

/-- No bound `≤ 1` and no identification with a probability of finiteness is asserted. -/
theorem tsum_twoTypeWeight_geometric_eq (a b : ℝ≥0) (μ : ℕ → ℝ≥0) :
    ∑' t : BGW.PlaneTree,
      (twoTypeWeight (geometricWeights a b μ) ⟨t, .even⟩ : ℝ≥0∞) =
    ∑' t : BGW.PlaneTree,
      BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t := by
  calc
    (∑' t : BGW.PlaneTree,
        (twoTypeWeight (geometricWeights a b μ) ⟨t, .even⟩ : ℝ≥0∞)) =
      ∑' t : BGW.PlaneTree,
        BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞))
          (jsCollapseEven t) := by
      apply tsum_congr
      exact coe_twoTypeWeight_geometric_jsCollapseEven a b μ
    _ = _ := jsCollapseEquiv.tsum_eq
      (fun t => BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t)

end BGW.Multitype.TwoType
