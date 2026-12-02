/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.GeometricReduction

/-!
# Degree-statistic transport through the Janson–Stefánsson collapse

The degree word is split by depth parity. The direct collapse increments every odd-depth degree,
turns every even-depth vertex into a leaf, and consequently transports additive degree statistics.
For geometric even-degree weights, the same transport holds for fixed-size weighted sums and for
the size-conditioned laws.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace BGW.Multitype.TwoType

/-! ## Parity-split degree word and the JS degree correspondence -/

/-- The outdegrees of the vertices at even depth (first component, root first) and at odd depth
(second component), each in root-first DFS order. Under the even-root convention these are the
even-type and odd-type vertices. A node lists its own degree followed by the odd-depth lists of
its children in its even list, and the even-depth lists of its children in its odd list. The
meaning is fixed by `parityWeights_fst_eq_prod_parityDegrees`, which expresses the even-rooted
alternating weight through the two lists. -/
def parityDegrees : BGW.PlaneTree → List ℕ × List ℕ :=
  BGW.PlaneTree.fold fun rs =>
    (rs.length :: (rs.map Prod.snd).flatten, (rs.map Prod.fst).flatten)

/-- Node equation for `parityDegrees`: the root degree heads the even list; the parities of the
children's lists are swapped. -/
@[simp] theorem parityDegrees_node (ts : List BGW.PlaneTree) :
    parityDegrees (BGW.PlaneTree.node ts) =
      (ts.length :: (ts.map fun t => (parityDegrees t).2).flatten,
        (ts.map fun t => (parityDegrees t).1).flatten) := by
  simp [parityDegrees, List.map_map, Function.comp_def]

/-- Leaf equation for `parityDegrees`: the root, of degree `0`, is the only even-depth vertex. -/
@[simp] theorem parityDegrees_leaf : parityDegrees BGW.PlaneTree.leaf = ([0], []) := rfl

private theorem perm_flatten_map {α β : Type*} (f g : α → List β) (l : List α)
    (h : ∀ x ∈ l, (f x).Perm (g x)) :
    ((l.map f).flatten).Perm ((l.map g).flatten) := by
  induction l with
  | nil => exact .rfl
  | cons x l ih =>
    exact (h x (by simp)).append (ih fun y hy => h y (by simp [hy]))

private theorem perm_flatten_map_append {α β : Type*} (f g : α → List β) (l : List α) :
    ((l.map fun x => f x ++ g x).flatten).Perm
      ((l.map f).flatten ++ (l.map g).flatten) := by
  induction l with
  | nil => exact .rfl
  | cons x l ih =>
    have hp := (List.Perm.refl (f x ++ g x)).append ih
    have hc := List.Perm.append_right ((l.map g).flatten)
      (List.perm_append_comm (l₁ := g x) (l₂ := (l.map f).flatten))
    have hp' : (f x ++ g x ++ (l.map fun x => f x ++ g x).flatten).Perm
        (f x ++ g x ++ ((l.map f).flatten ++ (l.map g).flatten)) := by
      simpa only [List.append_assoc] using hp
    have hc' : (f x ++ g x ++ ((l.map f).flatten ++ (l.map g).flatten)).Perm
        (f x ++ (l.map f).flatten ++ g x ++ (l.map g).flatten) := by
      simpa only [List.append_assoc] using List.Perm.append_left (f x) hc
    simpa only [List.map_cons, List.flatten_cons, List.append_assoc] using hp'.trans hc'

/-- The even- and odd-depth degree lists together are a permutation of the full DFS degree word:
every vertex is typed exactly once. -/
theorem perm_parityDegrees_degrees (t : BGW.PlaneTree) :
    List.Perm ((parityDegrees t).1 ++ (parityDegrees t).2) t.degrees := by
  induction t with
  | node ts ih =>
    rw [parityDegrees_node, BGW.PlaneTree.degrees_node, List.cons_append]
    apply List.Perm.cons
    have hp := perm_flatten_map
      (fun s : BGW.PlaneTree => (parityDegrees s).1 ++ (parityDegrees s).2)
      BGW.PlaneTree.degrees ts ih
    have hc := perm_flatten_map_append
      (fun s : BGW.PlaneTree => (parityDegrees s).1)
      (fun s : BGW.PlaneTree => (parityDegrees s).2) ts
    exact List.perm_append_comm.trans (hc.symm.trans hp)

private theorem parityWeights_eq_prod_parityDegrees (w₀ w₁ : ℕ → ℝ≥0)
    (t : BGW.PlaneTree) :
    (parityWeights w₀ w₁ t).1 =
        ((parityDegrees t).1.map w₀).prod * ((parityDegrees t).2.map w₁).prod ∧
      (parityWeights w₀ w₁ t).2 =
        ((parityDegrees t).1.map w₁).prod * ((parityDegrees t).2.map w₀).prod := by
  induction t with
  | node ts ih =>
    have hmap₂ : (ts.map fun t => (parityWeights w₀ w₁ t).2) =
        ts.map fun t => ((parityDegrees t).1.map w₁).prod *
          ((parityDegrees t).2.map w₀).prod :=
      List.map_congr_left fun t ht => (ih t ht).2
    have hmap₁ : (ts.map fun t => (parityWeights w₀ w₁ t).1) =
        ts.map fun t => ((parityDegrees t).1.map w₀).prod *
          ((parityDegrees t).2.map w₁).prod :=
      List.map_congr_left fun t ht => (ih t ht).1
    constructor
    · simp only [parityWeights_even_node, parityDegrees_node, hmap₂, List.map_cons,
        List.prod_cons, List.map_flatten, List.prod_flatten, List.map_map,
        Function.comp_def, List.prod_map_mul]
      ac_rfl
    · simp only [parityWeights_odd_node, parityDegrees_node, hmap₁, List.map_cons,
        List.prod_cons, List.map_flatten, List.prod_flatten, List.map_map,
        Function.comp_def, List.prod_map_mul]
      ac_rfl

/-- The even-rooted alternating weight is the product of `w₀` over the even-depth degrees and of
`w₁` over the odd-depth degrees. This fixes the meaning of "odd vertex" in the statistic as the
vertices weighted by `w₁`. -/
theorem parityWeights_fst_eq_prod_parityDegrees (w₀ w₁ : ℕ → ℝ≥0) (t : BGW.PlaneTree) :
    (parityWeights w₀ w₁ t).1 =
      ((parityDegrees t).1.map w₀).prod * ((parityDegrees t).2.map w₁).prod := by
  exact (parityWeights_eq_prod_parityDegrees w₀ w₁ t).1

/-- The shifted degree function of `cor:At`: `degreeShift φ (k+1) = φ k`, and
`degreeShift φ 0 = 0`, encoding `φ(k − 1)` with `φ(−1) = 0`.
Output leaves contribute zero. -/
def degreeShift {M : Type*} [Zero M] (φ : ℕ → M) : ℕ → M
  | 0 => 0
  | k + 1 => φ k

/-- Equation for `degreeShift` at `0`: output leaves contribute zero. -/
@[simp] theorem degreeShift_zero {M : Type*} [Zero M] (φ : ℕ → M) : degreeShift φ 0 = 0 := rfl

/-- Equation for `degreeShift` at a successor: `degreeShift φ (k + 1) = φ k`. -/
@[simp] theorem degreeShift_succ {M : Type*} [Zero M] (φ : ℕ → M) (k : ℕ) :
    degreeShift φ (k + 1) = φ k := rfl

private theorem perm_append_swap_middle {α : Type*} (a b c d : List α) :
    (a ++ b ++ c ++ d).Perm (a ++ c ++ b ++ d) := by
  have h := (List.perm_append_comm (l₁ := b) (l₂ := c)).append_right d
  simpa only [List.append_assoc] using h.append_left a

private theorem perm_flatten_map_split {α β : Type*} (f g z : α → List β) (l : List α)
    (h : ∀ x ∈ l, (f x).Perm (g x ++ z x)) :
    ((l.map f).flatten).Perm ((l.map g).flatten ++ (l.map z).flatten) := by
  induction l with
  | nil => exact .rfl
  | cons x l ih =>
    have hp := (h x (by simp)).append (ih fun y hy => h y (by simp [hy]))
    have hs := perm_append_swap_middle (g x) (z x) ((l.map g).flatten) ((l.map z).flatten)
    have hs' : (g x ++ z x ++ ((l.map g).flatten ++ (l.map z).flatten)).Perm
        (g x ++ (l.map g).flatten ++ z x ++ (l.map z).flatten) := by
      simpa only [List.append_assoc] using hs
    simpa only [List.map_cons, List.flatten_cons, List.append_assoc] using hp.trans hs'

private theorem flatten_replicate_length {α β γ : Type*} (a : α) (f : β → List γ)
    (l : List β) :
    (l.map fun x => List.replicate (f x).length a).flatten =
      List.replicate ((l.map f).flatten.length) a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    rw [ih, List.replicate_add]

private theorem perm_degrees_jsChain (ts : List BGW.PlaneTree)
    (h : ∀ s ∈ ts, ∀ u ∈ s.children,
      List.Perm (jsCollapseEven u).degrees
        ((parityDegrees u).2.map (· + 1) ++
          List.replicate (parityDegrees u).1.length 0)) :
    List.Perm (jsChain (ts.map jsCollapseOdd)).degrees
      (((ts.map fun s => (parityDegrees s).1).flatten.map (· + 1)) ++
        ((ts.map fun s => List.replicate (parityDegrees s).2.length 0).flatten ++ [0])) := by
  induction ts with
  | nil => simp [jsChain, BGW.PlaneTree.leaf]
  | cons s ts ih =>
    have hs : parityDegrees s =
        (s.children.length :: (s.children.map fun u => (parityDegrees u).2).flatten,
          (s.children.map fun u => (parityDegrees u).1).flatten) := by
      simpa only [BGW.PlaneTree.node_children] using parityDegrees_node s.children
    have hp := perm_flatten_map_split
      (fun u : BGW.PlaneTree => (jsCollapseEven u).degrees)
      (fun u => (parityDegrees u).2.map (· + 1))
      (fun u => List.replicate (parityDegrees u).1.length 0) s.children
      (h s (by simp))
    have hc := ih fun u hu v hv => h u (by simp [hu]) v hv
    rw [flatten_replicate_length] at hp
    have hsum := hp.append hc
    simp only [List.map_flatten, List.map_map, Function.comp_def] at hsum
    have hswap := perm_append_swap_middle
      ((s.children.map fun u => (parityDegrees u).2.map (· + 1)).flatten)
      (List.replicate ((s.children.map fun u => (parityDegrees u).1).flatten.length) 0)
      ((ts.map fun s => (parityDegrees s).1.map (· + 1)).flatten)
      ((ts.map fun s => List.replicate (parityDegrees s).2.length 0).flatten ++ [0])
    conv_lhs =>
      rw [List.map_cons, jsChain, ← BGW.PlaneTree.node_children s, jsCollapseOdd_node,
        appendLastChild, BGW.PlaneTree.children_node, BGW.PlaneTree.degrees_node]
    simp only [List.map_cons, List.flatten_cons]
    rw [hs]
    simp only [List.length_append, List.length_map, List.length_singleton, List.map_append,
      List.flatten_append, List.flatten_cons, List.map_nil, List.flatten_nil,
      List.append_nil, List.map_map, Function.comp_def, List.map_cons,
      List.cons_append, List.append_assoc]
    apply List.Perm.cons
    simpa only [List.map_flatten, List.map_map, Function.comp_def] using
      hsum.trans (by simpa only [List.append_assoc] using hswap)

private theorem perm_degrees_jsCollapseEven_with_children (t : BGW.PlaneTree) :
    List.Perm (jsCollapseEven t).degrees
        ((parityDegrees t).2.map (· + 1) ++
          List.replicate (parityDegrees t).1.length 0) ∧
      ∀ s ∈ t.children, List.Perm (jsCollapseEven s).degrees
        ((parityDegrees s).2.map (· + 1) ++
          List.replicate (parityDegrees s).1.length 0) := by
  induction t with
  | node ts ih =>
    constructor
    · rw [jsCollapseEven_node, parityDegrees_node]
      have hc := perm_degrees_jsChain ts fun s hs u hu => (ih s hs).2 u (by simpa using hu)
      have hz := List.perm_append_comm
        (l₁ := (ts.map fun s => List.replicate (parityDegrees s).2.length 0).flatten)
        (l₂ := [0])
      have hc' := hc.trans (hz.append_left
        ((ts.map fun s => (parityDegrees s).1).flatten.map (· + 1)))
      simpa only [List.length_cons, List.map_flatten, List.map_map, Function.comp_def,
        List.replicate_succ, List.replicate_zero, List.nil_append, List.singleton_append,
        List.append_assoc, flatten_replicate_length] using hc'
    · intro s hs
      exact (ih s (by simpa using hs)).1

/-- Degree-multiset correspondence of the direct JS collapse: the output degree word is, up to
order, the odd-vertex degrees each increased by one, followed by one zero per even vertex.
(`cor:At` proof, "black vertices of degree `k` go to vertices of degree `k+1`") -/
theorem perm_degrees_jsCollapseEven (t : BGW.PlaneTree) :
    List.Perm (jsCollapseEven t).degrees
      ((parityDegrees t).2.map (· + 1) ++ List.replicate (parityDegrees t).1.length 0) := by
  exact (perm_degrees_jsCollapseEven_with_children t).1

/-- Output leaves: the leaves of the collapsed tree are exactly as many as the even vertices of
the input (including the root); no odd vertex becomes an output leaf. (Output-leaf exclusion.) -/
theorem count_zero_degrees_jsCollapseEven (t : BGW.PlaneTree) :
    (jsCollapseEven t).degrees.count 0 = (parityDegrees t).1.length := by
  have hzero : ∀ l : List ℕ, (l.map (· + 1)).count 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons d l ih => simp [ih]
  calc
    (jsCollapseEven t).degrees.count 0 =
        ((parityDegrees t).2.map (· + 1) ++
          List.replicate (parityDegrees t).1.length 0).count 0 :=
      (perm_degrees_jsCollapseEven t).count_eq 0
    _ = (parityDegrees t).1.length := by simp [hzero]

/-- Output vertices with `k+1` children are exactly as many as odd input vertices with `k`
children. (Odd-degree to shifted-degree correspondence.) -/
theorem count_succ_degrees_jsCollapseEven (t : BGW.PlaneTree) (k : ℕ) :
    (jsCollapseEven t).degrees.count (k + 1) = (parityDegrees t).2.count k := by
  have hcount : ∀ l : List ℕ, (l.map (· + 1)).count (k + 1) = l.count k := by
    intro l
    induction l with
    | nil => rfl
    | cons d l ih => simp [List.count_cons, ih]
  calc
    (jsCollapseEven t).degrees.count (k + 1) =
        ((parityDegrees t).2.map (· + 1) ++
          List.replicate (parityDegrees t).1.length 0).count (k + 1) :=
      (perm_degrees_jsCollapseEven t).count_eq (k + 1)
    _ = (parityDegrees t).2.count k := by simp [hcount, List.count_replicate]

/-- Pointwise degree-statistic transport:
`Σ_{u odd} φ(k_u) = Σ_{u ∈ jsCollapseEven t} φ(k_u − 1)` with `φ(−1) = 0`,
for any additive commutative monoid of values. (`cor:At`, proof.) -/
theorem sum_map_degreeShift_jsCollapseEven {M : Type*} [AddCommMonoid M] (φ : ℕ → M)
    (t : BGW.PlaneTree) :
    ((jsCollapseEven t).degrees.map (degreeShift φ)).sum = ((parityDegrees t).2.map φ).sum := by
  calc
    ((jsCollapseEven t).degrees.map (degreeShift φ)).sum =
        (((parityDegrees t).2.map (· + 1) ++
          List.replicate (parityDegrees t).1.length 0).map (degreeShift φ)).sum :=
      ((perm_degrees_jsCollapseEven t).map (degreeShift φ)).sum_eq
    _ = ((parityDegrees t).2.map φ).sum := by
      simp [degreeShift, List.map_map, Function.comp_def]

/-- Inverse form of the transport: the shifted statistic of a one-type tree is the odd-vertex
statistic of its explicit JS expansion. -/
theorem sum_map_parityDegrees_jsExpandEven {M : Type*} [AddCommMonoid M] (φ : ℕ → M)
    (t : BGW.PlaneTree) :
    ((parityDegrees (jsExpandEven t)).2.map φ).sum = (t.degrees.map (degreeShift φ)).sum := by
  simpa only [jsCollapseEven_jsExpandEven] using
    (sum_map_degreeShift_jsCollapseEven φ (jsExpandEven t)).symm

/-! ## Weighted sums and laws under the geometric reduction -/

/-- Finite form of `cor:At`'s transported expectation: the sum over `SizeCell .even n`
(even-rooted alternating trees with exactly `n` vertices) of
`twoTypeWeight (geometricWeights a b μ) t` times `Σ_{u odd} φ(k_u)` equals the sum over plane
trees of size exactly `n` (the same `n`, same vertex count) of the reduced one-type weight times
`Σ_u φ(k_u − 1)`, with `φ(−1) = 0`. Values are in `ℝ≥0∞`, so `φ` may take
the value `∞`; with
`0 * ∞ = 0`, zero-weight trees contribute nothing. No multiplicative constant; nothing is
asserted about the total mass. -/
theorem sum_twoTypeWeight_geometric_mul_oddDegreeSum (a b : ℝ≥0) (μ : ℕ → ℝ≥0)
    (φ : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑ t : SizeCell .even n, (twoTypeWeight (geometricWeights a b μ) t : ℝ≥0∞) *
        ((parityDegrees t.1.tree).2.map φ).sum) =
      ∑ t : {t : BGW.PlaneTree // t.size = n},
        BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1 *
          (t.1.degrees.map (degreeShift φ)).sum := by
  classical
  calc
    (∑ t : SizeCell .even n, (twoTypeWeight (geometricWeights a b μ) t : ℝ≥0∞) *
        ((parityDegrees t.1.tree).2.map φ).sum) =
        ∑ t : SizeCell .even n,
          BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞))
              (jsCollapseSizeEquiv n t).1 *
            (((jsCollapseSizeEquiv n t).1.degrees).map (degreeShift φ)).sum := by
      apply Finset.sum_congr rfl
      intro t _
      have ht : (t : TwoTypeTree) = ⟨t.1.tree, .even⟩ := by
        apply TwoTypeTree.ext
        · rfl
        · exact t.2.1
      rw [ht, coe_twoTypeWeight_geometric_jsCollapseEven, jsCollapseSizeEquiv_apply,
        sum_map_degreeShift_jsCollapseEven]
    _ = _ := Equiv.sum_comp (jsCollapseSizeEquiv n)
      (fun t : {t : BGW.PlaneTree // t.size = n} =>
        BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1 *
          (t.1.degrees.map (degreeShift φ)).sum)

/-- Law-level transport: under the size-conditioned even-rooted two-type law, the odd-vertex
statistic `Σ_{u odd} φ(k_u)` has the same law as the shifted statistic `Σ_u φ(k_u − 1)` under
the reduced simply generated law. Both normalizer hypotheses are explicit. Here `h` says the
finite `ℝ≥0` sum of `twoTypeWeight (geometricWeights a b μ)` over
`SizeCell .even n` is positive, and `h'` says the `ℝ≥0∞` sum of the reduced one-type weights
over plane trees of size `n` is nonzero. These are exactly the normalizer hypotheses of `sizePMF`
and `simplyGeneratedPMF`, and both laws are conditioned on size exactly `n`. -/
theorem map_sizePMF_geometric_oddDegreeSum {M : Type*} [AddCommMonoid M] (φ : ℕ → M)
    (a b : ℝ≥0) (μ : ℕ → ℝ≥0) (n : ℕ)
    (h : 0 < ∑ t : SizeCell .even n, twoTypeWeight (geometricWeights a b μ) t)
    (h' : ∑ t : {t : BGW.PlaneTree // t.size = n},
      BGW.PlaneTree.weight (fun k => (jsReducedOffspring a b μ k : ℝ≥0∞)) t.1 ≠ 0) :
    (sizePMF (geometricWeights a b μ) .even n h).map
        (fun t => ((parityDegrees t.1.tree).2.map φ).sum) =
      (BGW.PlaneTree.simplyGeneratedPMF (jsReducedOffspring a b μ) n h').map
        (fun t => (t.1.degrees.map (degreeShift φ)).sum) := by
  have hfun : (fun t : SizeCell .even n => ((parityDegrees t.1.tree).2.map φ).sum) =
      (fun t : {t : BGW.PlaneTree // t.size = n} =>
        (t.1.degrees.map (degreeShift φ)).sum) ∘ jsCollapseSizeEquiv n := by
    funext t
    exact (sum_map_degreeShift_jsCollapseEven φ t.1.tree).symm
  rw [hfun, ← PMF.map_comp, map_sizePMF_geometric_jsCollapse a b μ n h h']

end BGW.Multitype.TwoType
