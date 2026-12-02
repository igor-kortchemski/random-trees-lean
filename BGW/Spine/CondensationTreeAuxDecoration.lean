/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.ExtendedTree
public import BGW.Spine.CondensationTreeAuxForest
public import BGW.Spine.SizeBias

/-!
# Finite decorations of the condensation spine

A decoration records the ordered side forests of the spine and finitely many terminal children.
The same data determine a tree window, an iid residual word block, and an input-law cylinder.
-/

@[expose] public section

noncomputable section

namespace BGW.Spine.CondensationTreeAux

open BGW.LocallyFinite BGW.Probability.WordStatistics
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

/-- One layer of a marked spine, with the side forests in child order. -/
abbrev SpineLayer := PlaneForest × PlaneForest

/-- Fill the terminal vertex with the specified children, then build back up the spine. -/
def fill : List SpineLayer → PlaneForest → PlaneTree
  | [], children => PlaneTree.node children
  | (left, right) :: spine, children =>
    PlaneTree.node (left ++ fill spine children :: right)

/-- The degrees before visiting the terminal spine vertex. -/
def before : List SpineLayer → List ℕ
  | [] => []
  | (left, right) :: spine =>
    (left.length + 1 + right.length) :: (PlaneForest.degrees left ++ before spine)

/-- The degrees visited after returning from the terminal spine vertex. -/
def after : List SpineLayer → List ℕ
  | [] => []
  | (_, right) :: spine => after spine ++ PlaneForest.degrees right

private theorem degrees_fill (spine : List SpineLayer) (children : PlaneForest) :
    (fill spine children).degrees =
      before spine ++ children.length :: (PlaneForest.degrees children ++ after spine) := by
  induction spine with
  | nil => simp [fill, before, after, PlaneForest.degrees]
  | cons layer spine ih =>
    rcases layer with ⟨left, right⟩
    simp only [fill, PlaneTree.degrees_node, List.length_append, List.length_cons,
      before, after, List.cons_append]
    change (left.length + (right.length + 1)) ::
      PlaneForest.degrees (left ++ fill spine children :: right) = _
    rw [PlaneForest.degrees_append, PlaneForest.degrees_cons, ih]
    simp only [List.append_assoc, List.cons_append, add_assoc, add_comm 1 right.length]

private abbrev step (d : ℕ) : ℤ := (d : ℤ) - 1

private theorem map_step_degrees (children : PlaneForest) :
    (PlaneForest.degrees children).map step = PlaneForest.increments children := by
  induction children with
  | nil => rfl
  | cons t children ih =>
    change (t.degrees ++ PlaneForest.degrees children).map step =
      t.increments ++ PlaneForest.increments children
    rw [List.map_append, ih]
    rfl

/-- The deterministic word and its reconstruction after cyclic maximum deletion. -/
private theorem fill_word (spine : List SpineLayer) (first free : PlaneForest) :
    let P := (before spine).map (fun d : ℕ => (d : ℤ) - 1)
    let X := PlaneForest.increments first
    let z := PlaneForest.increments free
    let R := (after spine).map (fun d : ℕ => (d : ℤ) - 1)
    let y := X ++ z ++ R ++ P
    (fill spine (first ++ free)).increments =
      P ++ [((first.length + free.length : ℕ) : ℤ) - 1] ++ X ++ z ++ R ∧
    (fill spine (first ++ free)).increments =
      (y ++ [-1 - y.sum]).rotate ((X ++ z ++ R).length) := by
  dsimp only
  let P := (before spine).map step
  let H := PlaneForest.increments first ++ PlaneForest.increments free ++ (after spine).map step
  let d : ℤ := ((first.length + free.length : ℕ) : ℤ) - 1
  let t := fill spine (first ++ free)
  have hforest : PlaneForest.increments (first ++ free) =
      PlaneForest.increments first ++ PlaneForest.increments free := by
    simp [PlaneForest.increments]
  have ht : t.increments = P ++ d :: H := by
    rw [PlaneTree.increments, degrees_fill, List.map_append, List.map_cons,
      List.map_append, map_step_degrees, hforest, List.length_append]
  change t.increments = _ ∧
    t.increments = ((H ++ P) ++ [-1 - (H ++ P).sum]).rotate H.length
  constructor
  · rw [ht]
    simp only [P, H, d, List.append_assoc, List.cons_append, List.nil_append]
  · have hsum := PlaneTree.sum_increments t
    rw [ht, List.sum_append, List.sum_cons] at hsum
    have hd : -1 - (H ++ P).sum = d := by rw [List.sum_append]; omega
    rw [hd, List.append_assoc, List.rotate_append_length_eq, ht]
    simp

private theorem firstMaxIndex_append_cons (P R : List ℕ) (d : ℕ)
    (h : ∀ a ∈ P ++ R, a < d) :
    firstMaxIndex (P ++ d :: R) = P.length := by
  have hd : d ∈ P ++ d :: R := by simp
  have hmax : listMaxDegree (P ++ d :: R) = d := by
    refine le_antisymm (listMaxDegree_le_of_forall ?_) (le_listMaxDegree_of_mem hd)
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (h _ (List.mem_append_left R ha)).le
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact le_rfl
      · exact (h _ (List.mem_append_right P ha)).le
  have hnot : d ∉ P := fun hm => (lt_irrefl d) (h _ (List.mem_append_left R hm))
  rw [firstMaxIndex, hmax, List.idxOf_append_of_notMem hnot, List.idxOf_cons_self, Nat.add_zero]

/-- Strict dominance of the terminal degree pins the first maximum to the DFS prefix length. -/
theorem firstMaxIndex_fill (spine : List SpineLayer) (first free : PlaneForest)
    (h : ∀ a ∈ before spine ++ PlaneForest.degrees (first ++ free) ++ after spine,
      a < first.length + free.length) :
    firstMaxIndex (fill spine (first ++ free)).degrees = (before spine).length := by
  rw [degrees_fill]
  exact firstMaxIndex_append_cons _ _ _ (by simpa only [List.length_append, List.append_assoc]
    using h)

private theorem split_at_mark {α : Type*} (p : α → Prop)
    {l l' r r' : List α} {x x' : α}
    (hl : ∀ a ∈ l, ¬ p a) (hl' : ∀ a ∈ l', ¬ p a)
    (hx : p x) (hx' : p x') (h : l ++ x :: r = l' ++ x' :: r') :
    l = l' ∧ x = x' ∧ r = r' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => simpa using h
    | cons a l' =>
      have he : x = a := (List.cons.inj h).1
      exact False.elim (hl' a (List.mem_cons_self ..) (he ▸ hx))
  | cons a l ih =>
    cases l' with
    | nil =>
      have he : a = x' := (List.cons.inj h).1
      exact False.elim (hl a (List.mem_cons_self ..) (he.symm ▸ hx'))
    | cons a' l' =>
      obtain ⟨rfl, he⟩ := List.cons.inj h
      obtain ⟨rfl, heq⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
        (fun b hb => hl' b (List.mem_cons_of_mem _ hb)) he
      exact ⟨rfl, heq⟩

/-- The terminal degree exceeds every other degree of the filled tree. -/
def Dominates (spine : List SpineLayer) (children : PlaneForest) : Prop :=
  ∀ a ∈ before spine ++ PlaneForest.degrees children ++ after spine, a < children.length

private theorem terminal_degree_max (spine : List SpineLayer) (children : PlaneForest)
    (h : Dominates spine children) :
    listMaxDegree (fill spine children).degrees = children.length := by
  rw [degrees_fill]
  refine le_antisymm (listMaxDegree_le_of_forall ?_) (le_listMaxDegree_of_mem (by simp))
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact (h a (by simp [ha])).le
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact le_rfl
    · exact (h a (by simpa only [List.append_assoc] using List.mem_append_right _ ha)).le

private theorem dominates_tail {left right : PlaneForest} {spine : List SpineLayer}
    {children : PlaneForest} (h : Dominates ((left, right) :: spine) children) :
    Dominates spine children := by
  intro a ha
  apply h a
  simpa only [before, after, List.cons_append, List.append_assoc] using
    List.mem_cons_of_mem (left.length + 1 + right.length)
      (List.mem_append_right (PlaneForest.degrees left)
        (List.mem_append_left (PlaneForest.degrees right) ha))

private theorem degree_mem_forest {a : ℕ} {t : PlaneTree} {ts : PlaneForest}
    (ht : t ∈ ts) (ha : a ∈ t.degrees) : a ∈ PlaneForest.degrees ts := by
  exact List.mem_flatten.mpr ⟨t.degrees, List.mem_map_of_mem ht, ha⟩

/-- The marked maximum determines its spine layers and all its children. -/
private theorem fill_inj_of_dominates {s s' : List SpineLayer} {c c' : PlaneForest}
    (h : Dominates s c) (h' : Dominates s' c') (he : fill s c = fill s' c') :
    s = s' ∧ c = c' := by
  have hlen : c.length = c'.length := by
    rw [← terminal_degree_max s c h, ← terminal_degree_max s' c' h', he]
  induction s generalizing s' with
  | nil =>
    cases s' with
    | nil => exact ⟨rfl, PlaneTree.node_inj.mp he⟩
    | cons layer spine =>
      rcases layer with ⟨left, right⟩
      have hd := h' (left.length + 1 + right.length) (by simp [before])
      have hroot := congrArg PlaneTree.rootDegree he
      simp [fill, PlaneTree.rootDegree] at hroot
      omega
  | cons layer spine ih =>
    rcases layer with ⟨left, right⟩
    cases s' with
    | nil =>
      have hd := h (left.length + 1 + right.length) (by simp [before])
      have hroot := congrArg PlaneTree.rootDegree he
      simp [fill, PlaneTree.rootDegree] at hroot
      omega
    | cons layer' spine' =>
      rcases layer' with ⟨left', right'⟩
      have hmark (s : List SpineLayer) (children : PlaneForest) :
          children.length ∈ (fill s children).degrees := by simp [degrees_fill]
      have hleft (t : PlaneTree) (ht : t ∈ left) : ¬ c.length ∈ t.degrees := by
        intro ht'
        exact (lt_irrefl c.length) (h _ (by
          simp [before, degree_mem_forest ht ht']))
      have hleft' (t : PlaneTree) (ht : t ∈ left') : ¬ c.length ∈ t.degrees := by
        rw [hlen]
        intro ht'
        exact (lt_irrefl c'.length) (h' _ (by
          simp [before, degree_mem_forest ht ht']))
      have hchild : c.length ∈ (fill spine' c').degrees := by
        rw [hlen]
        exact hmark spine' c'
      obtain ⟨rfl, hf, rfl⟩ := split_at_mark (fun t : PlaneTree => c.length ∈ t.degrees)
        hleft hleft' (hmark spine c) hchild (PlaneTree.node_inj.mp he)
      obtain ⟨rfl, hc⟩ := ih (dominates_tail h) (dominates_tail h') hf
      exact ⟨rfl, hc⟩

/-- The extended tree has the specified finite spine, side trees and initial terminal children. -/
def Matches : List SpineLayer → PlaneForest → Extended.Tree → Prop
  | [], first, T =>
    (first.length : ℕ∞) ≤ Extended.degree T ∧
      ∀ i : Fin first.length, Extended.child T ((i : ℕ) + 1) = Extended.ofPlaneTree first[i]
  | (left, right) :: spine, first, T =>
    Extended.degree T = ((left.length + 1 + right.length : ℕ) : ℕ∞) ∧
      Matches spine first (Extended.child T (left.length + 1)) ∧
      ∀ j, j ≠ left.length + 1 →
        Extended.child T j =
          Extended.child (Extended.ofPlaneTree (PlaneTree.node (left ++ PlaneTree.leaf :: right))) j

private theorem child_ofPlaneTree {t s : PlaneTree} (i : ℕ)
    (h : t.children[i]? = some s) :
    Extended.child (Extended.ofPlaneTree t) (i + 1) = Extended.ofPlaneTree s := by
  have he := PlaneTree.child_toLocallyFinite i h
  apply Subtype.ext
  funext v
  rw [Extended.child_offspring, Extended.ofPlaneTree, Extended.ofTree_offspring,
    Extended.ofPlaneTree, Extended.ofTree_offspring]
  exact congrArg (fun U : LocallyFinite.Tree => (U.val v : ℕ∞)) he

private theorem child_ofPlaneTree_node_ne (left right : PlaneForest) (t s : PlaneTree)
    (j : ℕ) (h : j ≠ left.length + 1) :
    Extended.child (Extended.ofPlaneTree (PlaneTree.node (left ++ t :: right))) j =
      Extended.child (Extended.ofPlaneTree (PlaneTree.node (left ++ s :: right))) j := by
  apply Subtype.ext
  funext v
  cases j with
  | zero =>
    simp [Extended.ofPlaneTree, PlaneTree.toLocallyFinite]
  | succ k =>
    suffices he : (left ++ t :: right)[k]? = (left ++ s :: right)[k]? by
      simp [Extended.ofPlaneTree, PlaneTree.toLocallyFinite, PlaneTree.offspringAt, he]
    by_cases hk : k < left.length
    · simp only [List.getElem?_append_left hk]
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hk),
        List.getElem?_append_right (Nat.le_of_not_gt hk), show k - left.length =
          (k - left.length - 1) + 1 by omega]
      simp

private theorem window_coordinate_fill (spine : List SpineLayer) (first free : PlaneForest)
    {T : Extended.Tree} (h : Matches spine first T) (u : LocallyFinite.Address) (K : ℕ)
    (hu : ∀ j ∈ u, j ≤ first.length) (hK : K < first.length) :
    min ((Extended.ofPlaneTree (fill spine (first ++ free))).val u) ((K : ℕ∞) + 1) =
      min (T.val u) ((K : ℕ∞) + 1) := by
  induction spine generalizing T u with
  | nil =>
    rcases h with ⟨hroot, hchild⟩
    cases u with
    | nil =>
      change min (Extended.degree (Extended.ofPlaneTree (PlaneTree.node (first ++ free))))
        ((K : ℕ∞) + 1) = min (Extended.degree T) ((K : ℕ∞) + 1)
      have hcap : (K : ℕ∞) + 1 ≤ (first.length : ℕ∞) := by
        rw [← ENat.natCast_one, ← ENat.natCast_add]
        exact_mod_cast (show K + 1 ≤ first.length by omega)
      have hdeg : (first.length : ℕ∞) ≤
          Extended.degree (Extended.ofPlaneTree (PlaneTree.node (first ++ free))) := by
        rw [Extended.degree_ofPlaneTree]
        exact_mod_cast (show first.length ≤ (PlaneTree.node (first ++ free)).rootDegree by
          simp [PlaneTree.rootDegree])
      rw [min_eq_right (hcap.trans hroot), min_eq_right (hcap.trans hdeg)]
    | cons j v =>
      have hj := hu j (List.mem_cons_self ..)
      cases j with
      | zero =>
        have hz : Extended.child T 0 = Extended.leaf := by
          have hp : Extended.prune T.val = T :=
            Subtype.ext (funext (Extended.prune_val T.property))
          rw [← hp, Extended.child_prune]
          rw [ite_eq_right (by omega)]
        simp [fill, Extended.ofPlaneTree, PlaneTree.toLocallyFinite,
          show T.val (0 :: v) = 0 by simpa using congrArg (fun S : Extended.Tree => S.val v) hz]
      | succ k =>
        have hk : k < first.length := by omega
        have he : (PlaneTree.node (first ++ free)).children[k]? = some first[k] := by
          rw [PlaneTree.children_node, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
        change min ((Extended.child (Extended.ofPlaneTree (PlaneTree.node (first ++ free)))
          (k + 1)).val v) ((K : ℕ∞) + 1) =
          min ((Extended.child T (k + 1)).val v) ((K : ℕ∞) + 1)
        rw [child_ofPlaneTree k he, hchild ⟨k, hk⟩]
        rfl
  | cons layer spine ih =>
    rcases layer with ⟨left, right⟩
    rcases h with ⟨hroot, hspine, hchild⟩
    cases u with
    | nil =>
      change min (Extended.degree (Extended.ofPlaneTree
        (PlaneTree.node (left ++ fill spine (first ++ free) :: right)))) ((K : ℕ∞) + 1) =
        min (Extended.degree T) ((K : ℕ∞) + 1)
      rw [hroot, Extended.degree_ofPlaneTree]
      have hl : (PlaneTree.node (left ++ fill spine (first ++ free) :: right)).rootDegree =
          left.length + 1 + right.length := by simp [PlaneTree.rootDegree]; omega
      rw [hl]
    | cons j v =>
      change min ((Extended.child (Extended.ofPlaneTree
        (PlaneTree.node (left ++ fill spine (first ++ free) :: right))) j).val v)
        ((K : ℕ∞) + 1) = min ((Extended.child T j).val v) ((K : ℕ∞) + 1)
      by_cases hj : j = left.length + 1
      · subst j
        have hget : (PlaneTree.node (left ++ fill spine (first ++ free) :: right)).children[
            left.length]? = some (fill spine (first ++ free)) := by
          rw [PlaneTree.children_node, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero]
        rw [child_ofPlaneTree left.length hget]
        exact ih hspine v (fun k hk => hu k (List.mem_cons_of_mem _ hk))
      · rw [hchild j hj, child_ofPlaneTree_node_ne left right _ PlaneTree.leaf j hj]

/-- Filling a matching decoration preserves every cap and child label in the window. -/
theorem cappedCylinder_fill (spine : List SpineLayer) (first free : PlaneForest)
    {T : Extended.Tree} (h : Matches spine first T) (A : Finset LocallyFinite.Address)
    (a : LocallyFinite.Address → ℕ∞) (K : LocallyFinite.Address → ℕ)
    (hchild : ∀ u ∈ A, ∀ j ∈ u, j ≤ first.length)
    (hcap : ∀ u ∈ A, K u < first.length) :
    Extended.ofPlaneTree (fill spine (first ++ free)) ∈ Extended.cappedCylinder A a K ↔
      T ∈ Extended.cappedCylinder A a K := by
  unfold Extended.cappedCylinder
  simp only [Set.mem_ofPred_eq]
  exact forall_congr' fun u => forall_congr' fun hu => by
    rw [window_coordinate_fill spine first free h u (K u) (hchild u hu) (hcap u hu)]

/-- The iid residual block event for a specified decoration. -/
def DecorationBlock (spine : List SpineLayer) (first : PlaneForest) {n : ℕ}
    (y : Fin n → ℤ) : Prop :=
  WordBlock (PlaneForest.increments first)
    ((after spine).map (fun d : ℕ => (d : ℤ) - 1) ++ (before spine).map (fun d : ℕ => (d : ℤ) - 1))
    (fun _ => {z | FreeForestWord (before spine ++ PlaneForest.degrees first ++ after spine)
      first.length z}) y

/-- A decoration block reconstructs the decorated tree with its strict maximum at the mark. -/
theorem decorationBlock_fill {spine : List SpineLayer} {first : PlaneForest} {n : ℕ}
    {y : Fin n → ℤ} (hy : DecorationBlock spine first y) :
    ∃ (f : PlaneForest) (k : ℕ), Dominates spine (first ++ f) ∧
      (fill spine (first ++ f)).increments =
        (List.ofFn y ++ [-1 - (List.ofFn y).sum]).rotate k := by
  obtain ⟨l, z, ⟨f, -, hf, hd⟩, hy⟩ := hy
  rw [← hf, ← List.append_assoc] at hy
  have hrot := (fill_word spine first f).2
  refine ⟨f, (PlaneForest.increments first ++ PlaneForest.increments f ++
    (after spine).map step).length, ?_, ?_⟩
  · intro d hm
    rw [List.length_append]
    apply hd d
    simpa only [PlaneForest.degrees_append, List.mem_append, or_assoc, or_left_comm,
      or_comm] using hm
  · rw [hy]
    exact hrot

/-- Two different decorations with the same number of initial children give disjoint blocks. -/
theorem decorationBlock_eq {s s' : List SpineLayer} {first first' : PlaneForest} {n : ℕ}
    {y : Fin n → ℤ} (hc : first.length = first'.length)
    (hw : ∀ (t t' : PlaneTree) (k k' : ℕ),
      t.increments = (List.ofFn y ++ [-1 - (List.ofFn y).sum]).rotate k →
      t'.increments = (List.ofFn y ++ [-1 - (List.ofFn y).sum]).rotate k' → t = t')
    (h : DecorationBlock s first y) (h' : DecorationBlock s' first' y) :
    s = s' ∧ first = first' := by
  obtain ⟨f, k, hd, ht⟩ := decorationBlock_fill h
  obtain ⟨f', k', hd', ht'⟩ := decorationBlock_fill h'
  obtain ⟨he, hrest⟩ := fill_inj_of_dominates hd hd' (hw _ _ k k' ht ht')
  refine ⟨he, ?_⟩
  calc
    first = (first ++ f).take first.length := by simp
    _ = (first' ++ f').take first.length := congrArg (List.take first.length) hrest
    _ = first' := by rw [hc]; simp

private theorem incrementLaw_step_atom (μ : Measure ℕ) (d : ℕ) :
    incrementLaw μ {step d} = μ {d} := by
  rw [incrementLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  congr 1
  ext k
  simp only [Set.mem_preimage, Set.mem_singleton_iff, step]
  omega

private theorem atom_product_degrees (μ : Measure ℕ) (ds : List ℕ) :
    ((ds.map step).map fun x => incrementLaw μ {x}).prod = (ds.map fun d => μ {d}).prod := by
  simp [List.map_map, Function.comp_def, incrementLaw_step_atom]

/-- The iid block limit is the product of the fixed degree masses times the forest limit. -/
theorem decorationBlock_limit {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ γ : ℝ} {L : ℝ → ℝ}
    (hμ : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) (hγpos : 0 < γ)
    (spine : List SpineLayer) (first : PlaneForest) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).real
      {y | DecorationBlock spine first y}) atTop
      (𝓝 (γ * ((PlaneForest.degrees first ++ after spine ++ before spine).map
        fun d => μ {d}).prod.toReal)) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  have h := (wordBlock_limit (incrementLaw μ) (PlaneForest.increments first)
    ((after spine).map step ++ (before spine).map step) _
    (freeForestWord_limit hμ hγ hγpos
      (before spine ++ PlaneForest.degrees first ++ after spine) first.length)).comp
      (tendsto_sub_atTop_nat 1)
  rw [← map_step_degrees first, atom_product_degrees, List.map_append, List.prod_append,
    atom_product_degrees, atom_product_degrees] at h
  simpa only [Function.comp_def, DecorationBlock, map_step_degrees, List.map_append,
    List.prod_append, ENNReal.toReal_mul, mul_assoc, mul_left_comm, mul_comm] using h

/-- The step at a spine layer is determined by the lengths of the side forests. -/
def layerStep (layer : SpineLayer) : SpineStep :=
  ⟨(layer.1.length + 1 + layer.2.length, layer.1.length + 1), by omega⟩

/-- The layer at a given depth, with default `([], [])` beyond the list; only indices below the
number of layers are used. -/
def layerAt (spine : List SpineLayer) (i : ℕ) : SpineLayer :=
  spine[i]?.getD ([], [])

/-- A branch rectangle fixes the consecutive branch coordinates `start, …, start + fs.length - 1`;
the caller supplies `start`, which may be zero. -/
def BranchRect (fs : PlaneForest) (start : ℕ) : Set (ℕ → LocallyFinite.Tree) :=
  (↑(Finset.Ico start (start + fs.length)) : Set ℕ).pi
    (fun j => {((fs[j - start]?).getD PlaneTree.leaf).toLocallyFinite})

/-- Membership in a branch rectangle gives the prescribed tree at every listed offset. -/
theorem mem_branchRect {f : ℕ → LocallyFinite.Tree} {fs : PlaneForest} {start : ℕ} :
    f ∈ BranchRect fs start ↔
      ∀ i : Fin fs.length, f (start + i) = fs[(i : ℕ)].toLocallyFinite := by
  constructor
  · intro h i
    have hi : start + (i : ℕ) ∈ (↑(Finset.Ico start (start + fs.length)) : Set ℕ) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have he := h _ hi
    simpa only [Set.mem_singleton_iff, Nat.add_sub_cancel_left, List.getElem?_eq_getElem i.isLt,
      Option.getD_some] using he
  · intro h j hj
    have hj' := Finset.mem_Ico.mp hj
    let i : Fin fs.length := ⟨j - start, by omega⟩
    have hi : start + (i : ℕ) = j := by dsimp [i]; omega
    have he := h i
    rw [hi] at he
    have hjlt : j - start < fs.length := i.isLt
    simpa only [Set.mem_singleton_iff, List.getElem?_eq_getElem hjlt, Option.getD_some] using he

private theorem measurableSet_branchRect (fs : PlaneForest) (start : ℕ) :
    MeasurableSet (BranchRect fs start) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_singleton _

private theorem prod_range_list {α M : Type*} [CommMonoid M] (l : List α) (x : α) (f : α → M) :
    ∏ i ∈ Finset.range l.length, f (l[i]?.getD x) = (l.map f).prod := by
  rw [← Fin.prod_univ_eq_prod_range, ← List.prod_ofFn]
  apply congrArg List.prod
  rw [← List.ofFn_getElem_eq_map]
  apply congrArg List.ofFn
  funext i
  rw [List.getElem?_eq_getElem i.isLt, Option.getD_some]

private theorem weight_branchRect (μ : Measure ℕ) [IsProbabilityMeasure μ] (fs : PlaneForest)
    (start : ℕ) :
    ∏ j ∈ Finset.Ico start (start + fs.length),
        bienaymeLaw μ {((fs[j - start]?).getD PlaneTree.leaf).toLocallyFinite} =
      (fs.map (PlaneTree.weight fun d => μ {d})).prod := by
  rw [Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel_left, bienaymeLaw_toLocallyFinite]
  exact prod_range_list fs PlaneTree.leaf (PlaneTree.weight fun d => μ {d})

/-- The two side forests are recorded at their original one-based child coordinates. -/
def OffRect (layer : SpineLayer) : Set (ℕ → LocallyFinite.Tree) :=
  BranchRect layer.1 1 ∩ BranchRect layer.2 (layer.1.length + 2)

private theorem measurableSet_offRect (layer : SpineLayer) : MeasurableSet (OffRect layer) :=
  (measurableSet_branchRect _ _).inter (measurableSet_branchRect _ _)

private theorem offRect_mass (μ : Measure ℕ) [IsProbabilityMeasure μ] (layer : SpineLayer) :
    (Measure.infinitePi fun _ : ℕ => bienaymeLaw μ) (OffRect layer) =
      (layer.1.map (PlaneTree.weight fun d => μ {d})).prod *
      (layer.2.map (PlaneTree.weight fun d => μ {d})).prod := by
  let L := Finset.Ico 1 (1 + layer.1.length)
  let R := Finset.Ico (layer.1.length + 2) (layer.1.length + 2 + layer.2.length)
  have hdis : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro j hj hk
    have hl := Finset.mem_Ico.mp hj
    have hr := Finset.mem_Ico.mp hk
    omega
  let atom (j : ℕ) : Set LocallyFinite.Tree :=
    if j ∈ L then {((layer.1[j - 1]?).getD PlaneTree.leaf).toLocallyFinite}
    else {((layer.2[j - (layer.1.length + 2)]?).getD PlaneTree.leaf).toLocallyFinite}
  have he : OffRect layer = (↑(L ∪ R) : Set ℕ).pi atom := by
    ext f
    unfold OffRect BranchRect
    change ((∀ j ∈ L, f j = _) ∧ (∀ j ∈ R, f j = _)) ↔
      ∀ j ∈ L ∪ R, f j ∈ atom j
    constructor
    · rintro ⟨hl, hr⟩ j hj
      dsimp [atom]
      split_ifs with h
      · exact hl j h
      · exact hr j ((Finset.mem_union.mp hj).resolve_left h)
    · intro h
      constructor
      · intro j hj
        simpa [atom, hj] using h j (Finset.mem_union_left _ hj)
      · intro j hj
        have hn : j ∉ L := fun hl => (Finset.disjoint_left.mp hdis) hl hj
        simpa [atom, hn] using h j (Finset.mem_union_right _ hj)
  rw [he, Measure.infinitePi_pi (fun _ : ℕ => bienaymeLaw μ) (s := L ∪ R) (t := atom) (fun j _ => by
    dsimp [atom]
    split <;> exact measurableSet_singleton _), Finset.prod_union hdis]
  congr 1
  · rw [← weight_branchRect μ layer.1 1]
    exact Finset.prod_congr rfl fun j hj => by
      have hL : j ∈ L := hj
      simp only [atom, ite_eq_left hL]
  · rw [← weight_branchRect μ layer.2 (layer.1.length + 2)]
    apply Finset.prod_congr rfl
    intro j hj
    have hn : j ∉ L := fun hl => (Finset.disjoint_left.mp hdis) hl hj
    simp [atom, hn]

/-- The depth, steps, off-spine branches and terminal branches in the input product. -/
abbrev Coordinates :=
  ℕ × (ℕ → SpineStep) × (ℕ → ℕ → LocallyFinite.Tree) × (ℕ → LocallyFinite.Tree)

/-- The cylinder in the input product that specifies a finite decoration. -/
def DecorationRect (s : List SpineLayer) (first : PlaneForest) : Set Coordinates :=
  {s.length} ×ˢ
    ((↑(Finset.range s.length) : Set ℕ).pi (fun k => {layerStep (layerAt s k)}) ×ˢ
    ((↑(Finset.range s.length) : Set ℕ).pi (fun k => OffRect (layerAt s k)) ×ˢ BranchRect first 1))

/-- Every finite decoration cylinder is measurable. -/
theorem measurableSet_decorationRect (s : List SpineLayer) (first : PlaneForest) :
    MeasurableSet (DecorationRect s first) :=
  (measurableSet_singleton _).prod
    ((MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_singleton _).prod
      ((MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_offRect _).prod
        (measurableSet_branchRect _ _)))

private theorem wordDegreeWeight_forest (μ : Measure ℕ) (fs : PlaneForest) :
    ((PlaneForest.degrees fs).map (fun d => μ {d})).prod =
      (fs.map (PlaneTree.weight fun d => μ {d})).prod := by
  rw [← PlaneForest.walkWeight_increments, ← map_step_degrees, walkWeight, List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  change μ {d} = μ {((d : ℤ) - 1 + 1).toNat}
  simp

private theorem wordDegreeWeight_spine (μ : Measure ℕ) (s : List SpineLayer) :
    (((before s ++ after s).map (fun d => μ {d})).prod) =
      (s.map (fun layer =>
        μ {(layerStep layer).val.1} *
        (layer.1.map (PlaneTree.weight fun d => μ {d})).prod *
        (layer.2.map (PlaneTree.weight fun d => μ {d})).prod)).prod := by
  induction s with
  | nil => simp [before, after]
  | cons layer s ih =>
    rcases layer with ⟨l, r⟩
    simp only [before, after, List.cons_append, List.map_cons, List.map_append, List.prod_cons,
      List.prod_append, wordDegreeWeight_forest] at ih ⊢
    rw [← ih]
    change _ = (μ {l.length + 1 + r.length} * _) * _ * _
    ac_rfl

/-- The product mass of specifying all coordinates in a decoration. -/
theorem decorationRect_mass (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) (depthLaw : Measure ℕ)
    (γ : ℝ) (hγ : 0 ≤ γ)
    (hdepth : ∀ k : ℕ, depthLaw {k} = ENNReal.ofReal γ * (offspringMean μ)^k)
    (s : List SpineLayer) (first : PlaneForest) :
    (depthLaw.prod
      ((Measure.infinitePi fun _ : ℕ => (spineStepLaw μ hm0 hmfin).toMeasure).prod
        ((Measure.infinitePi fun _ : ℕ => Measure.infinitePi (fun _ : ℕ => bienaymeLaw μ)).prod
          (Measure.infinitePi fun _ : ℕ => bienaymeLaw μ)))).real (DecorationRect s first) =
      γ * ((PlaneForest.degrees first ++ after s ++ before s).map
        (fun d => μ {d})).prod.toReal := by
  unfold DecorationRect Measure.real
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, hdepth,
    Measure.infinitePi_pi (fun _ : ℕ => (spineStepLaw μ hm0 hmfin).toMeasure)
      (s := Finset.range s.length)
      (t := fun k => {layerStep (layerAt s k)}) (fun _ _ => measurableSet_singleton _),
    Measure.infinitePi_pi (fun _ : ℕ => Measure.infinitePi (fun _ : ℕ => bienaymeLaw μ))
      (s := Finset.range s.length)
      (t := fun k => OffRect (layerAt s k)) (fun _ _ => measurableSet_offRect _)]
  have hterm : (Measure.infinitePi fun _ : ℕ => bienaymeLaw μ) (BranchRect first 1) =
      (first.map (PlaneTree.weight fun d => μ {d})).prod := by
    rw [BranchRect, Measure.infinitePi_pi (fun _ : ℕ => bienaymeLaw μ)
      (s := Finset.Ico 1 (1 + first.length))
      (fun _ _ => measurableSet_singleton _)]
    exact weight_branchRect μ first 1
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    spineStepLaw_apply, offRect_mass, hterm, div_eq_mul_inv]
  have hp : offspringMean μ * (offspringMean μ)⁻¹ = 1 := ENNReal.mul_inv_cancel hm0 hmfin
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  let p := ∏ k ∈ Finset.range s.length, μ {(layerStep (layerAt s k)).val.1}
  let w := ∏ k ∈ Finset.range s.length,
    ((layerAt s k).1.map (PlaneTree.weight fun d => μ {d})).prod *
      ((layerAt s k).2.map (PlaneTree.weight fun d => μ {d})).prod
  let t := (first.map (PlaneTree.weight fun d => μ {d})).prod
  let M := offspringMean μ
  change (ENNReal.ofReal γ * M ^ s.length * ((p * M⁻¹ ^ s.length) * (w * t))).toReal = _
  have hcancel :
      ENNReal.ofReal γ * M ^ s.length * ((p * M⁻¹ ^ s.length) * (w * t)) =
        ENNReal.ofReal γ * (p * w) * t := by
    calc
      _ = ENNReal.ofReal γ * (M ^ s.length * M⁻¹ ^ s.length) * (p * w) * t := by ac_rfl
      _ = _ := by rw [← mul_pow, hp, one_pow, mul_one]
  have hsp : p * w = ((before s ++ after s).map (fun d => μ {d})).prod := by
    unfold p w
    rw [← Finset.prod_mul_distrib, wordDegreeWeight_spine]
    simp only [← mul_assoc]
    exact prod_range_list s ([], []) (fun layer =>
      μ {(layerStep layer).val.1} *
        (layer.1.map (PlaneTree.weight fun d => μ {d})).prod *
        (layer.2.map (PlaneTree.weight fun d => μ {d})).prod)
  rw [hcancel, hsp, show t = ((PlaneForest.degrees first).map (fun d => μ {d})).prod
    from (wordDegreeWeight_forest μ first).symm]
  simp only [List.map_append, List.prod_append, ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ,
    mul_assoc, mul_left_comm, mul_comm]

private theorem child_eq_leaf {T : Extended.Tree} {j : ℕ}
    (hj : ¬ (1 ≤ j ∧ (j : ℕ∞) ≤ Extended.degree T)) : Extended.child T j = Extended.leaf := by
  have hp : Extended.prune T.val = T := Subtype.ext (funext (Extended.prune_val T.property))
  rw [← hp, Extended.child_prune, ite_eq_right]
  exact hj

/-- The root and its three child blocks suffice to establish matching at a spine step. -/
private theorem matches_cons {T : Extended.Tree} {s : List SpineLayer} {first l r : PlaneForest}
    (hd : Extended.degree T = ((l.length + 1 + r.length : ℕ) : ℕ∞))
    (hs : Matches s first (Extended.child T (l.length + 1)))
    (hl : ∀ i : Fin l.length, Extended.child T ((i : ℕ) + 1) = Extended.ofPlaneTree l[i])
    (hr : ∀ i : Fin r.length, Extended.child T (l.length + 2 + (i : ℕ)) =
      Extended.ofPlaneTree r[i]) : Matches ((l, r) :: s) first T := by
  refine ⟨hd, hs, fun j hj => ?_⟩
  let t := PlaneTree.node (l ++ PlaneTree.leaf :: r)
  change Extended.child T j = Extended.child (Extended.ofPlaneTree t) j
  have ht : Extended.degree (Extended.ofPlaneTree t) = Extended.degree T := by
    rw [Extended.degree_ofPlaneTree, hd]
    congr 1
    simp [t, PlaneTree.rootDegree]
    omega
  by_cases hv : 1 ≤ j ∧ j ≤ l.length + 1 + r.length
  · by_cases hleft : j < l.length + 1
    · let i : Fin l.length := ⟨j - 1, by omega⟩
      have hi : (i : ℕ) + 1 = j := by dsimp [i]; omega
      have hg : t.children[(i : ℕ)]? = some l[i] := by
        simp only [t, PlaneTree.children_node, List.getElem?_append_left i.isLt,
          List.getElem?_eq_getElem i.isLt]
        rfl
      rw [← hi, hl, child_ofPlaneTree _ hg]
    · let i : Fin r.length := ⟨j - (l.length + 2), by omega⟩
      have hi : l.length + 2 + (i : ℕ) = j := by dsimp [i]; omega
      have hg : t.children[l.length + 1 + (i : ℕ)]? = some r[i] := by
        simp only [t, PlaneTree.children_node]
        rw [List.getElem?_append_right (by omega),
          show l.length + 1 + (i : ℕ) - l.length = (i : ℕ) + 1 by omega,
          List.getElem?_cons_succ, List.getElem?_eq_getElem i.isLt]
        rfl
      rw [← hi, hr, show l.length + 2 + (i : ℕ) = l.length + 1 + (i : ℕ) + 1 by omega,
        child_ofPlaneTree _ hg]
  · have hbad : ¬ (1 ≤ j ∧ (j : ℕ∞) ≤ Extended.degree T) := by
      intro h
      rw [hd] at h
      exact hv ⟨h.1, by exact_mod_cast h.2⟩
    rw [child_eq_leaf hbad, child_eq_leaf (by rwa [ht])]

/-- The number of vertices before the mark is the spine depth plus its left forest sizes. -/
private theorem before_length (s : List SpineLayer) :
    (before s).length = ∑ i ∈ Finset.range s.length, (1 + PlaneForest.size (layerAt s i).1) := by
  have hsize (fs : PlaneForest) : (PlaneForest.degrees fs).length = PlaneForest.size fs := by
    simp [PlaneForest.degrees, PlaneForest.size, List.map_map, Function.comp_def]
  induction s with
  | nil => simp [before]
  | cons layer s ih =>
    rcases layer with ⟨l, r⟩
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [layerAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    change (before ((l, r) :: s)).length =
      (∑ k ∈ Finset.range s.length, (1 + PlaneForest.size (layerAt s k).1)) +
        (1 + PlaneForest.size l)
    rw [← ih]
    simp [before, hsize, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- A finite list of branch coordinates can be recorded whenever the trees there are finite. -/
private theorem exists_branchRect (f : ℕ → LocallyFinite.Tree) (start k : ℕ)
    (hf : ∀ i, FiniteVertices (f i)) :
    ∃ fs : PlaneForest, fs.length = k ∧ f ∈ BranchRect fs start := by
  classical
  choose trees htrees using fun j => (exists_toLocallyFinite_iff (f j)).mpr (hf j)
  let fs := List.ofFn (fun i : Fin k => trees (start + i))
  refine ⟨fs, List.length_ofFn, mem_branchRect.mpr ?_⟩
  intro i
  simp only [fs, List.getElem_ofFn]
  exact (htrees _).symm

/-- Specifying the same coordinates with lists of equal length fixes the same forests. -/
private theorem branchRect_eq {f : ℕ → LocallyFinite.Tree} {l r : PlaneForest} {start : ℕ}
    (hl : f ∈ BranchRect l start) (hr : f ∈ BranchRect r start) (h : l.length = r.length) :
    l = r := by
  apply List.ext_getElem h
  intro i hi hj
  exact PlaneTree.toLocallyFinite_injective
    ((mem_branchRect.mp hl ⟨i, hi⟩).symm.trans (mem_branchRect.mp hr ⟨i, hj⟩))

/-- Filling with just the initial terminal children realizes the same finite decoration. -/
theorem matches_fill (s : List SpineLayer) (first : PlaneForest) :
    Matches s first (Extended.ofPlaneTree (fill s first)) := by
  induction s with
  | nil =>
    refine ⟨by simp [fill, PlaneTree.rootDegree], fun i => ?_⟩
    apply child_ofPlaneTree
    simp only [fill, PlaneTree.children_node, List.getElem?_eq_getElem i.isLt]
    rfl
  | cons layer s ih =>
    rcases layer with ⟨l, r⟩
    refine ⟨?_, ?_, fun j hj => child_ofPlaneTree_node_ne _ _ _ _ _ hj⟩
    · rw [fill, Extended.degree_ofPlaneTree]
      congr 1
      simp [PlaneTree.rootDegree]
      omega
    · have hg : (PlaneTree.node (l ++ fill s first :: r)).children[l.length]? =
          some (fill s first) := by
        rw [PlaneTree.children_node, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero]
      rw [fill, child_ofPlaneTree _ hg]
      exact ih

/-- The input rectangle fixes depth and all steps and side-branch rows below that depth. -/
theorem decorationRect_data {s : List SpineLayer} {first : PlaneForest} {z : Coordinates}
    (h : z ∈ DecorationRect s first) :
    z.1 = s.length ∧ (∀ k < s.length, z.2.1 k = layerStep (layerAt s k)) ∧
      (∀ k < s.length, z.2.2.1 k ∈ OffRect (layerAt s k)) ∧ z.2.2.2 ∈ BranchRect first 1 := by
  exact ⟨h.1, fun k hk => h.2.1 k (Finset.mem_range.mpr hk),
    fun k hk => h.2.2.1 k (Finset.mem_range.mpr hk), h.2.2.2⟩

/-- If every branch is finite, the input lies in the rectangle of a finite decoration. -/
theorem exists_decorationRect (z : Coordinates) (q : ℕ)
    (hoff : ∀ r j, FiniteVertices (z.2.2.1 r j)) (hterm : ∀ j, FiniteVertices (z.2.2.2 j)) :
    ∃ s first, first.length = q ∧ z ∈ DecorationRect s first := by
  classical
  have hrow (k : ℕ) :
      ∃ l r : PlaneForest, layerStep (l, r) = z.2.1 k ∧ z.2.2.1 k ∈ OffRect (l, r) := by
    obtain ⟨l, hl, hmem⟩ := exists_branchRect (z.2.2.1 k) 1 ((z.2.1 k).val.2 - 1) (hoff k)
    obtain ⟨r, hr, hmem'⟩ := exists_branchRect (z.2.2.1 k) (l.length + 2)
      ((z.2.1 k).val.1 - (z.2.1 k).val.2) (hoff k)
    refine ⟨l, r, ?_, hmem, hmem'⟩
    apply Subtype.ext
    have hv := (z.2.1 k).property
    change (l.length + 1 + r.length, l.length + 1) = (z.2.1 k).val
    apply Prod.ext <;> simp only [hl, hr] <;> omega
  choose l r hstep hrow using hrow
  obtain ⟨first, hlen, hlast⟩ := exists_branchRect z.2.2.2 1 q hterm
  let s := List.ofFn (fun k : Fin z.1 => (l k, r k))
  have hlen' : s.length = z.1 := List.length_ofFn
  have hval (k : ℕ) (hk : k < s.length) : layerAt s k = (l k, r k) := by
    simp only [layerAt, List.getElem?_eq_getElem hk, Option.getD_some, s, List.getElem_ofFn]
  refine ⟨s, first, hlen, hlen'.symm, ?_, ?_, hlast⟩
  · intro k hk
    change z.2.1 k = layerStep (layerAt s k)
    rw [hval k (Finset.mem_range.mp hk), hstep]
  · intro k hk
    change z.2.2.1 k ∈ OffRect (layerAt s k)
    rw [hval k (Finset.mem_range.mp hk)]
    exact hrow k

/-- Rectangles for distinct finite decorations with the same initial child count are disjoint. -/
theorem decorationRect_eq {s s' : List SpineLayer} {first first' : PlaneForest} {z : Coordinates}
    (hc : first.length = first'.length)
    (h : z ∈ DecorationRect s first) (h' : z ∈ DecorationRect s' first') :
    s = s' ∧ first = first' := by
  obtain ⟨hd, hs, hf, ht⟩ := decorationRect_data h
  obtain ⟨hd', hs', hf', ht'⟩ := decorationRect_data h'
  refine ⟨?_, branchRect_eq ht ht' hc⟩
  apply List.ext_getElem (hd.symm.trans hd')
  intro k hk hk'
  have he := (hs k hk).symm.trans (hs' k hk')
  have hl := congrArg (fun x : SpineStep => x.val.2) he
  have hr := congrArg (fun x : SpineStep => x.val.1) he
  change (layerAt s k).1.length + 1 = (layerAt s' k).1.length + 1 at hl
  change (layerAt s k).1.length + 1 + (layerAt s k).2.length =
    (layerAt s' k).1.length + 1 + (layerAt s' k).2.length at hr
  have hl' : (layerAt s k).1.length = (layerAt s' k).1.length := by omega
  have hr' : (layerAt s k).2.length = (layerAt s' k).2.length := by omega
  have hrow := hf k hk
  have hrow' := hf' k hk'
  have heqL := branchRect_eq hrow.1 hrow'.1 hl'
  have heqR := branchRect_eq (hl' ▸ hrow.2) hrow'.2 hr'
  simpa only [layerAt, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', Option.getD_some]
    using Prod.ext heqL heqR

/-- The rectangle's depth and left trees give the DFS index of its terminal vertex. -/
theorem before_eq_input_index {s : List SpineLayer} {first : PlaneForest} {z : Coordinates}
    (h : z ∈ DecorationRect s first) :
    (before s).length = ∑ r ∈ Finset.range z.1, (1 + ∑ j ∈ Finset.Ico 1 (z.2.1 r).val.2,
      {u | LocallyFinite.Present (z.2.2.1 r j) u}.ncard) := by
  obtain ⟨hd, hs, hf, _⟩ := decorationRect_data h
  rw [before_length, hd]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hs k (Finset.mem_range.mp hk)]
  congr 1
  let l := (layerAt s k).1
  change PlaneForest.size l = ∑ j ∈ Finset.Ico 1 (l.length + 1),
    {u | LocallyFinite.Present (z.2.2.1 k j) u}.ncard
  have hL := mem_branchRect.mp (hf k (Finset.mem_range.mp hk)).1
  rw [Finset.sum_Ico_eq_sum_range, show l.length + 1 - 1 = l.length by omega,
    ← Fin.sum_univ_eq_sum_range]
  simp only [PlaneForest.size]
  rw [← List.ofFn_getElem_eq_map l PlaneTree.size, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  rw [hL i, ncard_present_toLocallyFinite]

/-- Matching the terminal subtree and each spine layer gives matching at the root. -/
theorem matches_of_spine (s : List SpineLayer) (first : PlaneForest) (T : ℕ → Extended.Tree)
    (hterm : Matches [] first (T s.length))
    (hstep : ∀ k < s.length, let l := (layerAt s k).1; let r := (layerAt s k).2
      Extended.degree (T k) = ((l.length + 1 + r.length : ℕ) : ℕ∞) ∧
      Extended.child (T k) (l.length + 1) = T (k + 1) ∧
      (∀ i : Fin l.length, Extended.child (T k) ((i : ℕ) + 1) = Extended.ofPlaneTree l[i]) ∧
      (∀ i : Fin r.length, Extended.child (T k) (l.length + 2 + (i : ℕ)) =
        Extended.ofPlaneTree r[i])) :
    Matches s first (T 0) := by
  induction s generalizing T with
  | nil => exact hterm
  | cons layer s ih =>
    rcases layer with ⟨l, r⟩
    obtain ⟨hd, hs, hl, hr⟩ := hstep 0 (by simp)
    apply matches_cons hd _ hl hr
    rw [hs]
    apply ih (fun n => T (n + 1)) hterm
    intro k hk
    simpa only [layerAt, List.getElem?_cons_succ] using
      hstep (k + 1) (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hk)

end BGW.Spine.CondensationTreeAux
