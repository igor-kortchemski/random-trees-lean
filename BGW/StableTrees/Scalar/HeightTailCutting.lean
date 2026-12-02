/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.GenerationSizeBias
public import BGW.StableTrees.Scalar.WalkMinimumTail
public import BGW.StableTrees.Scalar.ForestBounds
public import BGW.StableTrees.Survival
import all BGW.StableTrees.Scalar.HeightTailCuttingAux

/-!
# Scalar height-tail cutting

Generalized inverse normalizers, forest-size majorants, survival asymptotics, and cutting bounds
for size-conditioned trees with bounded branching off high vertices.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology


namespace BGW.StableTrees.Scalar.HeightTailCutAux

open BGW BGW.PlaneTree BGW.Spine BGW.LocallyFinite BGW.StableTrees BGW.StableTrees.Scalar
open BGW.StableTrees.Survival

private theorem vertex_length_lt_size {t : PlaneTree} {v : List ℕ}
    (hv : t.IsVertex v) : v.length < t.size := by
  induction t generalizing v with
  | node cs ih =>
    cases v with
    | nil => simp
    | cons i v =>
      obtain ⟨s, hs, hv⟩ := (isVertex_append_iff (node cs) [i] v).mp (by simpa using hv)
      have hs' : cs[i]? = some s := by simpa [PlaneTree.fringe?] using hs
      have hmem : s ∈ cs := List.mem_of_getElem? hs'
      have hlt := ih s hmem hv
      have hsle : s.size ≤ (cs.map PlaneTree.size).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hmem)
      rw [PlaneTree.size_node]
      simp only [List.length_cons]
      omega

private theorem card_vertices_length (t : PlaneTree) (g : ℕ) :
    (t.vertices.toFinset.filter fun v => v.length = g).card = t.generationSize g := by
  have hcard := List.toFinset_card_of_nodup ((nodup_vertices t).filter
    (fun v => decide (v.length = g)))
  have hfin : (t.vertices.filter fun v => decide (v.length = g)).toFinset =
      t.vertices.toFinset.filter (fun v => v.length = g) := by
    ext v
    simp
  rw [← hfin]
  simpa only [PlaneTree.generationSize] using hcard.trans List.countP_eq_length_filter.symm

private theorem generationSize_fringe_le {t s : PlaneTree} {u : List ℕ} {g : ℕ}
    (hs : t.fringe? u = some s) : s.generationSize g ≤ t.generationSize (u.length + g) := by
  rw [← card_vertices_length, ← card_vertices_length]
  apply Finset.card_le_card_of_injOn (fun w => u ++ w)
  · intro w hw
    change w ∈ s.vertices.toFinset.filter (fun v => v.length = g) at hw
    change u ++ w ∈ t.vertices.toFinset.filter (fun v => v.length = u.length + g)
    rw [Finset.mem_filter] at hw ⊢
    have hwv : s.IsVertex w := (mem_vertices_iff s w).mp (List.mem_toFinset.mp hw.1)
    exact ⟨List.mem_toFinset.mpr ((mem_vertices_iff t (u ++ w)).mpr
      ((isVertex_append_iff t u w).mpr ⟨s, hs, hwv⟩)), by simp [hw.2]⟩
  · intro a _ b _ hab
    exact List.append_cancel_left hab

private theorem generationSize_graft (t s : PlaneTree) (v : List ℕ) :
    (t.graft v s).generationSize v.length = (t.cut v).generationSize v.length := by
  induction v generalizing t with
  | nil => simp [cut]
  | cons i w ih =>
    cases t with
    | node ts =>
      simp only [List.length_cons, graft_cons, cut, generationSize_node_succ]
      have aux : ∀ (us : List PlaneTree) (j : ℕ),
          (((us.modify j fun r => r.graft w s).map fun r =>
            r.generationSize w.length).sum) =
          (((us.modify j fun r => r.graft w PlaneTree.leaf).map fun r =>
            r.generationSize w.length).sum) := by
        intro us j
        induction us generalizing j with
        | nil => simp
        | cons r us ihlist =>
          cases j with
          | zero => simpa [cut] using ih r
          | succ j =>
            change r.generationSize w.length + (((us.modify j fun r => r.graft w s).map
              fun r => r.generationSize w.length).sum) = r.generationSize w.length +
                (((us.modify j fun r => r.graft w PlaneTree.leaf).map
                  fun r => r.generationSize w.length).sum)
            rw [ihlist]
      simpa only [children_node] using aux ts i

private theorem graft_append (t s r : PlaneTree) (u w : List ℕ) :
    (t.graft u s).graft (u ++ w) r = t.graft u (s.graft w r) := by
  induction u generalizing t with
  | nil => simp [PlaneTree.graft]
  | cons i u ih =>
    cases t with
    | node ts =>
      simp only [List.cons_append, graft_cons, children_node]
      rw [List.modify_modify_eq]
      apply congrArg PlaneTree.node
      apply congrArg (fun F : PlaneTree → PlaneTree => ts.modify i F)
      funext z
      exact ih z

private noncomputable def pointedSplitEquiv (g₁ g₂ : ℕ) :
    LeafPointedAtHeight (g₁ + g₂) ≃ LeafPointedAtHeight g₁ × LeafPointedAtHeight g₂ where
  toFun p := by
    rcases p with ⟨⟨t, v⟩, hv, hlen⟩
    change t.IsLeaf v at hv
    change v.length = g₁ + g₂ at hlen
    let u := v.take g₁
    let w := v.drop g₁
    have hu : t.IsVertex u := by
      apply IsVertex.prefix (v := w)
      simpa [u, w] using hv.isVertex
    let s := (t.fringe? u).getD PlaneTree.leaf
    have hfr : t.fringe? u = some s := by
      obtain ⟨r, hr⟩ := hu
      simp [s, hr]
    have hsw : s.IsLeaf w := by
      rw [PlaneTree.IsLeaf] at hv ⊢
      have hv' : t.fringe? (u ++ w) = some PlaneTree.leaf := by simpa [u, w] using hv
      rw [fringe?_append, hfr] at hv'
      exact hv'
    have hulen : u.length = g₁ := by
      dsimp [u]
      rw [List.length_take_of_le (by omega : g₁ ≤ v.length)]
    have hwlen : w.length = g₂ := by
      dsimp [w]
      rw [List.length_drop]
      omega
    exact (⟨⟨t.cut u, u⟩, isLeaf_cut hu, hulen⟩, ⟨⟨s, w⟩, hsw, hwlen⟩)
  invFun z := by
    rcases z with ⟨⟨⟨t, u⟩, hu, hulen⟩, ⟨⟨s, w⟩, hw, hwlen⟩⟩
    change t.IsLeaf u at hu
    change u.length = g₁ at hulen
    change s.IsLeaf w at hw
    change w.length = g₂ at hwlen
    refine ⟨((t.graft u s), u ++ w), ?_, ?_⟩
    · rw [PlaneTree.IsLeaf, fringe?_append, fringe?_graft hu.isVertex]
      simpa only [PlaneTree.IsLeaf, Option.bind_some] using hw
    · simp [hulen, hwlen]
  left_inv p := by
    rcases p with ⟨⟨t, v⟩, hv, hlen⟩
    change t.IsLeaf v at hv
    change v.length = g₁ + g₂ at hlen
    let u := v.take g₁
    let w := v.drop g₁
    have hu : t.IsVertex u := by
      apply IsVertex.prefix (v := w)
      simpa [u, w] using hv.isVertex
    let s := (t.fringe? u).getD PlaneTree.leaf
    have hfr : t.fringe? u = some s := by
      obtain ⟨r, hr⟩ := hu
      simp [s, hr]
    apply Subtype.ext
    apply Prod.ext
    · change (t.cut u).graft u s = t
      exact graft_cut hfr
    · change u ++ w = v
      exact List.take_append_drop g₁ v
  right_inv z := by
    rcases z with ⟨⟨⟨t, u⟩, hu, hulen⟩, ⟨⟨s, w⟩, hw, hwlen⟩⟩
    change t.IsLeaf u at hu
    change u.length = g₁ at hulen
    change s.IsLeaf w at hw
    change w.length = g₂ at hwlen
    have htu : (u ++ w).take g₁ = u := by
      simp [← hulen, List.take_left']
    have hdw : (u ++ w).drop g₁ = w := by
      simp [← hulen, List.drop_left']
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · change (t.graft u s).cut ((u ++ w).take g₁) = t
        rw [htu, cut, graft_graft, graft_fringe hu]
      · exact htu
    · apply Subtype.ext
      apply Prod.ext
      · change ((t.graft u s).fringe? ((u ++ w).take g₁)).getD PlaneTree.leaf = s
        rw [htu, fringe?_graft hu.isVertex]
        rfl
      · exact hdw

private def fullTree {g₁ g₂ : ℕ} (L : LeafPointedAtHeight g₁) (U : LeafPointedAtHeight g₂)
    (r : PlaneTree) : PlaneTree :=
  L.1.1.graft L.1.2 (U.1.1.graft U.1.2 r)

private theorem graft_eq_fullTree {g₁ g₂ : ℕ} (L : LeafPointedAtHeight g₁)
    (U : LeafPointedAtHeight g₂) (r : PlaneTree) :
    ((pointedSplitEquiv g₁ g₂).symm (L, U)).1.1.graft
      ((pointedSplitEquiv g₁ g₂).symm (L, U)).1.2 r = fullTree L U r := by
  rcases L with ⟨⟨t, u⟩, hu, hulen⟩
  rcases U with ⟨⟨s, w⟩, hw, hwlen⟩
  change t.IsLeaf u at hu
  change u.length = g₁ at hulen
  change s.IsLeaf w at hw
  change w.length = g₂ at hwlen
  exact graft_append t s r u w

private theorem pointedWeight_symm {g₁ g₂ : ℕ} (μ : PMF ℕ) (L : LeafPointedAtHeight g₁)
    (U : LeafPointedAtHeight g₂) :
    pointedWeight μ ((pointedSplitEquiv g₁ g₂).symm (L, U)).1.1
      ((pointedSplitEquiv g₁ g₂).symm (L, U)).1.2 =
        pointedWeight μ L.1.1 L.1.2 * pointedWeight μ U.1.1 U.1.2 := by
  rcases L with ⟨⟨t, u⟩, hu, hulen⟩
  rcases U with ⟨⟨s, w⟩, hw, hwlen⟩
  change t.IsLeaf u at hu
  change u.length = g₁ at hulen
  change s.IsLeaf w at hw
  change w.length = g₂ at hwlen
  change pointedWeight μ (t.graft u s) (u ++ w) = pointedWeight μ t u * pointedWeight μ s w
  rw [pointedWeight_split μ (fringe?_graft hu.isVertex s), cut, graft_graft, graft_fringe hu]

private theorem pointedSplitEquiv_symm_address {g₁ g₂ : ℕ}
    (L : LeafPointedAtHeight g₁) (U : LeafPointedAtHeight g₂) :
    ((pointedSplitEquiv g₁ g₂).symm (L, U)).1.2 = L.1.2 ++ U.1.2 := by
  rcases L with ⟨⟨t, u⟩, hu, hulen⟩
  rcases U with ⟨⟨s, w⟩, hw, hwlen⟩
  rfl

private def cuttingObservable (n g m : ℕ) (t : PlaneTree) (v : List ℕ) (s : PlaneTree) :
    ℝ≥0∞ :=
  if (t.graft v s).size = n ∧ branchingOff (t.graft v s) v ≤ m then
    ((t.graft v s).generationSize g : ℝ≥0∞)⁻¹ else 0

private theorem tsum_weight_event_aux (μ : PMF ℕ) (A : Set PlaneTree) :
    (∑' t : PlaneTree, A.indicator (weight μ) t) =
      bienaymeLaw μ.toMeasure (PlaneTree.toLocallyFinite '' A) := by
  classical
  have hcount : (PlaneTree.toLocallyFinite '' A).Countable := (Set.to_countable A).image _
  have hA : MeasurableSet (PlaneTree.toLocallyFinite '' A) := hcount.measurableSet
  have hmem (t : PlaneTree) : t.toLocallyFinite ∈ PlaneTree.toLocallyFinite '' A ↔ t ∈ A := by
    constructor
    · rintro ⟨u, hu, hut⟩
      simpa only [PlaneTree.toLocallyFinite_injective hut] using hu
    · exact fun ht => ⟨t, ht, rfl⟩
  have hrestrict : bienaymeLaw μ.toMeasure (PlaneTree.toLocallyFinite '' A) =
      (bienaymeLaw μ.toMeasure).restrict {T | FiniteVertices T}
        (PlaneTree.toLocallyFinite '' A) := by
    rw [Measure.restrict_apply hA]
    exact congrArg (bienaymeLaw μ.toMeasure) (Set.inter_eq_left.mpr (by
      rintro T ⟨t, ht, rfl⟩
      exact t.finiteVertices_toLocallyFinite)).symm
  rw [hrestrict, bienaymeLaw_restrict_finiteVertices, Measure.sum_apply _ hA]
  apply tsum_congr
  intro t
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  by_cases ht : t ∈ A <;>
    simp [Set.indicator, hmem t, ht, PMF.toMeasure_apply_singleton]

private theorem numerator_le_joint (μ : PMF ℕ) (n g m : ℕ) :
    (∑' t : PlaneTree, {t : PlaneTree | t.size = n ∧
      (g ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, branchingOff t v ≤ m)}.indicator
        (weight μ) t) ≤
      ∑' τ : PlaneTree, weight μ τ *
        ∑ v ∈ τ.vertices.toFinset.filter (fun v => v.length = g),
          cuttingObservable n g m (τ.cut v) v ((τ.fringe? v).getD PlaneTree.leaf) := by
  apply ENNReal.tsum_le_tsum
  intro t
  by_cases ht : t ∈ {t : PlaneTree | t.size = n ∧
    (g ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, branchingOff t v ≤ m)}
  · rw [Set.indicator_of_mem ht]
    have hgen : 0 < t.generationSize g := (generationSize_pos_iff t g).mpr ht.2.1
    have hsum : (∑ v ∈ t.vertices.toFinset.filter (fun v => v.length = g),
        cuttingObservable n g m (t.cut v) v ((t.fringe? v).getD PlaneTree.leaf)) = 1 := by
      calc
        _ = ∑ _v ∈ t.vertices.toFinset.filter (fun v => v.length = g),
            (t.generationSize g : ℝ≥0∞)⁻¹ := by
          apply Finset.sum_congr rfl
          intro v hv
          obtain ⟨r, hr⟩ := (mem_vertices_iff t v).mp (List.mem_toFinset.mp
            (Finset.mem_filter.mp hv).1)
          rw [show (t.fringe? v).getD PlaneTree.leaf = r by simp [hr]]
          unfold cuttingObservable
          rw [graft_cut hr]
          simp only [ht.1, ht.2.2 v (List.mem_toFinset.mp
            (Finset.mem_filter.mp hv).1), and_self, ite_true]
        _ = 1 := by
          rw [Finset.sum_const, card_vertices_length, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (by exact_mod_cast Nat.ne_of_gt hgen)
            (ENNReal.natCast_ne_top _)
    simp only [hsum, mul_one]
    exact le_rfl
  · rw [Set.indicator_of_notMem ht]
    exact bot_le

private theorem degreeAt_graft_of_take_lt {t s : PlaneTree} {u : List ℕ}
    (hu : t.IsVertex u) {l : ℕ} (hl : l < u.length) :
    (t.graft u s).degreeAt (u.take l) = t.degreeAt (u.take l) := by
  induction u generalizing t l with
  | nil => simp at hl
  | cons i u ih =>
    cases t with
    | node ts =>
      have hi : (node ts).IsVertex [i] := IsVertex.prefix (u := [i]) (v := u) hu
      obtain ⟨r, hr⟩ := hi
      have hc : ts[i]? = some r := by simpa [PlaneTree.fringe?] using hr
      cases l with
      | zero => simp [degreeAt, graft_cons]
      | succ l =>
        have hu' : r.IsVertex u := by
          obtain ⟨a, ha⟩ := hu
          rw [fringe?_node_cons, hc] at ha
          exact ⟨a, ha⟩
        have hl' : l < u.length := by simpa using hl
        simp only [List.take_succ_cons, degreeAt, graft_cons, children_node,
          fringe?_node_cons, List.getElem?_modify_eq, hc]
        simp only [Option.map, Option.bind]
        change (r.graft u s).degreeAt (u.take l) = r.degreeAt (u.take l)
        exact ih hu' hl' 

private theorem graft_size_eq_of_eq {F T V N G Q U : ℕ}
    (hF : F + 1 = T + V) (hQ : Q = N - (V + G)) (hU : U = G)
    (hGT : G < T) (hFN : F = N) : T = 1 + U + Q := by
  subst U
  subst F
  have hle : V + G ≤ N := by omega
  rw [hQ]
  omega

private theorem lowerSum_le {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (f : ℕ → ℝ≥0∞)
    (hf : ∀ ℓ q : ℕ, forestWeight μ ℓ q ≤ f ℓ)
    (n g₁ g₂ m : ℕ) (U : LeafPointedAtHeight g₂) (r : PlaneTree) :
    (∑' L : LeafPointedAtHeight g₁,
      if (fullTree L U r).size = n ∧
          branchingOff (fullTree L U r) (L.1.2 ++ U.1.2) ≤ m then
        pointedWeight μ L.1.1 L.1.2 *
          ((fullTree L U r).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹ else 0) ≤
      (U.1.1.generationSize g₂ : ℝ≥0∞)⁻¹ *
        ∑' k : ℕ, spineBranchingLaw μ h.critical g₁ {k} * f k *
          (if k ≤ m then 1 else 0) := by
  let q := n - ((U.1.1.graft U.1.2 r).size + g₁)
  let cap : ℕ → ℝ≥0∞ := fun k => if k ≤ m then 1 else 0
  have hterm (L : LeafPointedAtHeight g₁) :
      (if (fullTree L U r).size = n ∧
          branchingOff (fullTree L U r) (L.1.2 ++ U.1.2) ≤ m then
        pointedWeight μ L.1.1 L.1.2 *
          ((fullTree L U r).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹ else 0) ≤
        (U.1.1.generationSize g₂ : ℝ≥0∞)⁻¹ *
          (if L.1.1.size = 1 + g₁ + q then
            pointedWeight μ L.1.1 L.1.2 * cap (branchingOff L.1.1 L.1.2) else 0) := by
    by_cases hE : (fullTree L U r).size = n ∧
          branchingOff (fullTree L U r) (L.1.2 ++ U.1.2) ≤ m
    · rcases L with ⟨⟨t, u⟩, hu, hulen⟩
      rcases U with ⟨⟨s, w⟩, hw, hwlen⟩
      change t.IsLeaf u at hu
      change u.length = g₁ at hulen
      change s.IsLeaf w at hw
      change w.length = g₂ at hwlen
      change (t.graft u (s.graft w r)).size = n ∧
        (t.graft u (s.graft w r)).branchingOff (u ++ w) ≤ m at hE
      dsimp only [fullTree]
      simp only [hE, true_and, ite_true]
      let V := s.graft w r
      let T := t.graft u s
      have hv : T.IsLeaf (u ++ w) := by
        dsimp [T]
        rw [PlaneTree.IsLeaf, fringe?_append, fringe?_graft hu.isVertex]
        simpa only [PlaneTree.IsLeaf, Option.bind_some] using hw
      have hcut : (T.graft (u ++ w) r).cut (u ++ w) = T := by
        rw [cut, graft_graft, graft_fringe hv]
      have huS : T.fringe? u = some s := fringe?_graft hu.isVertex s
      have hgen : s.generationSize w.length ≤
          (t.graft u V).generationSize (u.length + w.length) := by
        have hcomp := generationSize_fringe_le (g := w.length) huS
        have hnest := graft_append t s r u w
        have hfull : (t.graft u V).generationSize (u ++ w).length =
            T.generationSize (u ++ w).length := by
          rw [← hnest]
          change (T.graft (u ++ w) r).generationSize (u ++ w).length =
            T.generationSize (u ++ w).length
          rw [generationSize_graft]
          rw [cut, graft_fringe hv]
        calc
          s.generationSize w.length ≤ T.generationSize (u.length + w.length) := hcomp
          _ = T.generationSize (u ++ w).length := by rw [List.length_append]
          _ = (t.graft u V).generationSize (u ++ w).length := hfull.symm
          _ = (t.graft u V).generationSize (u.length + w.length) := by rw [List.length_append]
      have hbranch : branchingOff (t.graft u V) (u ++ w) =
          branchingOff t u + branchingOff V w := by
        have hb := branchingOff_append (t := t.graft u V) (s := V)
          (u := u) (v := w) (fringe?_graft hu.isVertex V)
        have hdegree : ∀ l ∈ List.range u.length,
            (t.graft u V).degreeAt (u.take l) = t.degreeAt (u.take l) := by
          intro l hl
          exact degreeAt_graft_of_take_lt hu.isVertex (List.mem_range.mp hl)
        rw [hb]
        apply congrArg (fun x => x + branchingOff V w)
        unfold branchingOff
        apply congrArg List.sum
        apply List.map_congr_left
        intro l hl
        exact congrArg (fun z : ℕ => z - 1) (hdegree l hl)
      have hsize := size_graft_of_isLeaf hu V
      have ht : t.size = 1 + g₁ + q := by
        have htmin := vertex_length_lt_size hu.isVertex
        have hsize' : (t.graft u V).size + 1 = t.size + (s.graft w r).size := by
          simpa only [V] using hsize
        have hq : q = n - ((s.graft w r).size + g₁) := rfl
        simpa only [hulen] using
          (graft_size_eq_of_eq (U := u.length) hsize' hq hulen (by omega) hE.1)
      rw [ite_eq_left ht]
      have hM : branchingOff t u ≤ m := by
        have hMfull : (t.graft u V).branchingOff (u ++ w) ≤ m := hE.2
        rw [hbranch] at hMfull
        omega
      have hcap : cap (branchingOff t u) = 1 := by
        simp only [cap, hM, ite_true]
      rw [hcap, mul_one]
      have hinv : ((t.graft u V).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹ ≤
          (s.generationSize g₂ : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.inv_le_inv]
        exact_mod_cast (by simpa [hulen, hwlen] using hgen)
      calc
        pointedWeight μ t u * ((t.graft u V).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹ ≤
            pointedWeight μ t u * (s.generationSize g₂ : ℝ≥0∞)⁻¹ :=
          mul_le_mul_of_nonneg_left (by simpa [hulen, hwlen] using hinv) bot_le
        _ = (s.generationSize g₂ : ℝ≥0∞)⁻¹ * pointedWeight μ t u := mul_comm _ _
    · simp only [hE, ite_false]
      exact bot_le
  calc
    _ ≤ ∑' L : LeafPointedAtHeight g₁, (U.1.1.generationSize g₂ : ℝ≥0∞)⁻¹ *
        (if L.1.1.size = 1 + g₁ + q then
          pointedWeight μ L.1.1 L.1.2 * cap (branchingOff L.1.1 L.1.2) else 0) :=
      ENNReal.tsum_le_tsum hterm
    _ = (U.1.1.generationSize g₂ : ℝ≥0∞)⁻¹ *
        ∑' L : LeafPointedAtHeight g₁,
          (if L.1.1.size = 1 + g₁ + q then
            pointedWeight μ L.1.1 L.1.2 * cap (branchingOff L.1.1 L.1.2) else 0) := by
      rw [ENNReal.tsum_mul_left]
    _ = (U.1.1.generationSize g₂ : ℝ≥0∞)⁻¹ *
        ∑' k : ℕ, spineBranchingLaw μ h.critical g₁ {k} * forestWeight μ k q * cap k := by
      rw [tsum_pointedWeight_size_eq μ h.critical g₁ q cap]
    _ ≤ (U.1.1.generationSize g₂ : ℝ≥0∞)⁻¹ *
        ∑' k : ℕ, spineBranchingLaw μ h.critical g₁ {k} * f k * cap k := by
      gcongr with k
      exact hf k q
    _ = _ := by rfl

/-- The cutting bound in the same discrete form as the exact-size spine identity. -/
private theorem exactSizeHeight_branchingOff_le_cutting_aux {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (f : ℕ → ℝ≥0∞)
    (hf : ∀ ℓ q : ℕ, forestWeight μ ℓ q ≤ f ℓ)
    (n g₁ g₂ m : ℕ) :
    (∑' t : PlaneTree, {t : PlaneTree | t.size = n ∧
      (g₁ + g₂ ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, branchingOff t v ≤ m)}.indicator
        (weight μ) t) ≤
      ENNReal.ofReal (survivalProb μ g₂) *
        ∫⁻ k : ℕ, (if k ≤ m then f k else 0) ∂spineBranchingLaw μ h.critical g₁ := by
  classical
  have hm : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure = 1 := by
    rw [← LocallyFinite.offspringMean]
    exact (isCritical_iff_offspringMean_eq_one μ).mp h.critical
  have hne : μ.toMeasure {1} ≠ 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ 1 (measurableSet_singleton 1)] using
      h.nondegenerate
  have hfin : bienaymeLaw μ.toMeasure {T | FiniteVertices T} = 1 :=
    LocallyFinite.bienaymeLaw_finiteVertices_eq_one μ.toMeasure hm.le hne
  have hsum : ∑' r : PlaneTree, weight μ r = 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using
      LocallyFinite.tsum_weight_eq_one μ.toMeasure hm.le hne
  let I := ∑' k : ℕ, spineBranchingLaw μ h.critical g₁ {k} * f k * (if k ≤ m then 1 else 0)
  have hI : I = ∫⁻ k : ℕ, (if k ≤ m then f k else 0)
      ∂spineBranchingLaw μ h.critical g₁ := by
    dsimp [I]
    rw [lintegral_countable']
    apply tsum_congr
    intro k
    by_cases hk : k ≤ m <;> simp [hk, mul_comm]
  let J : LeafPointedAtHeight g₁ → LeafPointedAtHeight g₂ → ℝ≥0∞ := fun L U =>
    pointedWeight μ L.1.1 L.1.2 * pointedWeight μ U.1.1 U.1.2 *
      ∑' r : PlaneTree, weight μ r *
        (if (fullTree L U r).size = n ∧
            branchingOff (fullTree L U r) (L.1.2 ++ U.1.2) ≤ m then
          ((fullTree L U r).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹ else 0)
  rw [← hI]
  calc
    _ ≤ ∑' p : LeafPointedAtHeight (g₁ + g₂), pointedWeight μ p.1.1 p.1.2 *
        ∑' r : PlaneTree, weight μ r * cuttingObservable n (g₁ + g₂) m p.1.1 p.1.2 r := by
      rw [← tsum_weight_sum_generation_eq μ (g₁ + g₂) (cuttingObservable n (g₁ + g₂) m)]
      exact numerator_le_joint μ n (g₁ + g₂) m
    _ = ∑' z : LeafPointedAtHeight g₁ × LeafPointedAtHeight g₂,
        pointedWeight μ ((pointedSplitEquiv g₁ g₂).symm z).1.1
          ((pointedSplitEquiv g₁ g₂).symm z).1.2 *
          ∑' r : PlaneTree, weight μ r * cuttingObservable n (g₁ + g₂) m
            ((pointedSplitEquiv g₁ g₂).symm z).1.1
            ((pointedSplitEquiv g₁ g₂).symm z).1.2 r := by
      exact ((pointedSplitEquiv g₁ g₂).symm.tsum_eq _).symm
    _ = ∑' U : LeafPointedAtHeight g₂, ∑' r : PlaneTree, weight μ r *
        pointedWeight μ U.1.1 U.1.2 * (∑' L : LeafPointedAtHeight g₁,
          if (fullTree L U r).size = n ∧
              branchingOff (fullTree L U r) (L.1.2 ++ U.1.2) ≤ m then
            pointedWeight μ L.1.1 L.1.2 *
              ((fullTree L U r).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹ else 0) := by
      have hrewrite :
          (∑' z : LeafPointedAtHeight g₁ × LeafPointedAtHeight g₂,
            pointedWeight μ ((pointedSplitEquiv g₁ g₂).symm z).1.1
              ((pointedSplitEquiv g₁ g₂).symm z).1.2 *
              ∑' r : PlaneTree, weight μ r * cuttingObservable n (g₁ + g₂) m
                ((pointedSplitEquiv g₁ g₂).symm z).1.1
                ((pointedSplitEquiv g₁ g₂).symm z).1.2 r) =
            ∑' z : LeafPointedAtHeight g₁ × LeafPointedAtHeight g₂, J z.1 z.2 := by
        apply tsum_congr
        rintro ⟨L, U⟩
        dsimp only [J]
        rw [pointedWeight_symm]
        apply congrArg (pointedWeight μ L.1.1 L.1.2 * pointedWeight μ U.1.1 U.1.2 * ·)
        apply tsum_congr
        intro r
        rw [cuttingObservable, graft_eq_fullTree, pointedSplitEquiv_symm_address]
      rw [hrewrite, ENNReal.tsum_prod]
      calc
        _ = ∑' U : LeafPointedAtHeight g₂, ∑' L : LeafPointedAtHeight g₁, J L U :=
          ENNReal.tsum_comm
        _ = ∑' U : LeafPointedAtHeight g₂, ∑' r : PlaneTree, weight μ r *
            pointedWeight μ U.1.1 U.1.2 * (∑' L : LeafPointedAtHeight g₁,
              if (fullTree L U r).size = n ∧
                  branchingOff (fullTree L U r) (L.1.2 ++ U.1.2) ≤ m then
                pointedWeight μ L.1.1 L.1.2 *
                  ((fullTree L U r).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹ else 0) := by
          apply tsum_congr
          intro U
          calc
            (∑' L : LeafPointedAtHeight g₁, J L U) =
                ∑' L : LeafPointedAtHeight g₁, ∑' r : PlaneTree,
                  pointedWeight μ L.1.1 L.1.2 * pointedWeight μ U.1.1 U.1.2 *
                    (weight μ r * (if (fullTree L U r).size = n ∧
                      branchingOff (fullTree L U r) (L.1.2 ++ U.1.2) ≤ m then
                      ((fullTree L U r).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹ else 0)) := by
              dsimp only [J]
              apply tsum_congr
              intro L
              rw [← ENNReal.tsum_mul_left]
            _ = ∑' r : PlaneTree, ∑' L : LeafPointedAtHeight g₁,
                pointedWeight μ L.1.1 L.1.2 * pointedWeight μ U.1.1 U.1.2 *
                  (weight μ r * (if (fullTree L U r).size = n ∧
                    branchingOff (fullTree L U r) (L.1.2 ++ U.1.2) ≤ m then
                    ((fullTree L U r).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹ else 0)) :=
              ENNReal.tsum_comm
            _ = _ := by
              apply tsum_congr
              intro r
              calc
                (∑' L : LeafPointedAtHeight g₁,
                    pointedWeight μ L.1.1 L.1.2 * pointedWeight μ U.1.1 U.1.2 *
                      (weight μ r * (if (fullTree L U r).size = n ∧
                        branchingOff (fullTree L U r) (L.1.2 ++ U.1.2) ≤ m then
                        ((fullTree L U r).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹ else 0))) =
                    ∑' L : LeafPointedAtHeight g₁, (weight μ r *
                      pointedWeight μ U.1.1 U.1.2) *
                        (if (fullTree L U r).size = n ∧
                          branchingOff (fullTree L U r) (L.1.2 ++ U.1.2) ≤ m then
                          pointedWeight μ L.1.1 L.1.2 *
                            ((fullTree L U r).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹
                          else 0) := by
                  apply tsum_congr
                  intro L
                  split_ifs <;> ring
                _ = _ := by
                  rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' U : LeafPointedAtHeight g₂, ∑' r : PlaneTree, weight μ r *
        pointedWeight μ U.1.1 U.1.2 *
          ((U.1.1.generationSize g₂ : ℝ≥0∞)⁻¹ * I) := by
      apply ENNReal.tsum_le_tsum
      intro U
      apply ENNReal.tsum_le_tsum
      intro r
      gcongr
      exact lowerSum_le h f hf n g₁ g₂ m U r
    _ = ENNReal.ofReal (survivalProb μ g₂) * I := by
      calc
        _ = ∑' U : LeafPointedAtHeight g₂, pointedWeight μ U.1.1 U.1.2 /
            (U.1.1.generationSize g₂ : ℝ≥0∞) * I := by
          apply tsum_congr
          intro U
          calc
            _ = pointedWeight μ U.1.1 U.1.2 / (U.1.1.generationSize g₂ : ℝ≥0∞) * I *
                ∑' r : PlaneTree, weight μ r := by
              calc
                _ = ∑' r : PlaneTree, pointedWeight μ U.1.1 U.1.2 *
                    (weight μ r * ((U.1.1.generationSize g₂ : ℝ≥0∞)⁻¹ * I)) := by
                  apply tsum_congr
                  intro r
                  ring
                _ = pointedWeight μ U.1.1 U.1.2 *
                    ∑' r : PlaneTree, weight μ r *
                      ((U.1.1.generationSize g₂ : ℝ≥0∞)⁻¹ * I) := by
                  rw [ENNReal.tsum_mul_left]
                _ = _ := by
                  rw [ENNReal.tsum_mul_right, div_eq_mul_inv]
                  ring
            _ = _ := by simp only [hsum, mul_one]
        _ = I * ∑' U : LeafPointedAtHeight g₂, pointedWeight μ U.1.1 U.1.2 /
            (U.1.1.generationSize g₂ : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right]
          ring
        _ = _ := by
          calc
            I * (∑' U : LeafPointedAtHeight g₂, pointedWeight μ U.1.1 U.1.2 /
              (U.1.1.generationSize g₂ : ℝ≥0∞)) =
                I * ENNReal.ofReal (survivalProb μ g₂) := by
              rw [tsum_pointedWeight_inv_generationSize μ hfin g₂]
            _ = _ := mul_comm _ _

end BGW.StableTrees.Scalar.HeightTailCutAux
namespace BGW.StableTrees.Scalar

open BGW BGW.PlaneTree BGW.Spine BGW.LocallyFinite BGW.StableTrees.Survival

/-- First positive index at which the normalizer reaches `x`, or the fallback `1` when no
such index exists. Under `StableDomain`, divergence of the normalizer removes the fallback. -/
noncomputable def inverseNorming (a : ℕ → ℝ) (x : ℝ) : ℕ := by
  classical
  exact if hx : ∃ k : ℕ, 1 ≤ k ∧ x ≤ a k then Nat.find hx else 1

/-- The generalized inverse is positive, including when its defining search has no witness. -/
theorem one_le_inverseNorming (a : ℕ → ℝ) (x : ℝ) : 1 ≤ inverseNorming a x := by
  classical
  rw [inverseNorming]
  split_ifs with hx
  · exact (Nat.find_spec hx).1
  · exact le_rfl

/-- Any positive crossing witness bounds the least positive crossing. -/
theorem inverseNorming_le {a : ℕ → ℝ} {x : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hxk : x ≤ a k) : inverseNorming a x ≤ k := by
  classical
  have hx : ∃ k : ℕ, 1 ≤ k ∧ x ≤ a k := ⟨k, hk, hxk⟩
  rw [inverseNorming, dite_eq_left hx]
  exact Nat.find_le ⟨hk, hxk⟩

/-- A stable normalizer has a positive crossing witness at every real level. -/
theorem exists_le_norming {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (x : ℝ) : ∃ k : ℕ, 1 ≤ k ∧ x ≤ a k := by
  obtain ⟨N, hN⟩ := (tendsto_atTop h).eventually_ge_atTop x |>.exists
  refine ⟨max 1 N, le_max_left _ _, ?_⟩
  exact hN.trans (h.monotone (le_max_right _ _))

/-- When the crossing search is satisfiable, its value is a crossing index. -/
theorem le_norming_inverseNorming {a : ℕ → ℝ} {x : ℝ}
    (hx : ∃ k : ℕ, 1 ≤ k ∧ x ≤ a k) : x ≤ a (inverseNorming a x) := by
  classical
  rw [inverseNorming, dite_eq_left hx]
  exact (Nat.find_spec hx).2

/-- Under `StableDomain`, the generalized inverse is always evaluated at a crossing. -/
theorem le_norming_inverseNorming_of_stableDomain
    {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ} (h : StableDomain μ α a) (x : ℝ) :
    x ≤ a (inverseNorming a x) := by
  exact le_norming_inverseNorming (exists_le_norming h x)

/-- If the normalizer already reaches `x` at index one, the least positive crossing is one. -/
theorem inverseNorming_eq_one_of_le_apply_one {a : ℕ → ℝ} {x : ℝ}
    (hx : x ≤ a 1) : inverseNorming a x = 1 := by
  have hle := inverseNorming_le le_rfl hx
  have hge := one_le_inverseNorming a x
  omega

/-- Evaluating the first crossing at `a n` cannot pass the positive index `n`. -/
theorem inverseNorming_norming_le (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    inverseNorming a (a n) ≤ n := by
  exact inverseNorming_le hn le_rfl

/-- A stable normalizer has generalized inverse one at zero. -/
theorem inverseNorming_zero {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) : inverseNorming a 0 = 1 := by
  exact inverseNorming_eq_one_of_le_apply_one (h.pos 1 le_rfl).le

/-- Potter comparability in the reverse direction, replacing the unneeded exact inverse
asymptotic by a uniform lower bound along the normalizer itself. -/
theorem exists_le_inverseNorming_norming {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * n ≤ (inverseNorming a (a n) : ℝ) := by
  have hα : 0 < α := lt_trans zero_lt_one h.alpha_mem.1
  have hαdiv : 0 < 1 / (2 * α) := by positivity
  obtain ⟨C, hC, hp⟩ := (regularlyVaryingSeq h).exists_potter_global h.monotone h.pos
    (one_div_pos.mpr (lt_trans zero_lt_one h.alpha_mem.1)).le
    hαdiv
  let d : ℝ := 1 / α - 1 / (2 * α)
  have hd : 0 < d := by
    dsimp [d]
    have hlt : 1 / (2 * α) < 1 / α := one_div_lt_one_div_of_lt hα (by nlinarith)
    linarith
  let r : ℝ := (1 / (2 * C)) ^ (1 / d)
  have hr : 0 < r := by
    dsimp [r]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hrpow : (r⁻¹) ^ d = 2 * C := by
    dsimp [r]
    rw [← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
    have hid : -(1 / d) * d = -1 := by field_simp
    rw [hid]
    rw [Real.rpow_neg (by positivity), Real.rpow_one]
    field_simp
  refine ⟨min 1 r, lt_min one_pos hr, fun n hn => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  let k := inverseNorming a (a n)
  have hk1 : 1 ≤ k := one_le_inverseNorming a (a n)
  have hkc : (k : ℝ) < r * n := lt_of_lt_of_le hlt (by gcongr; exact min_le_right _ _)
  have hkn : k ≤ n := by
    have hkr : (k : ℝ) < n := calc
      (k : ℝ) < min 1 r * n := hlt
      _ ≤ 1 * n := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = n := one_mul _
    exact_mod_cast hkr.le
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hratio : 2 * C ≤ ((n : ℝ) / k) ^ d := by
    rw [← hrpow]
    apply Real.rpow_le_rpow (by positivity) _ hd.le
    rw [le_div_iff₀ hkpos]
    have hinv : r⁻¹ ≤ (k : ℝ)⁻¹ * n := by
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ hkpos).2
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ hr).2 (by nlinarith [hkc])
    calc r⁻¹ * k ≤ ((k : ℝ)⁻¹ * n) * k := by gcongr
      _ = n := by field_simp
  have hp' := (hp k n hk1 hkn).2
  change ((n : ℝ) / k) ^ d * a k ≤ C * a n at hp'
  have hak : 0 < a k := h.pos k hk1
  have han : 0 < a n := h.pos n hn
  have hsmall : a k < a n := by nlinarith
  exact (not_lt_of_ge (le_norming_inverseNorming (exists_le_norming h (a n)))) hsmall

/-- Local lower-deviation bound obtained by splitting the walk into two halves, applying the
walk-minimum tail bounds to one half and the uniform local walk bound to the other. -/
theorem exists_walkProb_neg_le_exp {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ q y : ℕ, 1 ≤ q →
      walkProb μ q (-(y : ℤ)) ≤ C / a q * Real.exp (-c * y / a q) := by
  exact HeightTailAux.exists_walkProb_neg_le_exp_aux h

/-- [Kortchemski2017], `eq:psi`: a uniform forest-mass majorant by `C / inverseNorming`.
The quantifier includes zero components, zero size and every size below the crossing. -/
theorem exists_forestWeight_le_inverseNorming {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ℓ q : ℕ,
      forestWeight μ ℓ q ≤
        ENNReal.ofReal (C / (inverseNorming a (ℓ : ℝ) : ℝ)) := by
  exact HeightTailAux.exists_forestWeight_le_inverseNorming_aux h (inverseNorming a)
    (one_le_inverseNorming a) (le_norming_inverseNorming_of_stableDomain h)
    (fun hk hxk => inverseNorming_le hk hxk) (inverseNorming_zero h)

/-- [Kortchemski2017], `lem:pB`, specialized from the floor survival limit. The limit
`csbpSurvival α 1` simplifies to `(α-1)^(-1/(α-1))`. -/
theorem tendsto_norming_mul_survivalProb {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) :
    Tendsto (fun n : ℕ => a n * survivalProb μ ⌊(n : ℝ) / a n⌋₊) atTop
      (𝓝 (csbpSurvival α 1)) := by
  simpa using tendsto_survivalProb_floor h (δ := 1) zero_lt_one

/-- [Kortchemski2017], `lem:sb`, with a general two-level natural height split and explicit
uniform forest majorant `f`. Nonzero exact-size mass is the admissibility condition; the
event keeps height and every vertex's branching count jointly. -/
theorem exactSizeHeight_branchingOff_le_cutting {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (f : ℕ → ℝ≥0∞)
    (hf : ∀ ℓ q : ℕ, forestWeight μ ℓ q ≤ f ℓ)
    (n g₁ g₂ m : ℕ) (hn : bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0) :
    ((bienaymeLaw μ.toMeasure)[|sizeEvent n])
        (PlaneTree.toLocallyFinite ''
          {t | g₁ + g₂ ≤ t.treeHeight ∧
            ∀ v ∈ t.vertices, branchingOff t v ≤ m}) ≤
      (bienaymeLaw μ.toMeasure (sizeEvent n))⁻¹ *
        ENNReal.ofReal (survivalProb μ g₂) *
        ∫⁻ k : ℕ, (if k ≤ m then f k else 0)
          ∂spineBranchingLaw μ h.critical g₁ := by
  rw [cond_apply (measurableSet_sizeEvent n)]
  have hsets : sizeEvent n ∩ PlaneTree.toLocallyFinite ''
      {t | g₁ + g₂ ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, branchingOff t v ≤ m} =
      PlaneTree.toLocallyFinite '' {t : PlaneTree | t.size = n ∧
        (g₁ + g₂ ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, branchingOff t v ≤ m)} := by
    ext T
    constructor
    · rintro ⟨hT, t, ht, rfl⟩
      exact ⟨t, ⟨(toLocallyFinite_mem_sizeEvent_iff t n).mp hT, ht⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hA⟩, rfl⟩
      exact ⟨(toLocallyFinite_mem_sizeEvent_iff t n).mpr ht, t, hA, rfl⟩
  rw [hsets, ← HeightTailCutAux.tsum_weight_event_aux]
  have hN := HeightTailCutAux.exactSizeHeight_branchingOff_le_cutting_aux
    h f hf n g₁ g₂ m
  calc
    _ = (bienaymeLaw μ.toMeasure (sizeEvent n))⁻¹ *
        (∑' t : PlaneTree, {t : PlaneTree | t.size = n ∧
          (g₁ + g₂ ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, branchingOff t v ≤ m)}.indicator
            (weight μ) t) := rfl
    _ ≤ (bienaymeLaw μ.toMeasure (sizeEvent n))⁻¹ *
        (ENNReal.ofReal (survivalProb μ g₂) *
          ∫⁻ k : ℕ, (if k ≤ m then f k else 0)
            ∂spineBranchingLaw μ h.critical g₁) := by
      rw [← ENNReal.div_eq_inv_mul, ← ENNReal.div_eq_inv_mul]
      apply (ENNReal.div_le_iff_le_mul (Or.inl hn)
        (Or.inl (measure_ne_top (bienaymeLaw μ.toMeasure) (sizeEvent n)))).2
      calc
        _ ≤ ENNReal.ofReal (survivalProb μ g₂) *
            ∫⁻ k : ℕ, (if k ≤ m then f k else 0)
              ∂spineBranchingLaw μ h.critical g₁ := hN
        _ = ((ENNReal.ofReal (survivalProb μ g₂) *
            ∫⁻ k : ℕ, (if k ≤ m then f k else 0)
              ∂spineBranchingLaw μ h.critical g₁) /
            bienaymeLaw μ.toMeasure (sizeEvent n)) *
              bienaymeLaw μ.toMeasure (sizeEvent n) :=
          (ENNReal.div_mul_cancel hn
            (measure_ne_top (bienaymeLaw μ.toMeasure) (sizeEvent n))).symm
    _ = _ := by simp only [mul_assoc, mul_comm, mul_left_comm]

/-- [Kortchemski2017], `lem:sb` corollary: the `C / inverseNorming` specialization, with one
constant valid for every admissible size, split heights and branching cap. -/
theorem exists_exactSizeHeight_branchingOff_le_inverseNorming_cutting
    {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ} (h : StableDomain μ α a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n g₁ g₂ m : ℕ),
      bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 →
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n])
          (PlaneTree.toLocallyFinite ''
            {t | g₁ + g₂ ≤ t.treeHeight ∧
              ∀ v ∈ t.vertices, branchingOff t v ≤ m}) ≤
        (bienaymeLaw μ.toMeasure (sizeEvent n))⁻¹ *
          ENNReal.ofReal (survivalProb μ g₂) *
          ∫⁻ k : ℕ,
            (if k ≤ m then ENNReal.ofReal (C / (inverseNorming a (k : ℝ) : ℝ)) else 0)
            ∂spineBranchingLaw μ h.critical g₁ := by
  obtain ⟨C, hC, hf⟩ := exists_forestWeight_le_inverseNorming h
  refine ⟨C, hC, fun n g₁ g₂ m hn => ?_⟩
  exact exactSizeHeight_branchingOff_le_cutting h
    (fun ℓ => ENNReal.ofReal (C / (inverseNorming a (ℓ : ℝ) : ℝ)))
    (fun ℓ q => hf ℓ q) n g₁ g₂ m hn

end BGW.StableTrees.Scalar
