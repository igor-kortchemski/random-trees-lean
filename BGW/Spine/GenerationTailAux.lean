/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.GenerationSizeBias
public import BGW.StableTrees.Scalar.HeightTailCutting
public import BGW.Spine.FiniteGeneration

/-!
# Auxiliary generation-cutting identities

Private split-tree and weighted-sum computations for the exact-size generation tail.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace BGW.Spine.GenerationTailCutAux

open BGW BGW.PlaneTree BGW.LocallyFinite BGW.StableTrees BGW.StableTrees.Scalar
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

private def generationCuttingObservable (n g : ℕ) (x : ℝ)
    (t : PlaneTree) (v : List ℕ) (s : PlaneTree) : ℝ≥0∞ :=
  if (t.graft v s).size = n ∧ 0 < (t.graft v s).generationSize g ∧
      ((t.graft v s).generationSize g : ℝ) < x then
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

private theorem generation_numerator_le_joint (μ : PMF ℕ) (n g : ℕ) (x : ℝ) :
    (∑' t : PlaneTree, {t : PlaneTree | t.size = n ∧
      (0 < t.generationSize g ∧ (t.generationSize g : ℝ) < x)}.indicator
        (weight μ) t) ≤
      ∑' τ : PlaneTree, weight μ τ *
        ∑ v ∈ τ.vertices.toFinset.filter (fun v => v.length = g),
          generationCuttingObservable n g x (τ.cut v) v ((τ.fringe? v).getD PlaneTree.leaf) := by
  apply ENNReal.tsum_le_tsum
  intro t
  by_cases ht : t ∈ {t : PlaneTree | t.size = n ∧
    (0 < t.generationSize g ∧ (t.generationSize g : ℝ) < x)}
  · rw [Set.indicator_of_mem ht]
    have hgen : 0 < t.generationSize g := ht.2.1
    have hsum : (∑ v ∈ t.vertices.toFinset.filter (fun v => v.length = g),
        generationCuttingObservable n g x (t.cut v) v ((t.fringe? v).getD PlaneTree.leaf)) = 1 := by
      calc
        _ = ∑ _v ∈ t.vertices.toFinset.filter (fun v => v.length = g),
            (t.generationSize g : ℝ≥0∞)⁻¹ := by
          apply Finset.sum_congr rfl
          intro v hv
          obtain ⟨r, hr⟩ := (mem_vertices_iff t v).mp (List.mem_toFinset.mp
            (Finset.mem_filter.mp hv).1)
          rw [show (t.fringe? v).getD PlaneTree.leaf = r by simp [hr]]
          unfold generationCuttingObservable
          rw [graft_cut hr]
          simp only [ht.1, ht.2.1, ht.2.2, and_self, ite_true]
        _ = 1 := by
          rw [Finset.sum_const, card_vertices_length, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (by exact_mod_cast Nat.ne_of_gt hgen)
            (ENNReal.natCast_ne_top _)
    simp only [hsum, mul_one]
    exact le_rfl
  · rw [Set.indicator_of_notMem ht]
    exact bot_le

private theorem graft_size_eq_of_eq {F T V N G Q U : ℕ}
    (hF : F + 1 = T + V) (hQ : Q = N - (V + G)) (hU : U = G)
    (hGT : G < T) (hFN : F = N) : T = 1 + U + Q := by
  subst U
  subst F
  have hle : V + G ≤ N := by omega
  rw [hQ]
  omega

private theorem generation_lowerSum_le {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (f : ℕ → ℝ≥0∞)
    (hf : ∀ ℓ q : ℕ, forestWeight μ ℓ q ≤ f ℓ)
    (n g₁ g₂ : ℕ) (x : ℝ) (U : LeafPointedAtHeight g₂) (r : PlaneTree) :
    (∑' L : LeafPointedAtHeight g₁,
      if (fullTree L U r).size = n ∧
          (0 < (fullTree L U r).generationSize (g₁ + g₂) ∧
              ((fullTree L U r).generationSize (g₁ + g₂) : ℝ) < x) then
        pointedWeight μ L.1.1 L.1.2 *
          ((fullTree L U r).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹ else 0) ≤
      (if (U.1.1.generationSize g₂ : ℝ) < x then
        (U.1.1.generationSize g₂ : ℝ≥0∞)⁻¹ else 0) *
        ∑' k : ℕ, spineBranchingLaw μ h.critical g₁ {k} * f k := by
  rcases U with ⟨⟨s, w⟩, hw, hwlen⟩
  change s.IsLeaf w at hw
  change w.length = g₂ at hwlen
  let q := n - ((s.graft w r).size + g₁)
  let capU : ℝ≥0∞ := if (s.generationSize g₂ : ℝ) < x then
    (s.generationSize g₂ : ℝ≥0∞)⁻¹ else 0
  have hterm (L : LeafPointedAtHeight g₁) :
      (if (fullTree L (⟨(s, w), hw, hwlen⟩ : LeafPointedAtHeight g₂) r).size = n ∧
          (0 < (fullTree L (⟨(s, w), hw, hwlen⟩ : LeafPointedAtHeight g₂) r).generationSize
              (g₁ + g₂) ∧
            ((fullTree L (⟨(s, w), hw, hwlen⟩ : LeafPointedAtHeight g₂) r).generationSize
              (g₁ + g₂) : ℝ) < x) then
        pointedWeight μ L.1.1 L.1.2 *
          ((fullTree L (⟨(s, w), hw, hwlen⟩ : LeafPointedAtHeight g₂) r).generationSize
            (g₁ + g₂) : ℝ≥0∞)⁻¹ else 0) ≤
        capU * (if L.1.1.size = 1 + g₁ + q then
          pointedWeight μ L.1.1 L.1.2 else 0) := by
    by_cases hE : (fullTree L (⟨(s, w), hw, hwlen⟩ : LeafPointedAtHeight g₂) r).size = n ∧
        (0 < (fullTree L (⟨(s, w), hw, hwlen⟩ : LeafPointedAtHeight g₂) r).generationSize
            (g₁ + g₂) ∧
          ((fullTree L (⟨(s, w), hw, hwlen⟩ : LeafPointedAtHeight g₂) r).generationSize
            (g₁ + g₂) : ℝ) < x)
    · rcases L with ⟨⟨t, u⟩, hu, hulen⟩
      change t.IsLeaf u at hu
      change u.length = g₁ at hulen
      change (t.graft u (s.graft w r)).size = n ∧
        (0 < (t.graft u (s.graft w r)).generationSize (g₁ + g₂) ∧
          ((t.graft u (s.graft w r)).generationSize (g₁ + g₂) : ℝ) < x) at hE
      dsimp only [fullTree]
      simp only [hE, true_and, ite_true]
      let V := s.graft w r
      have huS : (t.graft u s).fringe? u = some s := fringe?_graft hu.isVertex s
      have hgen : s.generationSize w.length ≤
          (t.graft u V).generationSize (u.length + w.length) := by
        let T := t.graft u s
        have hv : T.IsLeaf (u ++ w) := by
          dsimp [T]
          rw [PlaneTree.IsLeaf, fringe?_append, fringe?_graft hu.isVertex]
          simpa only [PlaneTree.IsLeaf, Option.bind_some] using hw
        have hgen' := generationSize_fringe_le (g := w.length) huS
        have hnest := graft_append t s r u w
        have hfull : (t.graft u V).generationSize (u ++ w).length =
            T.generationSize (u ++ w).length := by
          rw [← hnest]
          change (T.graft (u ++ w) r).generationSize (u ++ w).length =
            T.generationSize (u ++ w).length
          rw [generationSize_graft, cut, graft_fringe hv]
        calc
          s.generationSize w.length ≤ T.generationSize (u.length + w.length) := hgen'
          _ = T.generationSize (u ++ w).length := by rw [List.length_append]
          _ = (t.graft u V).generationSize (u ++ w).length := hfull.symm
          _ = (t.graft u V).generationSize (u.length + w.length) := by rw [List.length_append]
      have ht : t.size = 1 + g₁ + q := by
        have htmin := vertex_length_lt_size hu.isVertex
        have hsize := size_graft_of_isLeaf hu V
        have hsize' : (t.graft u V).size + 1 = t.size + (s.graft w r).size := by
          simpa only [V] using hsize
        have hq : q = n - ((s.graft w r).size + g₁) := rfl
        change q = n - ((s.graft w r).size + g₁) at hq
        simpa only [hulen] using
          (graft_size_eq_of_eq (U := u.length) hsize' hq hulen (by omega) hE.1)
      have hUx : (s.generationSize g₂ : ℝ) < x := by
        have hle : s.generationSize g₂ ≤ (t.graft u V).generationSize (g₁ + g₂) := by
          simpa [hulen, hwlen] using hgen
        have hleR : (s.generationSize g₂ : ℝ) ≤
            ((t.graft u V).generationSize (g₁ + g₂) : ℝ) := by exact_mod_cast hle
        exact hleR.trans_lt hE.2.2
      have hinv : ((t.graft u V).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹ ≤
          (s.generationSize g₂ : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.inv_le_inv]
        exact_mod_cast (by simpa [hulen, hwlen] using hgen)
      rw [ite_eq_left ht]
      simp only [capU, hUx, ite_true]
      simpa only [V, mul_comm] using mul_le_mul_of_nonneg_left hinv
        (show (0 : ℝ≥0∞) ≤ pointedWeight μ t u from bot_le)
    · simp only [hE, ite_false]
      exact bot_le
  calc
    _ ≤ ∑' L : LeafPointedAtHeight g₁, capU *
        (if L.1.1.size = 1 + g₁ + q then pointedWeight μ L.1.1 L.1.2 else 0) :=
      ENNReal.tsum_le_tsum hterm
    _ = capU * ∑' L : LeafPointedAtHeight g₁,
        (if L.1.1.size = 1 + g₁ + q then pointedWeight μ L.1.1 L.1.2 else 0) := by
      rw [ENNReal.tsum_mul_left]
    _ = capU * ∑' L : LeafPointedAtHeight g₁,
        (if L.1.1.size = 1 + g₁ + q then pointedWeight μ L.1.1 L.1.2 * 1 else 0) := by
      apply congrArg (capU * ·)
      apply tsum_congr
      intro L
      split_ifs <;> simp
    _ = capU * ∑' k : ℕ,
        spineBranchingLaw μ h.critical g₁ {k} * forestWeight μ k q * 1 := by
      rw [tsum_pointedWeight_size_eq μ h.critical g₁ q (fun _ => 1)]
    _ = capU * ∑' k : ℕ,
        spineBranchingLaw μ h.critical g₁ {k} * forestWeight μ k q := by simp
    _ ≤ capU * ∑' k : ℕ, spineBranchingLaw μ h.critical g₁ {k} * f k := by
      gcongr with k
      exact hf k q

private theorem pointed_cap_eq_lintegral {μ : PMF ℕ}
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    (hm : offspringMean μ.toMeasure = 1)
    (hne : μ.toMeasure {1} ≠ 1) (g : ℕ) (x : ℝ) :
    (∑' U : LeafPointedAtHeight g,
      if (U.1.1.generationSize g : ℝ) < x then
        pointedWeight μ U.1.1 U.1.2 * (U.1.1.generationSize g : ℝ≥0∞)⁻¹ else 0) =
      ∫⁻ T, if (BGW.LocallyFinite.generationSize T g : ℝ) < x then
        (BGW.LocallyFinite.generationSize T g : ℝ≥0∞)⁻¹ else 0
      ∂treeLaw μ.toMeasure hm0 hmfin := by
  classical
  have hsum : ∑' t : PlaneTree, weight μ t = 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using
      LocallyFinite.tsum_weight_eq_one μ.toMeasure hm.le hne
  have hfin : bienaymeLaw μ.toMeasure {T | FiniteVertices T} = 1 :=
    LocallyFinite.bienaymeLaw_finiteVertices_eq_one μ.toMeasure hm.le hne
  have hae : ∀ᵐ T ∂bienaymeLaw μ.toMeasure, FiniteVertices T := by
    have hfin' := hfin
    rw [← prob_compl_eq_zero_iff measurableSet_finiteVertices] at hfin'
    exact hfin'
  let d : PlaneTree → ℝ≥0∞ := fun t =>
    if (t.generationSize g : ℝ) < x then (t.generationSize g : ℝ≥0∞)⁻¹ else 0
  let G : PlaneTree → List ℕ → PlaneTree → ℝ≥0∞ := fun t v s => d (t.graft v s)
  have hj := tsum_weight_sum_generation_eq μ g G
  have hright : (∑' p : LeafPointedAtHeight g, pointedWeight μ p.1.1 p.1.2 *
      ∑' s : PlaneTree, weight μ s * G p.1.1 p.1.2 s) =
      ∑' p : LeafPointedAtHeight g,
        if (p.1.1.generationSize g : ℝ) < x then pointedWeight μ p.1.1 p.1.2 *
          (p.1.1.generationSize g : ℝ≥0∞)⁻¹ else 0 := by
    apply tsum_congr
    intro p
    have hp (s : PlaneTree) : G p.1.1 p.1.2 s = d p.1.1 := by
      change d (p.1.1.graft p.1.2 s) = d p.1.1
      have hgen : (p.1.1.graft p.1.2 s).generationSize g =
          (p.1.1.cut p.1.2).generationSize g := by
        simpa only [p.2.2] using generationSize_graft p.1.1 s p.1.2
      simp only [d, hgen, cut, graft_fringe p.2.1]
    simp_rw [hp]
    by_cases hp' : (p.1.1.generationSize g : ℝ) < x
    · simp only [d, hp', ite_true]
      rw [ENNReal.tsum_mul_right, hsum, one_mul]
    · simp [d, hp']
  have hleft : (∑' τ : PlaneTree, weight μ τ *
      ∑ v ∈ τ.vertices.toFinset.filter (fun v => v.length = g),
        G (τ.cut v) v ((τ.fringe? v).getD leaf)) =
      ∑' τ : PlaneTree, {t : PlaneTree | 0 < t.generationSize g ∧
        (t.generationSize g : ℝ) < x}.indicator (weight μ) τ := by
    apply tsum_congr
    intro τ
    calc
      weight μ τ * ∑ v ∈ τ.vertices.toFinset.filter (fun v => v.length = g),
          G (τ.cut v) v ((τ.fringe? v).getD leaf) = weight μ τ *
          ∑ _v ∈ τ.vertices.toFinset.filter (fun v => v.length = g), d τ := by
        apply congrArg (weight μ τ * ·)
        apply Finset.sum_congr rfl
        intro v hv
        obtain ⟨r, hr⟩ := (mem_vertices_iff τ v).mp
          (List.mem_toFinset.mp (Finset.mem_filter.mp hv).1)
        rw [show (τ.fringe? v).getD leaf = r by simp [hr]]
        dsimp [G]
        rw [graft_cut hr]
      _ = weight μ τ * (if 0 < τ.generationSize g ∧ (τ.generationSize g : ℝ) < x then
          1 else 0) := by
        rw [Finset.sum_const, card_vertices_length, nsmul_eq_mul]
        by_cases ht : 0 < τ.generationSize g
        · have hpos : ((τ.generationSize g : ℝ≥0∞) * d τ =
            if (τ.generationSize g : ℝ) < x then 1 else 0) := by
            by_cases hx : (τ.generationSize g : ℝ) < x
            · simp only [d, hx, ite_true]
              exact ENNReal.mul_inv_cancel (by exact_mod_cast Nat.ne_of_gt ht)
                (ENNReal.natCast_ne_top _)
            · simp [d, hx]
          by_cases hx : (τ.generationSize g : ℝ) < x <;> simp [ht, hx, hpos]
        · have ht0 : τ.generationSize g = 0 := Nat.eq_zero_of_not_pos ht
          simp [ht0]
      _ = {t : PlaneTree | 0 < t.generationSize g ∧
          (t.generationSize g : ℝ) < x}.indicator (weight μ) τ := by
        by_cases ht : 0 < τ.generationSize g ∧ (τ.generationSize g : ℝ) < x <;>
          simp [Set.indicator, ht]
  rw [hleft, hright] at hj
  have hsets : PlaneTree.toLocallyFinite ''
      {t : PlaneTree | 0 < t.generationSize g ∧ (t.generationSize g : ℝ) < x} =
      {T | 0 < BGW.LocallyFinite.generationSize T g ∧
        (BGW.LocallyFinite.generationSize T g : ℝ) < x} ∩ {T | FiniteVertices T} := by
    ext T
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, t.finiteVertices_toLocallyFinite⟩
      show 0 < BGW.LocallyFinite.generationSize t.toLocallyFinite g ∧
        (BGW.LocallyFinite.generationSize t.toLocallyFinite g : ℝ) < x
      simpa only [Set.mem_ofPred_eq, PlaneTree.generationSize_toLocallyFinite] using ht
    · rintro ⟨hT, hfinT⟩
      obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hfinT
      refine ⟨t, ?_, rfl⟩
      simpa only [Set.mem_ofPred_eq, PlaneTree.generationSize_toLocallyFinite] using hT
  calc
    _ = ∑' τ : PlaneTree, {t : PlaneTree | 0 < t.generationSize g ∧
        (t.generationSize g : ℝ) < x}.indicator (weight μ) τ := hj.symm
    _ = bienaymeLaw μ.toMeasure (PlaneTree.toLocallyFinite ''
        {t : PlaneTree | 0 < t.generationSize g ∧
          (t.generationSize g : ℝ) < x}) := tsum_weight_event_aux μ _
    _ = bienaymeLaw μ.toMeasure {T | 0 < BGW.LocallyFinite.generationSize T g ∧
        (BGW.LocallyFinite.generationSize T g : ℝ) < x} := by
      rw [hsets, Set.inter_comm]
      exact Measure.measure_inter_eq_of_ae hae
    _ = ∫⁻ T, if (BGW.LocallyFinite.generationSize T g : ℝ) < x then
        (BGW.LocallyFinite.generationSize T g : ℝ≥0∞)⁻¹ else 0
        ∂treeLaw μ.toMeasure hm0 hmfin := by
      have hM : MeasurableSet {T : Tree | 0 < BGW.LocallyFinite.generationSize T g ∧
          (BGW.LocallyFinite.generationSize T g : ℝ) < x} :=
        ((measurable_generationSize g) measurableSet_Ioi).inter
          (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
            (measurable_generationSize g)) measurableSet_Iio)
      have hind : (∫⁻ T, {T : Tree | 0 < BGW.LocallyFinite.generationSize T g ∧
          (BGW.LocallyFinite.generationSize T g : ℝ) < x}.indicator
            (fun _ => (1 : ℝ≥0∞)) T ∂bienaymeLaw μ.toMeasure) =
          bienaymeLaw μ.toMeasure {T | 0 < BGW.LocallyFinite.generationSize T g ∧
            (BGW.LocallyFinite.generationSize T g : ℝ) < x} := by
        rw [lintegral_indicator hM]
        simp
      rw [← hind]
      have hden := lintegral_truncate μ.toMeasure hm0 hmfin g d
      simp only [hm, one_pow, one_mul] at hden
      have hDt : (fun T : Tree => if (BGW.LocallyFinite.generationSize T g : ℝ) < x then
          (BGW.LocallyFinite.generationSize T g : ℝ≥0∞)⁻¹ else 0) =
          (fun T => d (truncate g T)) := by
        funext T
        simp only [d, generationSize_truncate T (le_refl g)]
      rw [hDt, hden]
      apply lintegral_congr
      intro T
      have hg : BGW.LocallyFinite.generationSize T g = (truncate g T).generationSize g :=
        (generationSize_truncate T (le_refl g)).symm
      have hd : d (truncate g T) = if (BGW.LocallyFinite.generationSize T g : ℝ) < x then
          (BGW.LocallyFinite.generationSize T g : ℝ≥0∞)⁻¹ else 0 := by
        simp only [d, hg]
      rw [hd]
      let E : Set Tree := {T | 0 < BGW.LocallyFinite.generationSize T g ∧
        (BGW.LocallyFinite.generationSize T g : ℝ) < x}
      change E.indicator (fun _ => (1 : ℝ≥0∞)) T = _
      by_cases hmem : T ∈ E
      · have hpos : 0 < BGW.LocallyFinite.generationSize T g := hmem.1
        have hx : (BGW.LocallyFinite.generationSize T g : ℝ) < x := hmem.2
        calc
          _ = 1 := Set.indicator_of_mem (s := E) hmem (fun _ : Tree => (1 : ℝ≥0∞))
          _ = (BGW.LocallyFinite.generationSize T g : ℝ≥0∞) *
              (BGW.LocallyFinite.generationSize T g : ℝ≥0∞)⁻¹ :=
            (ENNReal.mul_inv_cancel (by exact_mod_cast Nat.ne_of_gt hpos)
              (ENNReal.natCast_ne_top _)).symm
          _ = _ := by rw [ite_eq_left hx]
      · calc
          _ = 0 := Set.indicator_of_notMem (s := E) hmem (fun _ : Tree => (1 : ℝ≥0∞))
          _ = _ := by
            by_cases hT : 0 < BGW.LocallyFinite.generationSize T g
            · have hx : ¬(BGW.LocallyFinite.generationSize T g : ℝ) < x := by
                intro hx
                apply hmem
                exact ⟨hT, hx⟩
              simp [hx]
            · have ht0 : BGW.LocallyFinite.generationSize T g = 0 := Nat.eq_zero_of_not_pos hT
              simp [ht0]


private theorem treeLaw_generation_size_ne_zero_ae (μ : PMF ℕ)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    (g : ℕ) :
    ∀ᵐ T ∂treeLaw μ.toMeasure hm0 hmfin,
      BGW.LocallyFinite.generationSize T g ≠ 0 := by
  let z : PlaneTree → ℝ≥0∞ := fun t => if t.generationSize g = 0 then 1 else 0
  have hdensity := lintegral_truncate μ.toMeasure hm0 hmfin g z
  have hright : (∫⁻ T, (BGW.LocallyFinite.generationSize T g : ℝ≥0∞) *
      z (truncate g T) ∂bienaymeLaw μ.toMeasure) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [] with T
    by_cases hz : BGW.LocallyFinite.generationSize T g = 0
    · simp [hz]
    · simp [z, hz, generationSize_truncate T (le_refl g)]
  rw [hright] at hdensity
  have hzero : (∫⁻ T, z (truncate g T) ∂treeLaw μ.toMeasure hm0 hmfin) = 0 :=
    (mul_eq_zero.mp hdensity).resolve_left (pow_ne_zero _ hm0)
  have hE : MeasurableSet {T : Tree | BGW.LocallyFinite.generationSize T g = 0} :=
    measurable_generationSize g (measurableSet_singleton 0)
  have heq : (fun T : Tree => z (truncate g T)) =
      {T : Tree | BGW.LocallyFinite.generationSize T g = 0}.indicator (fun _ => 1) := by
    funext T
    by_cases hT : BGW.LocallyFinite.generationSize T g = 0
    · simp [z, hT, Set.indicator, generationSize_truncate T (le_refl g)]
    · simp [z, hT, Set.indicator, generationSize_truncate T (le_refl g)]
  rw [heq, lintegral_indicator hE] at hzero
  have hmeasure : treeLaw μ.toMeasure hm0 hmfin
      {T | BGW.LocallyFinite.generationSize T g = 0} = 0 := by
    simpa using hzero
  exact ae_iff.2 (by simpa only [Set.mem_ofPred_eq, not_not] using hmeasure)

/-- The cutting bound in the same discrete form as the exact-size spine identity. -/
private theorem exactSizeGeneration_le_cutting_aux {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (f : ℕ → ℝ≥0∞)
    (hf : ∀ ℓ q : ℕ, forestWeight μ ℓ q ≤ f ℓ)
    (n g₁ g₂ : ℕ) (x : ℝ) :
    (∑' t : PlaneTree, {t : PlaneTree | t.size = n ∧
      (0 < t.generationSize (g₁ + g₂) ∧
        (t.generationSize (g₁ + g₂) : ℝ) < x)}.indicator (weight μ) t) ≤
      (∑' U : LeafPointedAtHeight g₂,
        if (U.1.1.generationSize g₂ : ℝ) < x then
          pointedWeight μ U.1.1 U.1.2 * (U.1.1.generationSize g₂ : ℝ≥0∞)⁻¹ else 0) *
        ∫⁻ k : ℕ, f k ∂spineBranchingLaw μ h.critical g₁ := by
  classical
  have hm : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure = 1 := by
    rw [← LocallyFinite.offspringMean]
    exact (isCritical_iff_offspringMean_eq_one μ).mp h.critical
  have hne : μ.toMeasure {1} ≠ 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ 1 (measurableSet_singleton 1)] using
      h.nondegenerate
  have hsum : ∑' r : PlaneTree, weight μ r = 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using
      LocallyFinite.tsum_weight_eq_one μ.toMeasure hm.le hne
  let I := ∑' k : ℕ, spineBranchingLaw μ h.critical g₁ {k} * f k
  have hI : I = ∫⁻ k : ℕ, f k ∂spineBranchingLaw μ h.critical g₁ := by
    dsimp [I]
    rw [lintegral_countable']
    apply tsum_congr
    intro k
    exact mul_comm _ _
  let J : LeafPointedAtHeight g₁ → LeafPointedAtHeight g₂ → ℝ≥0∞ := fun L U =>
    pointedWeight μ L.1.1 L.1.2 * pointedWeight μ U.1.1 U.1.2 *
      ∑' r : PlaneTree, weight μ r *
        (if (fullTree L U r).size = n ∧
            (0 < (fullTree L U r).generationSize (g₁ + g₂) ∧
              ((fullTree L U r).generationSize (g₁ + g₂) : ℝ) < x) then
          ((fullTree L U r).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹ else 0)
  rw [← hI]
  calc
    _ ≤ ∑' p : LeafPointedAtHeight (g₁ + g₂), pointedWeight μ p.1.1 p.1.2 *
        ∑' r : PlaneTree,
          weight μ r * generationCuttingObservable n (g₁ + g₂) x p.1.1 p.1.2 r := by
      rw [← tsum_weight_sum_generation_eq μ (g₁ + g₂)
        (generationCuttingObservable n (g₁ + g₂) x)]
      exact generation_numerator_le_joint μ n (g₁ + g₂) x
    _ = ∑' z : LeafPointedAtHeight g₁ × LeafPointedAtHeight g₂,
        pointedWeight μ ((pointedSplitEquiv g₁ g₂).symm z).1.1
          ((pointedSplitEquiv g₁ g₂).symm z).1.2 *
          ∑' r : PlaneTree, weight μ r * generationCuttingObservable n (g₁ + g₂) x
            ((pointedSplitEquiv g₁ g₂).symm z).1.1
            ((pointedSplitEquiv g₁ g₂).symm z).1.2 r := by
      exact ((pointedSplitEquiv g₁ g₂).symm.tsum_eq _).symm
    _ = ∑' U : LeafPointedAtHeight g₂, ∑' r : PlaneTree, weight μ r *
        pointedWeight μ U.1.1 U.1.2 * (∑' L : LeafPointedAtHeight g₁,
          if (fullTree L U r).size = n ∧
              (0 < (fullTree L U r).generationSize (g₁ + g₂) ∧
              ((fullTree L U r).generationSize (g₁ + g₂) : ℝ) < x) then
            pointedWeight μ L.1.1 L.1.2 *
              ((fullTree L U r).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹ else 0) := by
      have hrewrite :
          (∑' z : LeafPointedAtHeight g₁ × LeafPointedAtHeight g₂,
            pointedWeight μ ((pointedSplitEquiv g₁ g₂).symm z).1.1
              ((pointedSplitEquiv g₁ g₂).symm z).1.2 *
              ∑' r : PlaneTree, weight μ r * generationCuttingObservable n (g₁ + g₂) x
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
        rw [generationCuttingObservable, graft_eq_fullTree]
      rw [hrewrite, ENNReal.tsum_prod]
      calc
        _ = ∑' U : LeafPointedAtHeight g₂, ∑' L : LeafPointedAtHeight g₁, J L U :=
          ENNReal.tsum_comm
        _ = ∑' U : LeafPointedAtHeight g₂, ∑' r : PlaneTree, weight μ r *
            pointedWeight μ U.1.1 U.1.2 * (∑' L : LeafPointedAtHeight g₁,
              if (fullTree L U r).size = n ∧
                  (0 < (fullTree L U r).generationSize (g₁ + g₂) ∧
              ((fullTree L U r).generationSize (g₁ + g₂) : ℝ) < x) then
                pointedWeight μ L.1.1 L.1.2 *
                  ((fullTree L U r).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹ else 0) := by
          apply tsum_congr
          intro U
          calc
            (∑' L : LeafPointedAtHeight g₁, J L U) =
                ∑' L : LeafPointedAtHeight g₁, ∑' r : PlaneTree,
                  pointedWeight μ L.1.1 L.1.2 * pointedWeight μ U.1.1 U.1.2 *
                    (weight μ r * (if (fullTree L U r).size = n ∧
                      (0 < (fullTree L U r).generationSize (g₁ + g₂) ∧
              ((fullTree L U r).generationSize (g₁ + g₂) : ℝ) < x) then
                      ((fullTree L U r).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹
                    else 0)) := by
              dsimp only [J]
              apply tsum_congr
              intro L
              rw [← ENNReal.tsum_mul_left]
            _ = ∑' r : PlaneTree, ∑' L : LeafPointedAtHeight g₁,
                pointedWeight μ L.1.1 L.1.2 * pointedWeight μ U.1.1 U.1.2 *
                  (weight μ r * (if (fullTree L U r).size = n ∧
                    (0 < (fullTree L U r).generationSize (g₁ + g₂) ∧
              ((fullTree L U r).generationSize (g₁ + g₂) : ℝ) < x) then
                    ((fullTree L U r).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹ else 0)) :=
              ENNReal.tsum_comm
            _ = _ := by
              apply tsum_congr
              intro r
              calc
                (∑' L : LeafPointedAtHeight g₁,
                    pointedWeight μ L.1.1 L.1.2 * pointedWeight μ U.1.1 U.1.2 *
                      (weight μ r * (if (fullTree L U r).size = n ∧
                        (0 < (fullTree L U r).generationSize (g₁ + g₂) ∧
              ((fullTree L U r).generationSize (g₁ + g₂) : ℝ) < x) then
                        ((fullTree L U r).generationSize (g₁ + g₂) : ℝ≥0∞)⁻¹
                      else 0))) =
                    ∑' L : LeafPointedAtHeight g₁, (weight μ r *
                      pointedWeight μ U.1.1 U.1.2) *
                        (if (fullTree L U r).size = n ∧
                          (0 < (fullTree L U r).generationSize (g₁ + g₂) ∧
              ((fullTree L U r).generationSize (g₁ + g₂) : ℝ) < x) then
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
          ((if (U.1.1.generationSize g₂ : ℝ) < x then
          (U.1.1.generationSize g₂ : ℝ≥0∞)⁻¹ else 0) * I) := by
      apply ENNReal.tsum_le_tsum
      intro U
      apply ENNReal.tsum_le_tsum
      intro r
      gcongr
      exact generation_lowerSum_le h f hf n g₁ g₂ x U r
    _ = (∑' U : LeafPointedAtHeight g₂,
        if (U.1.1.generationSize g₂ : ℝ) < x then
          pointedWeight μ U.1.1 U.1.2 * (U.1.1.generationSize g₂ : ℝ≥0∞)⁻¹
        else 0) * I := by
      calc
        _ = ∑' U : LeafPointedAtHeight g₂,
            (if (U.1.1.generationSize g₂ : ℝ) < x then
              pointedWeight μ U.1.1 U.1.2 *
                (U.1.1.generationSize g₂ : ℝ≥0∞)⁻¹ else 0) * I := by
          apply tsum_congr
          intro U
          by_cases hU : (U.1.1.generationSize g₂ : ℝ) < x
          · simp only [hU, ite_true]
            calc
              _ = ∑' r : PlaneTree, weight μ r *
                  (pointedWeight μ U.1.1 U.1.2 *
                    ((U.1.1.generationSize g₂ : ℝ≥0∞)⁻¹ * I)) := by
                apply tsum_congr
                intro r
                ring
              _ = (∑' r : PlaneTree, weight μ r) *
                  (pointedWeight μ U.1.1 U.1.2 *
                    ((U.1.1.generationSize g₂ : ℝ≥0∞)⁻¹ * I)) := by
                rw [ENNReal.tsum_mul_right]
              _ = _ := by rw [hsum, one_mul]; ring
          · simp [hU]
        _ = _ := by rw [ENNReal.tsum_mul_right]


end BGW.Spine.GenerationTailCutAux
