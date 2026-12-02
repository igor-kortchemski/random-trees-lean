/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.Exploration
public import BGW.Combinatorics.Dissection.DualTree
import BGW.Combinatorics.Dissection.GeodesicAux

/-!
# Geodesic comparison for a dissection

The drawn planted dual, its boundary addresses and the deterministic height comparison
in [CurienHaasKortchemski2015], §2.2.
-/

@[expose] public section

namespace BGW.Combinatorics.Dissection

open BGW.PlaneTree Internal

attribute [local instance 1000] Classical.propDecidable

/-- The finite type of native [CurienHaasKortchemski2015] internal-face labels. Its interpretation
as polygon
faces uses the genuine-polygon premise `2 ≤ n` of the planted-dual specification. -/
noncomputable abbrev ClockwiseDualFaces {n : ℕ} (D : ClockwiseDissection (n + 1)) : Type :=
  ↥((clockwiseDarts D).image (clockwiseFaceOf D))

/-- The labelling component of the decomposition of `IsClockwiseMirroredPlantedDual`. -/
noncomputable abbrev ClockwiseDualLabelling {n : ℕ} (D : ClockwiseDissection (n + 1)) (t : PlantedTree) :=
  t.1.Vertex ≃ (ClockwiseDualFaces D ⊕ Fin (n + 1))

/-- Asymmetric incidence component of `IsClockwiseMirroredPlantedDual`. At `Sum.inl G`, `d` is a
diagonal dart whose reverse `(d.2,d.1)` lies in `G`. At `Sum.inr i`, `d` is exactly the
clockwise boundary dart `(i,i-1)`, computed in `Fin (n+1)` and wrapping to `(0,n)` at `i=0`.
Boundary darts never connect to internal faces. -/
def ClockwiseDualConnects {n : ℕ} (D : ClockwiseDissection (n + 1)) (d : Dart n)
    (x : ClockwiseDualFaces D ⊕ Fin (n + 1)) : Prop :=
  match x with
  | Sum.inl G => s(d.1, d.2) ∈ D.dissection.diagonals ∧ (d.2, d.1) ∈ G.1
  | Sum.inr i => d = (i, i - 1)

/-- The root, adjacency and ordered-child decomposition of
`IsClockwiseMirroredPlantedDual`. Child `i` precedes child `j` iff the face-dart of `j` is reached strictly
before that of `i`, with witnesses `0<r<s<F.card`. Nothing is asserted when no starting dart
`a` from the parent face exists. -/
def IsClockwiseMirroredPlantedDualLabel {n : ℕ} (D : ClockwiseDissection (n + 1)) (t : PlantedTree)
    (label : ClockwiseDualLabelling D t) : Prop := by
  let adjacent : (ClockwiseDualFaces D ⊕ Fin (n + 1)) →
      (ClockwiseDualFaces D ⊕ Fin (n + 1)) → Prop := fun x y =>
    match x, y with
    | Sum.inl F, _ => ∃ d ∈ F.1, ClockwiseDualConnects D d y
    | Sum.inr _, Sum.inl G => ∃ d ∈ G.1, ClockwiseDualConnects D d x
    | Sum.inr _, Sum.inr _ => False
  exact label ⟨[], BGW.PlaneTree.isVertex_nil t.1⟩ = Sum.inr 0 ∧
    (∀ u v, t.1.vertexGraph.Adj u v ↔ adjacent (label u) (label v)) ∧
    ∀ (p u : t.1.Vertex) (k : ℕ) (F : ClockwiseDualFaces D),
      p.1 ++ [k] = u.1 → label u = Sum.inl F →
      ∀ a ∈ F.1, ClockwiseDualConnects D a (label p) →
        ∀ (v w : t.1.Vertex) (i j : ℕ),
          v.1 = u.1 ++ [i] → w.1 = u.1 ++ [j] →
          (i < j ↔ ∃ b ∈ F.1, ∃ c ∈ F.1,
            ClockwiseDualConnects D b (label v) ∧ ClockwiseDualConnects D c (label w) ∧
            ∃ r s : ℕ, 0 < r ∧ r < s ∧ s < F.1.card ∧
              (clockwiseNextDart D)^[r] a = c ∧ (clockwiseNextDart D)^[s] a = b)

/-- Definitional bridge from the existential specification to its exposed
labelling decomposition, using the asymmetric `ClockwiseDualConnects`. -/
theorem isClockwiseMirroredPlantedDual_iff_exists_label {n : ℕ} (D : ClockwiseDissection (n + 1))
    (t : PlantedTree) :
    IsClockwiseMirroredPlantedDual D t ↔ 2 ≤ n ∧ ∃ label, IsClockwiseMirroredPlantedDualLabel D t label := by
  constructor
  · rintro ⟨hn, label, hroot, hadj, horder⟩
    refine ⟨hn, label, hroot, ?_, ?_⟩
    · intro u v
      have h := hadj u v
      generalize label u = x at h ⊢
      generalize label v = y at h ⊢
      cases x <;> cases y <;> exact h
    · intro p u k F hpu hu a ha hp v w i j hv hw
      have ho := horder p u k F hpu hu a ha (by
        generalize label p = x at hp ⊢
        cases x <;> exact hp) v w i j hv hw
      generalize label v = y at ho ⊢
      generalize label w = z at ho ⊢
      cases y <;> cases z <;> exact ho
  · rintro ⟨hn, label, hroot, hadj, horder⟩
    refine ⟨hn, label, hroot, ?_, ?_⟩
    · intro u v
      have h := hadj u v
      generalize label u = x at h ⊢
      generalize label v = y at h ⊢
      cases x <;> cases y <;> exact h
    · intro p u k F hpu hu a ha hp v w i j hv hw
      have hp' : ClockwiseDualConnects D a (label p) := by
        generalize label p = x at hp
        cases x <;> exact hp
      have ho := horder p u k F hpu hu a ha hp' v w i j hv hw
      generalize label v = y at ho ⊢
      generalize label w = z at ho ⊢
      cases y <;> cases z <;> exact ho

/-- The drawn planted mirror has a witnessing labelling. -/
theorem exists_isClockwiseMirroredPlantedDualLabel {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1)) :
    ∃ label : ClockwiseDualLabelling D (plantTree (clockwiseSuccessorDualTree hn D).mirror),
      IsClockwiseMirroredPlantedDualLabel D (plantTree (clockwiseSuccessorDualTree hn D).mirror) label := by
  exact ((isClockwiseMirroredPlantedDual_iff_exists_label D _).mp
    ((isClockwiseMirroredPlantedDual_iff_eq_plant_mirror hn D _).mpr rfl)).2

/-- Exterior incidence is exactly the clockwise boundary dart, with modular `i-1`. -/
@[simp] theorem ClockwiseDualConnects_inr {n : ℕ} (D : ClockwiseDissection (n + 1))
    (d : Dart n) (i : Fin (n + 1)) :
    ClockwiseDualConnects D d (Sum.inr i) ↔ d = (i, i - 1) := by
  rfl

/-- The planted-dual address inverse to the exterior label `Sum.inr k`. -/
noncomputable def clockwiseBoundaryDual {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (k : Fin (n + 1)) : (plantTree (clockwiseSuccessorDualTree hn D).mirror).1.Vertex :=
  (Classical.choose (exists_isClockwiseMirroredPlantedDualLabel hn D)).symm (Sum.inr k)

/-- Every witnessing labelling gives the same boundary inverse at `Sum.inr k`. -/
theorem clockwiseBoundaryDual_eq_of_label {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (k : Fin (n + 1)) {label : ClockwiseDualLabelling D (plantTree (clockwiseSuccessorDualTree hn D).mirror)}
    (hlabel : IsClockwiseMirroredPlantedDualLabel D (plantTree (clockwiseSuccessorDualTree hn D).mirror) label) :
    label.symm (Sum.inr k) = clockwiseBoundaryDual hn D k := by
  let t := clockwiseSuccessorDualTree hn D
  let other := Classical.choose (exists_isClockwiseMirroredPlantedDualLabel hn D)
  have hother : IsClockwiseMirroredPlantedDualLabel D (plantTree t.mirror) other :=
    Classical.choose_spec (exists_isClockwiseMirroredPlantedDualLabel hn D)
  have spanLabel (L : ClockwiseDualLabelling D (plantTree t.mirror))
      (hL : IsClockwiseMirroredPlantedDualLabel D (plantTree t.mirror) L) :
      ∃ e : t.Vertex ≃ Span (reflect D.dissection),
        e ⟨[], isVertex_nil t⟩ = top hn _ ∧
        (∀ u v, t.vertexGraph.Adj u v ↔ e v ∈ kids (e u) ∨ e u ∈ kids (e v)) ∧
        SpanLabelOrdered e ∧
        ∀ u, L (mirroredPlantVertex t (Sum.inr u)) =
          clockwiseLabelEquiv (geodesicFaceModel hn D)
            (Sum.inr (spanNodeEquiv hn _ (e u))) := by
    have ha : ∀ a b, (plantTree t.mirror).1.vertexGraph.Adj a b ↔
        clockwiseAdj (geodesicFaceModel hn D) (L a) (L b) := by
      intro a b
      have h := hL.2.1 a b
      generalize L a = x at h ⊢
      generalize L b = y at h ⊢
      cases x <;> cases y <;> exact h
    have ho : ClockwiseTreeOrder (geodesicFaceModel hn D) (plantTree t.mirror).1 L := by
      intro p u i F hpu hF a ha' hp v w j l hv hw
      have hp' : ClockwiseDualConnects D a (L p) := by
        generalize L p = x at hp ⊢
        cases x <;> exact hp
      have h := hL.2.2 p u i F hpu hF a ha' hp' v w j l hv hw
      generalize L v = x at h ⊢
      generalize L w = y at h ⊢
      cases x <;> cases y <;> exact h
    exact exists_mirroredSpanLabel hn t L hL.1 ha ho
  obtain ⟨e, er, ea, eo, el⟩ := spanLabel label hlabel
  obtain ⟨f, fr, fa, fo, fl⟩ := spanLabel other hother
  have hEq : label = other := by
    apply Equiv.ext
    intro u
    obtain ⟨q, rfl⟩ := (mirroredPlantVertex t).surjective u
    rcases q with ⟨⟩ | v
    · exact hlabel.1.trans hother.1.symm
    · rw [el, fl, orderedSpanLabelling_eq hn e f er ea eo fr fa fo]
  change label.symm (Sum.inr k) = other.symm (Sum.inr k)
  rw [hEq]

/-- Every witnessing labelling sends the boundary address to `Sum.inr k`. -/
theorem label_clockwiseBoundaryDual {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (k : Fin (n + 1)) {label : ClockwiseDualLabelling D (plantTree (clockwiseSuccessorDualTree hn D).mirror)}
    (hlabel : IsClockwiseMirroredPlantedDualLabel D (plantTree (clockwiseSuccessorDualTree hn D).mirror) label) :
    label (clockwiseBoundaryDual hn D k) = Sum.inr k := by
  rw [← clockwiseBoundaryDual_eq_of_label hn D k hlabel]
  exact label.apply_symm_apply _

/-- The boundary address corresponds exactly to the clockwise dart `(k,k-1)`, with
`k-1` in `Fin (n+1)`, hence `(0,n)` when `k=0`. -/
theorem clockwiseDualConnects_boundaryDual {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (k : Fin (n + 1)) {label : ClockwiseDualLabelling D (plantTree (clockwiseSuccessorDualTree hn D).mirror)}
    (hlabel : IsClockwiseMirroredPlantedDualLabel D (plantTree (clockwiseSuccessorDualTree hn D).mirror) label)
    (d : Dart n) :
    ClockwiseDualConnects D d (label (clockwiseBoundaryDual hn D k)) ↔ d = (k, k - 1) := by
  rw [label_clockwiseBoundaryDual hn D k hlabel]
  exact ClockwiseDualConnects_inr D d k

/-- The exterior root side is sent to the planted root address `[]`. -/
@[simp] theorem clockwiseBoundaryDual_zero {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1)) :
    clockwiseBoundaryDual hn D 0 =
      ⟨[], BGW.PlaneTree.isVertex_nil (plantTree (clockwiseSuccessorDualTree hn D).mirror).1⟩ := by
  let label := Classical.choose (exists_isClockwiseMirroredPlantedDualLabel hn D)
  have hlabel : IsClockwiseMirroredPlantedDualLabel D (plantTree (clockwiseSuccessorDualTree hn D).mirror) label :=
    Classical.choose_spec (exists_isClockwiseMirroredPlantedDualLabel hn D)
  apply label.injective
  rw [label_clockwiseBoundaryDual hn D 0 hlabel]
  exact hlabel.1.symm

/-- Every nonzero exterior side is an outdegree-zero vertex of the planted dual. -/
theorem degreeAt_clockwiseBoundaryDual {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    {k : Fin (n + 1)} (hk : k ≠ 0) :
    (plantTree (clockwiseSuccessorDualTree hn D).mirror).1.degreeAt (clockwiseBoundaryDual hn D k).1 = 0 := by
  let t := clockwiseSuccessorDualTree hn D
  let label := Classical.choose (exists_isClockwiseMirroredPlantedDualLabel hn D)
  have hlabel : IsClockwiseMirroredPlantedDualLabel D (plantTree t.mirror) label :=
    Classical.choose_spec (exists_isClockwiseMirroredPlantedDualLabel hn D)
  have ha : ∀ a b, (plantTree t.mirror).1.vertexGraph.Adj a b ↔
      clockwiseAdj (geodesicFaceModel hn D) (label a) (label b) := by
    intro a b
    have h := hlabel.2.1 a b
    generalize label a = x at h ⊢
    generalize label b = y at h ⊢
    cases x <;> cases y <;> exact h
  have ho : ClockwiseTreeOrder (geodesicFaceModel hn D) (plantTree t.mirror).1 label := by
    intro p u i F hpu hF a ha' hp v w j l hv hw
    have hp' : ClockwiseDualConnects D a (label p) := by
      generalize label p = x at hp ⊢
      cases x <;> exact hp
    have h := hlabel.2.2 p u i F hpu hF a ha' hp' v w j l hv hw
    generalize label v = x at h ⊢
    generalize label w = y at h ⊢
    cases x <;> cases y <;> exact h
  obtain ⟨e, er, ea, eo, el⟩ := exists_mirroredSpanLabel hn t label hlabel.1 ha ho
  have hkLabel := label_clockwiseBoundaryDual hn D k hlabel
  obtain ⟨q, hq⟩ := (mirroredPlantVertex t).surjective (clockwiseBoundaryDual hn D k)
  rcases q with ⟨⟩ | u
  · exact (hk (Sum.inr.inj (hkLabel.symm.trans ((congrArg label hq).symm.trans hlabel.1)))).elim
  have hside := (el u).symm.trans ((congrArg label hq).trans hkLabel)
  obtain ⟨hw, _⟩ := span_of_exterior hn (e u) hside
  obtain ⟨s, hs⟩ := u.2
  rw [← hq, mirroredPlantVertex_degree hs,
    (spanLabel_child_indices hn e er ea eo u hs).1, kids_eq_nil_of_width_eq_one hw]
  rfl

/-- Auxiliary looplessness statement for the native boundary graph. Public because the
public structure body depends on it under the module system. -/
theorem not_isEdge_self {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (u : Fin (n + 1)) : ¬ IsEdge D.dissection s(u,u) := by
  rintro (⟨i, hi⟩ | hd)
  · have hdiag : (boundarySide i).IsDiag := by
      rw [← hi]
      exact Sym2.mk_isDiag_iff.mpr rfl
    rw [boundarySide, Sym2.mk_isDiag_iff] at hdiag
    have heq : (0 : Fin (n + 1)) = 1 := by
      calc
        0 = i - i := by simp
        _ = (i + 1) - i := by rw [← hdiag]
        _ = 1 := by abel
    have hv := congrArg Fin.val heq
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 1)] at hv
    omega
  · exact (D.dissection.isDiagonal s(u,u) hd).1 (Sym2.mk_isDiag_iff.mpr rfl)

/-- The native undirected dissection graph on boundary vertices, using exactly `IsEdge`.
The premise `hn : 2 ≤ n` is a domain fence used for looplessness: at `n=0`, the size-zero
boundary side `boundarySide 0 = s(0,0)` is a loop. The cases `n=0` and `n=1` are outside the
genuine-polygon domain; the premise also matches `clockwiseSuccessorDualTree hn D`. -/
def ClockwiseDissection.graph {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1)) :
    SimpleGraph (Fin (n + 1)) where
  Adj u v := IsEdge D.dissection s(u,v)
  symm.symm u v h := by
    rw [Sym2.eq_swap]
    exact h
  loopless.irrefl u h := not_isEdge_self hn D u h

/-- Adjacency in the native graph is precisely a boundary side or selected diagonal. -/
@[simp] theorem ClockwiseDissection.graph_adj {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (u v : Fin (n + 1)) : (ClockwiseDissection.graph hn D).Adj u v ↔ IsEdge D.dissection s(u,v) := by
  rfl

/-- The native dissection graph of a genuine polygon is connected. -/
theorem ClockwiseDissection.graph_connected {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1)) :
    (ClockwiseDissection.graph hn D).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun k => ?_⟩
  have hreach : ∀ m : ℕ, ∀ hm : m < n + 1,
      (ClockwiseDissection.graph hn D).Reachable 0 ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact SimpleGraph.Reachable.rfl
    | succ m ih =>
      intro hm
      have hm' : m < n + 1 := by omega
      apply (ih hm').trans
      apply SimpleGraph.Adj.reachable
      rw [ClockwiseDissection.graph_adj]
      refine Or.inl ⟨⟨m, hm'⟩, ?_⟩
      simp only [boundarySide]
      congr 1
      apply Fin.ext
      simp [Fin.val_add, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
  simpa using hreach k.1 k.2

/-- The deterministic root-to-boundary comparison of [CurienHaasKortchemski2015] on the drawn
planted
dual
([CurienHaasKortchemski2015], §2.2). -/
theorem abs_clockwiseGraph_dist_zero_sub_explorationHeight_le_one {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1)) :
    |((ClockwiseDissection.graph hn D).dist 0 k : ℝ) -
      (explorationHeight (plantTree (clockwiseSuccessorDualTree hn D).mirror).1
        (clockwiseBoundaryDual hn D k).1 : ℝ)| ≤ 1 := by
  by_cases hk : k = 0
  · subst k
    simp
  let t := clockwiseSuccessorDualTree hn D
  let label := Classical.choose (exists_isClockwiseMirroredPlantedDualLabel hn D)
  have hlabel : IsClockwiseMirroredPlantedDualLabel D (plantTree t.mirror) label :=
    Classical.choose_spec (exists_isClockwiseMirroredPlantedDualLabel hn D)
  have ha : ∀ a b, (plantTree t.mirror).1.vertexGraph.Adj a b ↔
      clockwiseAdj (geodesicFaceModel hn D) (label a) (label b) := by
    intro a b
    have h := hlabel.2.1 a b
    generalize label a = x at h ⊢
    generalize label b = y at h ⊢
    cases x <;> cases y <;> exact h
  have ho : ClockwiseTreeOrder (geodesicFaceModel hn D) (plantTree t.mirror).1 label := by
    intro p u i F hpu hF a ha' hp v w j l hv hw
    have hp' : ClockwiseDualConnects D a (label p) := by
      generalize label p = x at hp ⊢
      cases x <;> exact hp
    have h := hlabel.2.2 p u i F hpu hF a ha' hp' v w j l hv hw
    generalize label v = x at h ⊢
    generalize label w = y at h ⊢
    cases x <;> cases y <;> exact h
  obtain ⟨e, er, ea, eo, el⟩ := exists_mirroredSpanLabel hn t label hlabel.1 ha ho
  have hkLabel := label_clockwiseBoundaryDual hn D k hlabel
  obtain ⟨q, hq⟩ := (mirroredPlantVertex t).surjective (clockwiseBoundaryDual hn D k)
  rcases q with ⟨⟩ | u
  · exact (hk (Sum.inr.inj (hkLabel.symm.trans ((congrArg label hq).symm.trans hlabel.1)))).elim
  have hside := (el u).symm.trans ((congrArg label hq).trans hkLabel)
  obtain ⟨_, hindex⟩ := span_of_exterior hn (e u) hside
  have hV (a b : Fin (n + 1)) :
      (ClockwiseDissection.graph hn D).Adj (geodesicChart n a) (geodesicChart n b) ↔
        IsEdge (reflect D.dissection) s(cutVertex a, cutVertex b) :=
    geodesicChart_isEdge hn D a b
  obtain ⟨h₁, h₂⟩ := explorationHeight_le_dist_lo hn (D.graph_connected hn) hV e er ea eo u
  rw [geodesicChart_last, hindex, hq] at h₁ h₂
  let H := explorationHeight (plantTree t.mirror).1 (clockwiseBoundaryDual hn D k).1
  have h₁' : (H : ℝ) ≤ (D.graph hn).dist 0 k := by exact_mod_cast h₁
  have h₂' : ((D.graph hn).dist 0 k : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast h₂
  change |((D.graph hn).dist 0 k : ℝ) - (H : ℝ)| ≤ 1
  rw [abs_le]
  constructor <;> linarith

end BGW.Combinatorics.Dissection
