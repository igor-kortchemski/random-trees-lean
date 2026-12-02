/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Metric identification quotients

The chain pseudometric below a symmetric family of zero-cost prescribed pairs, its separation
quotient, projection bounds, functoriality, and Gromov--Hausdorff comparisons under retractions
and common isometric realizations.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped ENNReal NNReal Topology

namespace BGW.MetricMeasure.IdentificationQuotient

universe u v

/-- The unordered version of membership in the prescribed oriented pair family. -/
def IsPrescribedPair {ι : Type*} {X : Type*} (a b : ι → X) (u v : X) : Prop :=
  ∃ i, (u = a i ∧ v = b i) ∨ (u = b i ∧ v = a i)

open scoped Classical in
/-- The premetric assigns zero cost to both orientations of every prescribed pair. -/
noncomputable def preNNDist {ι : Type*} {X : Type*} [PseudoMetricSpace X]
    (a b : ι → X) (u v : X) : ℝ≥0 :=
  if IsPrescribedPair a b u v then 0 else nndist u v

/-- Every diagonal premetric cost is zero, including a prescribed diagonal pair. -/
theorem preNNDist_self {ι : Type*} {X : Type*} [PseudoMetricSpace X]
    (a b : ι → X) (u : X) : preNNDist a b u u = 0 := by
  unfold preNNDist
  split_ifs <;> simp

/-- The premetric is symmetric because both pair orientations have zero cost. -/
theorem preNNDist_comm {ι : Type*} {X : Type*} [PseudoMetricSpace X]
    (a b : ι → X) (u v : X) : preNNDist a b u v = preNNDist a b v u := by
  classical
  have hcomm : IsPrescribedPair a b u v ↔ IsPrescribedPair a b v u := by
    constructor <;> rintro ⟨i, hi | hi⟩
    · exact ⟨i, Or.inr ⟨hi.2, hi.1⟩⟩
    · exact ⟨i, Or.inl ⟨hi.2, hi.1⟩⟩
    · exact ⟨i, Or.inr ⟨hi.2, hi.1⟩⟩
    · exact ⟨i, Or.inl ⟨hi.2, hi.1⟩⟩
  unfold preNNDist
  rw [if_congr hcomm rfl rfl, nndist_comm]

/-- The one-list chain infimum of `preNNDist`, the formula of Mathlib's
`PseudoMetricSpace.ofPreNNDist`. `dist_proj_eq_sInf_eqvGenChain` identifies the projected
distance with the form of the infimum in [CurienDuquesneKortchemskiManolescu2015]. -/
noncomputable def chainNNDist {ι : Type*} {X : Type*} [PseudoMetricSpace X]
    (a b : ι → X) (u v : X) : ℝ≥0 :=
  ⨅ l : List X, ((u :: l).zipWith (preNNDist a b) (l ++ [v])).sum

private theorem dist_le_chain_iInf {X Y : Type*} [PseudoMetricSpace Y]
    (d : X → X → ℝ≥0) (g : X → Y)
    (hleg : ∀ u v, dist (g u) (g v) ≤ (d u v : ℝ)) (u v : X) :
    dist (g u) (g v) ≤ ↑(⨅ l : List X, ((u :: l).zipWith d (l ++ [v])).sum) := by
  rw [NNReal.coe_iInf]
  apply le_ciInf
  intro l
  induction l generalizing u with
  | nil => simpa using hleg u v
  | cons w l ih =>
      simp only [List.cons_append, List.zipWith, List.sum_cons, NNReal.coe_add]
      exact (dist_triangle _ _ _).trans (add_le_add (hleg u w) (ih w))

/-- Fresh carrier for the chain pseudometric, avoiding any instance change on `X`. The metric
instance on `X` and the families `a b` are deliberately unused by the field: they give each
pair family its own carrier type with its own pseudometric instance. -/
structure Point {ι : Type*} {X : Type*} [PseudoMetricSpace X] (a b : ι → X) where
  /-- The represented point of the original space. -/
  toX : X

/-- The maximal pseudometric below the premetric, obtained from its finite chains. -/
noncomputable instance Point.instPseudoMetricSpace {ι : Type*} {X : Type*}
    [PseudoMetricSpace X] (a b : ι → X) : PseudoMetricSpace (Point a b) :=
  PseudoMetricSpace.ofPreNNDist
    (fun u v ↦ preNNDist a b u.toX v.toX)
    (fun u ↦ preNNDist_self a b u.toX)
    (fun u v ↦ preNNDist_comm a b u.toX v.toX)

/-- The metric separation quotient of the fresh chain-pseudometric carrier. -/
abbrev Space {ι : Type*} {X : Type*} [PseudoMetricSpace X] (a b : ι → X) :=
  SeparationQuotient (Point a b)

/-- Canonical projection from the original space into the identification quotient. -/
noncomputable def proj {ι : Type*} {X : Type*} [PseudoMetricSpace X]
    (a b : ι → X) (u : X) : Space a b :=
  SeparationQuotient.mk (Point.mk u : Point a b)

/-- The projected distance is the one-list chain infimum `chainNNDist`. -/
theorem dist_proj {ι : Type*} {X : Type*} [PseudoMetricSpace X]
    (a b : ι → X) (u v : X) :
    dist (proj a b u) (proj a b v) = chainNNDist a b u v := by
  unfold chainNNDist
  change dist (Point.mk u : Point a b) (Point.mk v) = _
  rw [PseudoMetricSpace.dist_ofPreNNDist]
  apply NNReal.coe_inj.2
  let e : Point a b ≃ X :=
    { toFun := Point.toX, invFun := Point.mk,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine (List.map_surjective_iff.2 e.surjective).iInf_congr _ fun l ↦ ?_
  induction l generalizing u with
  | nil => simp
  | cons w l ih =>
      change preNNDist a b u w.toX +
        (((w.toX :: List.map e l).zipWith (preNNDist a b)
          (List.map e l ++ [v])).sum) = _
      rw [ih w.toX]
      rfl

private theorem exists_eqvGenChain_of_list {ι X : Type*} [PseudoMetricSpace X]
    (a b : ι → X) (u v : X) (l : List X) :
    ∃ (m : ℕ) (p q : Fin (m + 1) → X), p 0 = u ∧ q (Fin.last m) = v ∧
      (∀ i : Fin m, Relation.EqvGen (IsPrescribedPair a b) (q i.castSucc) (p i.succ)) ∧
      ∑ j, dist (p j) (q j) =
        (((u :: l).zipWith (preNNDist a b) (l ++ [v])).sum : ℝ≥0) := by
  induction l generalizing u with
  | nil =>
      by_cases h : IsPrescribedPair a b u v
      · let p : Fin 2 → X := Fin.cases u (fun _ ↦ v)
        refine ⟨1, p, p, by simp [p], by change v = v; rfl, ?_, ?_⟩
        · intro i
          fin_cases i
          exact Relation.EqvGen.rel _ _ h
        · simp [p, preNNDist, h]
      · refine ⟨0, fun _ ↦ u, fun _ ↦ v, rfl, rfl, ?_, ?_⟩
        · intro i
          exact Fin.elim0 i
        · simp [preNNDist, h]
  | cons w l ih =>
      obtain ⟨m, p, q, hp0, hqlast, hjumps, hsum⟩ := ih w
      by_cases h : IsPrescribedPair a b u w
      · let p' : Fin (m + 2) → X := Fin.cases u p
        let q' : Fin (m + 2) → X := Fin.cases u q
        refine ⟨m + 1, p', q', by simp [p'], ?_, ?_, ?_⟩
        · change q (Fin.last m) = v
          exact hqlast
        · intro i
          refine Fin.cases ?_ (fun j : Fin m ↦ ?_) i
          · change Relation.EqvGen (IsPrescribedPair a b) u (p 0)
            rw [hp0]
            exact Relation.EqvGen.rel _ _ h
          · simpa [p', q'] using hjumps j
        · rw [Fin.sum_univ_succ]
          simp only [p', q', Fin.cases_zero, Fin.cases_succ, dist_self, zero_add]
          simpa [preNNDist, h] using hsum
      · let p' : Fin (m + 2) → X := Fin.cases u p
        let q' : Fin (m + 2) → X := Fin.cases w q
        refine ⟨m + 1, p', q', by simp [p'], ?_, ?_, ?_⟩
        · change q (Fin.last m) = v
          exact hqlast
        · intro i
          refine Fin.cases ?_ (fun j : Fin m ↦ ?_) i
          · change Relation.EqvGen (IsPrescribedPair a b) w (p 0)
            rw [hp0]
            exact Relation.EqvGen.refl w
          · simpa [p', q'] using hjumps j
        · rw [Fin.sum_univ_succ]
          simp only [p', q', Fin.cases_zero, Fin.cases_succ]
          simpa [preNNDist, h] using hsum

private theorem dist_eq_zero_of_eqvGen {ι X Y : Type*} [PseudoMetricSpace Y]
    (a b : ι → X) (g : X → Y)
    (hpairs : ∀ i, dist (g (a i)) (g (b i)) = 0) {u v : X}
    (h : Relation.EqvGen (IsPrescribedPair a b) u v) : dist (g u) (g v) = 0 := by
  induction h with
  | rel x y h =>
      obtain ⟨i, hi | hi⟩ := h
      · rw [hi.1, hi.2, hpairs i]
      · rw [hi.1, hi.2, dist_comm, hpairs i]
  | refl x => exact dist_self _
  | symm x y _ ih => exact dist_comm _ _ |>.trans ih
  | trans x y z _ _ hxy hyz =>
      apply le_antisymm _ dist_nonneg
      calc
        dist (g x) (g z) ≤ dist (g x) (g y) + dist (g y) (g z) := dist_triangle _ _ _
        _ = 0 := by rw [hxy, hyz, add_zero]
        _ ≤ 0 := le_rfl

private theorem dist_le_sum_eqvGenChain {ι X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (a b : ι → X) (g : X → Y) (hg : LipschitzWith 1 g)
    (hpairs : ∀ i, dist (g (a i)) (g (b i)) = 0) {m : ℕ}
    (p q : Fin (m + 1) → X)
    (hjumps : ∀ i : Fin m,
      Relation.EqvGen (IsPrescribedPair a b) (q i.castSucc) (p i.succ)) :
    dist (g (p 0)) (g (q (Fin.last m))) ≤ ∑ j, dist (p j) (q j) := by
  induction m with
  | zero => simpa using hg.dist_le_mul (p 0) (q 0)
  | succ m ih =>
      let p' : Fin (m + 1) → X := fun i ↦ p i.castSucc
      let q' : Fin (m + 1) → X := fun i ↦ q i.castSucc
      have hprefix := ih p' q' (fun i ↦ by simpa [p', q'] using hjumps i.castSucc)
      have hzero := dist_eq_zero_of_eqvGen a b g hpairs (hjumps (Fin.last m))
      have hlast := hg.dist_le_mul (p (Fin.last m).succ) (q (Fin.last m).succ)
      rw [Fin.sum_univ_castSucc]
      calc
        dist (g (p 0)) (g (q (Fin.last (m + 1)))) =
            dist (g (p' 0)) (g (q (Fin.last m).succ)) := by rfl
        _ ≤ dist (g (p' 0)) (g (q' (Fin.last m))) +
            dist (g (q' (Fin.last m))) (g (q (Fin.last m).succ)) := dist_triangle _ _ _
        _ ≤ (∑ j, dist (p' j) (q' j)) +
            (dist (g (q' (Fin.last m))) (g (p (Fin.last m).succ)) +
              dist (g (p (Fin.last m).succ)) (g (q (Fin.last m).succ))) :=
          add_le_add hprefix (dist_triangle _ _ _)
        _ ≤ (∑ j, dist (p' j) (q' j)) + dist (p (Fin.last m).succ) (q (Fin.last m).succ) := by
          rw [hzero, zero_add]
          simpa using hlast
        _ = (∑ j : Fin (m + 1), dist (p j.castSucc) (q j.castSucc)) +
            dist (p (Fin.last (m + 1))) (q (Fin.last (m + 1))) := by rfl

/-- Projection does not increase distance. -/
theorem dist_proj_le {ι : Type*} {X : Type*} [PseudoMetricSpace X]
    (a b : ι → X) (u v : X) : dist (proj a b u) (proj a b v) ≤ dist u v := by
  change dist (Point.mk u : Point a b) (Point.mk v) ≤ dist u v
  exact (PseudoMetricSpace.dist_ofPreNNDist_le _ _ _ _ _).trans (by
    by_cases h : IsPrescribedPair a b u v
    · simp [preNNDist, h, dist_nonneg]
    · simp [preNNDist, h])

/-- The quotient projection is 1-Lipschitz; surjectivity is `proj_surjective`. -/
theorem lipschitzWith_proj {ι : Type*} {X : Type*} [PseudoMetricSpace X]
    (a b : ι → X) : LipschitzWith 1 (proj a b) := by
  exact LipschitzWith.mk_one (dist_proj_le a b)

/-- Every quotient point is represented by a point of the original space. -/
theorem proj_surjective {ι : Type*} {X : Type*} [PseudoMetricSpace X]
    (a b : ι → X) : Function.Surjective (proj a b) := by
  intro z
  obtain ⟨w, rfl⟩ := SeparationQuotient.surjective_mk z
  exact ⟨w.toX, rfl⟩

/-- Both endpoints of every prescribed pair have the same projection. -/
theorem proj_left_eq_right {ι : Type*} {X : Type*} [PseudoMetricSpace X]
    (a b : ι → X) (i : ι) : proj a b (a i) = proj a b (b i) := by
  rw [← dist_eq_zero]
  apply le_antisymm _ dist_nonneg
  rw [dist_proj]
  unfold chainNNDist
  rw [← NNReal.coe_zero, NNReal.coe_le_coe]
  exact (ciInf_le (OrderBot.bddBelow _) []).trans_eq (by
    have h : IsPrescribedPair a b (a i) (b i) := ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    simp [preNNDist, h])

/-- The chain infimum of [CurienDuquesneKortchemskiManolescu2015] uses paid legs
`dist (p j) (q j)` joined by jumps in the equivalence relation generated by the prescribed
pairs. Each jump expands into finitely many zero-cost pair steps. The direct chain (`m = 0`)
lies in the set, so this real infimum is not a junk value. -/
theorem dist_proj_eq_sInf_eqvGenChain {ι : Type*} {X : Type*} [PseudoMetricSpace X]
    (a b : ι → X) (u v : X) :
    dist (proj a b u) (proj a b v) =
      sInf {c : ℝ | ∃ (m : ℕ) (p q : Fin (m + 1) → X), p 0 = u ∧ q (Fin.last m) = v ∧
        (∀ i : Fin m, Relation.EqvGen (IsPrescribedPair a b) (q i.castSucc) (p i.succ)) ∧
        ∑ j, dist (p j) (q j) = c} := by
  let C := {c : ℝ | ∃ (m : ℕ) (p q : Fin (m + 1) → X), p 0 = u ∧ q (Fin.last m) = v ∧
    (∀ i : Fin m, Relation.EqvGen (IsPrescribedPair a b) (q i.castSucc) (p i.succ)) ∧
      ∑ j, dist (p j) (q j) = c}
  have hC : BddBelow C := by
    refine ⟨0, ?_⟩
    rintro c ⟨m, p, q, hp, hq, hj, rfl⟩
    exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have hne : C.Nonempty := by
    refine ⟨dist u v, 0, fun _ ↦ u, fun _ ↦ v, rfl, rfl, ?_, by simp⟩
    exact fun i ↦ Fin.elim0 i
  change dist (proj a b u) (proj a b v) = sInf C
  apply le_antisymm
  · apply le_csInf hne
    rintro c ⟨m, p, q, hp, hq, hj, rfl⟩
    rw [← hp, ← hq]
    exact dist_le_sum_eqvGenChain a b (proj a b) (lipschitzWith_proj a b)
      (fun i ↦ by rw [proj_left_eq_right, dist_self]) p q hj
  · rw [dist_proj]
    unfold chainNNDist
    rw [NNReal.coe_iInf]
    apply le_ciInf
    intro l
    obtain ⟨m, p, q, hp, hq, hj, hsum⟩ := exists_eqvGenChain_of_list a b u v l
    exact csInf_le hC ⟨m, p, q, hp, hq, hj, hsum⟩

/-- A compact original space has compact identification quotient. -/
noncomputable instance Space.instCompactSpace {ι : Type*} {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] (a b : ι → X) : CompactSpace (Space a b) :=
  Function.Surjective.compactSpace (lipschitzWith_proj a b).continuous (proj_surjective a b)

/-- The quotient is nonempty when its original space is nonempty. -/
noncomputable instance Space.instNonempty {ι : Type*} {X : Type*} [PseudoMetricSpace X]
    [Nonempty X] (a b : ι → X) : Nonempty (Space a b) :=
  Nonempty.map (proj a b) inferInstance

/-- Universal lower bound: a 1-Lipschitz map that puts both ends of every prescribed pair at
distance zero is bounded by the quotient distance. Hence a compatible pseudometric that
separates two points also separates their projections. The quotient may still identify more
than the generated equivalence relation, for example a limit of points that are all
identified with one point. -/
theorem le_dist_proj {ι : Type*} {X : Type*} {Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (a b : ι → X) (g : X → Y) (hg : LipschitzWith 1 g)
    (hpairs : ∀ i, dist (g (a i)) (g (b i)) = 0) (u v : X) :
    dist (g u) (g v) ≤ dist (proj a b u) (proj a b v) := by
  rw [dist_proj]
  unfold chainNNDist
  apply dist_le_chain_iInf (preNNDist a b) g
  intro u v
  by_cases h : IsPrescribedPair a b u v
  · simp only [preNNDist, h, ↓reduceIte, NNReal.coe_zero]
    obtain ⟨i, hi | hi⟩ := h
    · rw [hi.1, hi.2, hpairs i]
    · rw [hi.1, hi.2, dist_comm, hpairs i]
  · simpa [preNNDist, h] using hg.dist_le_mul u v

/-- A 1-Lipschitz map respecting prescribed pairs contracts the quotient distance. A source pair
may map to either orientation of a target pair or to a diagonal pair. -/
theorem dist_proj_map_le {ι : Type*} {ι' : Type*} {X : Type u} {X' : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace X'] {a b : ι → X} {a' b' : ι' → X'}
    (f : X → X') (hf : LipschitzWith 1 f)
    (hpairs : ∀ i, IsPrescribedPair a' b' (f (a i)) (f (b i)) ∨ f (a i) = f (b i))
    (u v : X) :
    dist (proj a' b' (f u)) (proj a' b' (f v)) ≤ dist (proj a b u) (proj a b v) := by
  conv_rhs => rw [dist_proj]
  unfold chainNNDist
  apply dist_le_chain_iInf (preNNDist a b) (fun u ↦ proj a' b' (f u))
  intro u v
  by_cases h : IsPrescribedPair a b u v
  · simp only [preNNDist, h, ↓reduceIte, NNReal.coe_zero]
    obtain ⟨i, hi | hi⟩ := h
    · have hp := hpairs i
      rw [← hi.1, ← hi.2] at hp
      rcases hp with ⟨j, hj | hj⟩ | heq
      · rw [hj.1, hj.2, proj_left_eq_right, dist_self]
      · rw [hj.1, hj.2, ← proj_left_eq_right a' b' j, dist_self]
      · rw [heq, dist_self]
    · have hp := hpairs i
      rw [← hi.1, ← hi.2] at hp
      rcases hp with ⟨j, hj | hj⟩ | heq
      · rw [hj.1, hj.2, ← proj_left_eq_right a' b' j, dist_self]
      · rw [hj.1, hj.2, proj_left_eq_right, dist_self]
      · rw [heq, dist_self]
  · calc
      dist (proj a' b' (f u)) (proj a' b' (f v)) ≤ dist (f u) (f v) :=
        dist_proj_le _ _ _ _
      _ ≤ dist u v := by simpa using hf.dist_le_mul u v
      _ = (preNNDist a b u v : ℝ) := by simp [preNNDist, h]

/-- Adding prescribed pairs can only decrease the quotient distance. -/
theorem dist_proj_subfamily_le {ι : Type*} {X : Type*} [PseudoMetricSpace X]
    (a b : ι → X) (s : Set ι) (u v : X) :
    dist (proj a b u) (proj a b v) ≤
      dist (proj (fun i : s ↦ a i) (fun i : s ↦ b i) u)
        (proj (fun i : s ↦ a i) (fun i : s ↦ b i) v) := by
  simpa using dist_proj_map_le (a := fun i : s ↦ a i) (b := fun i : s ↦ b i)
    (a' := a) (b' := b) id LipschitzWith.id (fun i ↦ Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩) u v

/-- Pointwise equality of the two endpoint families yields a canonical isometry respecting the
projections. This is the generic invariance used for finite-tuple extension. -/
theorem exists_isometryEquiv_of_eq {ι : Type*} {X : Type*} [PseudoMetricSpace X]
    {a b a' b' : ι → X} (ha : ∀ i, a i = a' i) (hb : ∀ i, b i = b' i) :
    ∃ e : Space a b ≃ᵢ Space a' b', ∀ u, e (proj a b u) = proj a' b' u := by
  have haa : a = a' := funext ha
  have hbb : b = b' := funext hb
  subst a'
  subst b'
  exact ⟨IsometryEquiv.refl (Space a b), fun _ ↦ rfl⟩

/-- Generic `2ε` quotient comparison. The map `r` is 1-Lipschitz, moves every point by at
most `ε`, fixes both ends of the pairs in `s` and collapses every other prescribed pair.
Idempotence is not needed. -/
theorem ghDist_le_of_retraction {ι : Type*} {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] (a b : ι → X) (s : Set ι) (r : X → X)
    (hr : LipschitzWith 1 r)
    (hfix : ∀ i ∈ s, r (a i) = a i ∧ r (b i) = b i)
    (hcollapse : ∀ i, i ∉ s → r (a i) = r (b i)) {ε : ℝ}
    (hclose : ∀ u, dist u (r u) ≤ ε) :
    GromovHausdorff.ghDist
      (Space (fun i : s ↦ a i) (fun i : s ↦ b i)) (Space a b) ≤ 2 * ε := by
  let as : s → X := fun i ↦ a i
  let bs : s → X := fun i ↦ b i
  have hforward : ∀ i, IsPrescribedPair a b (as i) (bs i) ∨ as i = bs i := by
    intro i
    exact Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  have hbackward : ∀ i, IsPrescribedPair as bs (r (a i)) (r (b i)) ∨
      r (a i) = r (b i) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨ha, hb⟩ := hfix i hi
      exact Or.inl ⟨⟨i, hi⟩, Or.inl ⟨by simpa [as] using ha, by simpa [bs] using hb⟩⟩
    · exact Or.inr (hcollapse i hi)
  let Fcore : Point as bs → Space a b := fun q ↦ proj a b q.toX
  have hFcore : ∀ p q : Point as bs, Inseparable p q → Fcore p = Fcore q := by
    intro p q hpq
    rw [← dist_eq_zero]
    have hle := dist_proj_map_le (a := as) (b := bs) (a' := a) (b' := b)
      id LipschitzWith.id hforward p.toX q.toX
    have hzero : dist (proj as bs p.toX) (proj as bs q.toX) = 0 := by
      change dist p q = 0
      exact Metric.inseparable_iff.1 hpq
    exact (hle.trans (le_of_eq hzero)).antisymm dist_nonneg
  let F : Space as bs → Space a b := SeparationQuotient.lift Fcore hFcore
  have hF (u : X) : F (proj as bs u) = proj a b u := rfl
  have hdist_forward (u v : X) :
      dist (F (proj as bs u)) (F (proj as bs v)) ≤
        dist (proj as bs u) (proj as bs v) := by
    rw [hF, hF]
    exact dist_proj_subfamily_le a b s u v
  have hdist_backward (u v : X) :
      dist (proj as bs (r u)) (proj as bs (r v)) ≤
        dist (proj a b u) (proj a b v) := by
    exact dist_proj_map_le r hr hbackward u v
  have hε : 0 ≤ ε := by
    obtain ⟨u⟩ := ‹Nonempty X›
    exact dist_nonneg.trans (hclose u)
  calc
    GromovHausdorff.ghDist (Space as bs) (Space a b) ≤ 0 + (2 * ε) / 2 + ε := by
      apply GromovHausdorff.ghDist_le_of_approx_subsets (s := Set.univ) (fun x ↦ F x.1)
      · intro x
        exact ⟨x, Set.mem_univ x, by simp⟩
      · intro y
        obtain ⟨u, rfl⟩ := proj_surjective a b y
        refine ⟨⟨proj as bs u, Set.mem_univ _⟩, ?_⟩
        simpa [hF] using hε
      · rintro ⟨x, hx⟩ ⟨y, hy⟩
        obtain ⟨u, rfl⟩ := proj_surjective as bs x
        obtain ⟨v, rfl⟩ := proj_surjective as bs y
        change |dist (proj as bs u) (proj as bs v) -
          dist (F (proj as bs u)) (F (proj as bs v))| ≤ 2 * ε
        have hfwd := hdist_forward u v
        rw [hF, hF] at hfwd
        have hbk := hdist_backward u v
        have hu : dist (proj as bs u) (proj as bs (r u)) ≤ ε :=
          (dist_proj_le as bs u (r u)).trans (hclose u)
        have hv : dist (proj as bs (r v)) (proj as bs v) ≤ ε := by
          rw [dist_comm]
          exact (dist_proj_le as bs v (r v)).trans (hclose v)
        have htri := dist_triangle4 (proj as bs u) (proj as bs (r u))
          (proj as bs (r v)) (proj as bs v)
        rw [hF, hF]
        rw [abs_le]
        constructor <;> linarith
    _ = 2 * ε := by ring

/-- Two isometries with Hausdorff and corresponding-pair errors at most `ε` control the
identification quotients by an explicit linear factor of `Nat.card`. The proof uses real-valued
1-Lipschitz extensions and collapses one interval per prescribed pair. The constant is nonsharp. -/
theorem ghDist_le_of_coupling {ι : Type*} [Finite ι]
    {X : Type u} {Y : Type v} {Z : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [MetricSpace Z] (f : X → Z) (g : Y → Z)
    (hf : Isometry f) (hg : Isometry g)
    (a b : ι → X) (a' b' : ι → Y) {ε : ℝ}
    (hH : hausdorffDist (range f) (range g) ≤ ε)
    (ha : ∀ i, dist (f (a i)) (g (a' i)) ≤ ε)
    (hb : ∀ i, dist (f (b i)) (g (b' i)) ≤ ε) :
    GromovHausdorff.ghDist (Space a b) (Space a' b') ≤
      (16 * ((Nat.card ι : ℝ) + 1)) * ε := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hε : 0 ≤ ε := hausdorffDist_nonneg.trans hH
  have near {s t : Set Z} (hs : IsCompact s) (ht : IsCompact t)
      (hs' : s.Nonempty) (ht' : t.Nonempty) (h : hausdorffDist s t ≤ ε)
      {z : Z} (hz : z ∈ s) : ∃ w ∈ t, dist z w ≤ ε := by
    obtain ⟨w, hw, heq⟩ := ht.exists_infDist_eq_dist ht' z
    exact ⟨w, hw, heq ▸ (infDist_le_hausdorffDist_of_mem hz
      (hausdorffEDist_ne_top_of_nonempty_of_bounded hs' ht'
        hs.isBounded ht.isBounded)).trans h⟩
  have hx (x : X) : ∃ y : Y, dist (f x) (g y) ≤ ε := by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := near (isCompact_range hf.continuous)
      (isCompact_range hg.continuous) (range_nonempty f) (range_nonempty g) hH (mem_range_self x)
    exact ⟨y, hy⟩
  have hy (y : Y) : ∃ x : X, dist (f x) (g y) ≤ ε := by
    rw [hausdorffDist_comm] at hH
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := near (isCompact_range hg.continuous)
      (isCompact_range hf.continuous) (range_nonempty g) (range_nonempty f) hH (mem_range_self y)
    exact ⟨x, by rwa [dist_comm]⟩
  -- An ambient quotient restricts isometrically to a subspace containing its prescribed pairs.
  have subspace (S : Set Z) (p q : ι → S) (z w : S) :
      dist (proj (Subtype.val ∘ p) (Subtype.val ∘ q) z.val)
          (proj (Subtype.val ∘ p) (Subtype.val ∘ q) w.val) =
        dist (proj p q z) (proj p q w) := by
    apply le_antisymm
    · exact dist_proj_map_le Subtype.val isometry_subtype_coe.lipschitzWith
        (fun i ↦ Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩) z w
    · let D : S → ℝ := fun s ↦ dist (proj p q s) (proj p q w)
      let L : Z → ℝ := Function.extend Subtype.val D (fun _ ↦ 0)
      have hL (s : S) : L s.val = D s := Subtype.val_injective.extend_apply D _ s
      have hLip : LipschitzOnWith 1 L S := by
        apply LipschitzOnWith.mk_one
        intro x hx y hy
        rw [hL ⟨x, hx⟩, hL ⟨y, hy⟩, Real.dist_eq]
        exact (abs_dist_sub_le _ _ _).trans (dist_proj_le p q ⟨x, hx⟩ ⟨y, hy⟩)
      obtain ⟨M, hM, hML⟩ := hLip.extend_real
      have heq (s : S) : M s.val = D s := (hML s.property).symm.trans (hL s)
      have hbnd := le_dist_proj (Subtype.val ∘ p) (Subtype.val ∘ q) M hM
        (fun i ↦ by
          change dist (M (p i).val) (M (q i).val) = 0
          rw [heq, heq]
          dsimp only [D]
          rw [proj_left_eq_right p q i, dist_self]) z.val w.val
      rw [heq, heq] at hbnd
      simpa [D, Real.dist_eq, abs_of_nonneg dist_nonneg] using hbnd
  have imageX (x x' : X) :
      dist (proj (f ∘ a) (f ∘ b) (f x)) (proj (f ∘ a) (f ∘ b) (f x')) =
        dist (proj a b x) (proj a b x') := by
    let e := hf.isometryEquivOnRange
    refine (subspace (range f) (e ∘ a) (e ∘ b) (e x) (e x')).trans ?_
    apply le_antisymm
    · exact dist_proj_map_le e e.isometry.lipschitzWith
        (fun i ↦ Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩) x x'
    · simpa using dist_proj_map_le (a := e ∘ a) (b := e ∘ b) (a' := a) (b' := b)
        e.symm e.symm.isometry.lipschitzWith (fun i ↦ Or.inl ⟨i, Or.inl
          ⟨e.symm_apply_apply _, e.symm_apply_apply _⟩⟩) (e x) (e x')
  have imageY (y y' : Y) :
      dist (proj (g ∘ a') (g ∘ b') (g y)) (proj (g ∘ a') (g ∘ b') (g y')) =
        dist (proj a' b' y) (proj a' b' y') := by
    let e := hg.isometryEquivOnRange
    refine (subspace (range g) (e ∘ a') (e ∘ b') (e y) (e y')).trans ?_
    apply le_antisymm
    · exact dist_proj_map_le e e.isometry.lipschitzWith
        (fun i ↦ Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩) y y'
    · simpa using dist_proj_map_le (a := e ∘ a') (b := e ∘ b') (a' := a') (b' := b')
        e.symm e.symm.isometry.lipschitzWith (fun i ↦ Or.inl ⟨i, Or.inl
          ⟨e.symm_apply_apply _, e.symm_apply_apply _⟩⟩) (e y) (e y')
  -- Collapsing one interval of the real line preserves the Lipschitz bound.
  let cut (l r t : ℝ) := min t l + max 0 (t - r)
  have cut_move {l r : ℝ} (hlr : l ≤ r) (t : ℝ) : dist (cut l r t) t ≤ r - l := by
    by_cases h₁ : t ≤ l
    · simp [cut, min_eq_left h₁, max_eq_left (sub_nonpos.mpr (h₁.trans hlr)),
        sub_nonneg.mpr hlr]
    by_cases h₂ : t ≤ r
    · simp only [cut, min_eq_right (le_of_not_ge h₁), max_eq_left (sub_nonpos.mpr h₂),
        add_zero, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h₁))]
      linarith
    · simp only [cut, min_eq_right (hlr.trans (le_of_not_ge h₂)),
        max_eq_right (sub_nonneg.mpr (le_of_not_ge h₂)), Real.dist_eq]
      rw [show l + (t - r) - t = l - r by ring, abs_of_nonpos (sub_nonpos.mpr hlr)]
      linarith
  have cut_lip {l r : ℝ} (hlr : l ≤ r) : LipschitzWith 1 (cut l r) := by
    apply LipschitzWith.mk_one
    suffices mono : Monotone (cut l r) ∧ Monotone (fun t ↦ t - cut l r t) by
      intro x y
      rcases le_total x y with h | h
      · rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (mono.1 h)),
          abs_of_nonpos (sub_nonpos.mpr h)]
        have := mono.2 h
        dsimp only at this
        linarith
      · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (mono.1 h)),
          abs_of_nonneg (sub_nonneg.mpr h)]
        have := mono.2 h
        dsimp only at this
        linarith
    constructor
    · intro x y h
      exact add_le_add (min_le_min h le_rfl) (max_le_max le_rfl (sub_le_sub_right h r))
    · have heq (t : ℝ) : t - cut l r t = max 0 (min (r - l) (t - l)) := by
        by_cases h₁ : t ≤ l
        · simp [cut, min_eq_left h₁, max_eq_left (sub_nonpos.mpr (h₁.trans hlr)),
            min_eq_right (sub_le_sub_right (h₁.trans hlr) l),
            max_eq_left (sub_nonpos.mpr h₁)]
        by_cases h₂ : t ≤ r
        · simp [cut, min_eq_right (le_of_not_ge h₁), max_eq_left (sub_nonpos.mpr h₂),
            min_eq_right (sub_le_sub_right h₂ l),
            max_eq_right (sub_nonneg.mpr (le_of_not_ge h₁))]
        · simp only [cut, min_eq_right (hlr.trans (le_of_not_ge h₂)),
            max_eq_right (sub_nonneg.mpr (le_of_not_ge h₂)),
            min_eq_left (sub_le_sub_right (le_of_not_ge h₂) l),
            max_eq_right (sub_nonneg.mpr hlr)]
          ring
      intro x y h
      dsimp only
      rw [heq, heq]
      exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right h l))
  have collapse (p q : ι → Z) (D : Z → ℝ) (hD : LipschitzWith 1 D)
      (hgap : ∀ i, dist (D (p i)) (D (q i)) ≤ 2 * ε) (s : Finset ι) :
      ∃ M : Z → ℝ, LipschitzWith 1 M ∧ (∀ i ∈ s, M (p i) = M (q i)) ∧
        (∀ z, dist (M z) (D z) ≤ 2 * (s.card : ℝ) * ε) := by
    suffices ∃ K : ℝ → ℝ, LipschitzWith 1 K ∧ (∀ i ∈ s, K (D (p i)) = K (D (q i))) ∧
        (∀ t, dist (K t) t ≤ 2 * (s.card : ℝ) * ε) by
      obtain ⟨K, hK, hpair, hmove⟩ := this
      exact ⟨K ∘ D, by simpa using hK.comp hD, hpair, fun z ↦ hmove (D z)⟩
    induction s using Finset.induction_on with
    | empty => exact ⟨id, LipschitzWith.id, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨K, hK, hpair, hmove⟩ := ih
      let d := K (D (p i))
      let e := K (D (q i))
      let l := min d e
      let r := max d e
      have hlr : l ≤ r := (min_le_left _ _).trans (le_max_left _ _)
      have hwidth : r - l ≤ 2 * ε := by
        have h := (show dist d e ≤ dist (D (p i)) (D (q i)) by
          simpa [d, e] using hK.dist_le_mul (D (p i)) (D (q i))).trans (hgap i)
        rcases le_total d e with hde | hed
        · simpa [l, r, min_eq_left hde, max_eq_right hde, Real.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr hde)] using h
        · simpa [l, r, min_eq_right hed, max_eq_left hed, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr hed)] using h
      refine ⟨cut l r ∘ K, by simpa using (cut_lip hlr).comp hK, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · change cut l r d = cut l r e
          have hcut (t : ℝ) (htl : l ≤ t) (htr : t ≤ r) : cut l r t = l := by
            simp [cut, min_eq_right htl, max_eq_left (sub_nonpos.mpr htr)]
          rw [hcut d (min_le_left _ _) (le_max_left _ _),
            hcut e (min_le_right _ _) (le_max_right _ _)]
        · exact congrArg (cut l r) (hpair j hj)
      · intro t
        change dist (cut l r (K t)) t ≤ _
        rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        have h := dist_triangle (cut l r (K t)) (K t) t
        linarith [cut_move hlr (K t), hmove t]
  let E := 4 * ((Nat.card ι : ℝ) + 1) * ε
  have directed (p q p' q' : ι → Z)
      (hp : ∀ i, dist (p i) (p' i) ≤ ε) (hq : ∀ i, dist (q i) (q' i) ≤ ε)
      {z w z' w' : Z} (hz : dist z z' ≤ ε) (hw : dist w w' ≤ ε) :
      dist (proj p' q' z') (proj p' q' w') ≤ dist (proj p q z) (proj p q w) + E := by
    let D : Z → ℝ := fun t ↦ dist (proj p' q' t) (proj p' q' w')
    have hD : LipschitzWith 1 D := LipschitzWith.mk_one fun s t ↦
      (show dist (D s) (D t) ≤ _ by
        rw [Real.dist_eq]; exact abs_dist_sub_le _ _ _).trans (dist_proj_le p' q' s t)
    have hstep (s t : Z) : dist (D s) (D t) ≤ dist s t := by
      simpa using hD.dist_le_mul s t
    have hgap (i : ι) : dist (D (p i)) (D (q i)) ≤ 2 * ε := by
      have h := dist_triangle4 (D (p i)) (D (p' i)) (D (q' i)) (D (q i))
      have hzero : dist (D (p' i)) (D (q' i)) = 0 := by
        dsimp only [D]
        rw [proj_left_eq_right p' q' i, dist_self]
      rw [hzero, dist_comm (D (q' i))] at h
      linarith [(hstep _ _).trans (hp i), (hstep _ _).trans (hq i)]
    obtain ⟨M, hM, hpair, hmove⟩ := collapse p q D hD hgap Finset.univ
    have hquot := le_dist_proj p q M hM
      (fun i ↦ by rw [hpair i (Finset.mem_univ i), dist_self]) z w
    have hz' := (hstep z z').trans hz
    have hw' := (hstep w w').trans hw
    have h₁ := dist_triangle4 (D z') (D z) (D w) (D w')
    have h₂ := dist_triangle4 (D z) (M z) (M w) (D w)
    have h₃ := hmove z
    have h₄ := hmove w
    rw [dist_comm (D z') (D z)] at h₁
    rw [dist_comm (D z) (M z)] at h₂
    have heq : dist (D z') (D w') = dist (proj p' q' z') (proj p' q' w') := by
      simp [D, abs_of_nonneg dist_nonneg]
    rw [heq] at h₁
    simp only [Finset.card_univ, ← Nat.card_eq_fintype_card] at h₃ h₄
    dsimp only [E]
    linarith
  have distort {x x' : X} {y y' : Y} (h₁ : dist (f x) (g y) ≤ ε)
      (h₂ : dist (f x') (g y') ≤ ε) :
      |dist (proj a b x) (proj a b x') - dist (proj a' b' y) (proj a' b' y')| ≤ E := by
    have hXY := directed (f ∘ a) (f ∘ b) (g ∘ a') (g ∘ b') ha hb h₁ h₂
    have hYX := directed (g ∘ a') (g ∘ b') (f ∘ a) (f ∘ b)
      (fun i ↦ by simpa [dist_comm] using ha i) (fun i ↦ by simpa [dist_comm] using hb i)
      (show dist (g y) (f x) ≤ ε by rwa [dist_comm])
      (show dist (g y') (f x') ≤ ε by rwa [dist_comm])
    rw [imageX, imageY] at hXY hYX
    rw [abs_le]
    constructor <;> linarith
  choose F hF using hx
  choose rep hrep using proj_surjective a b
  let Φ : ↥(Set.univ : Set (Space a b)) → Space a' b' :=
    fun z ↦ proj a' b' (F (rep z.val))
  calc
    GromovHausdorff.ghDist (Space a b) (Space a' b') ≤ 0 + E / 2 + E := by
      apply GromovHausdorff.ghDist_le_of_approx_subsets Φ
      · exact fun z ↦ ⟨z, mem_univ z, by simp⟩
      · intro w
        obtain ⟨y, rfl⟩ := proj_surjective a' b' w
        obtain ⟨x, hxy⟩ := hy y
        refine ⟨⟨proj a b x, mem_univ _⟩, ?_⟩
        have h := distort hxy (hF (rep (proj a b x)))
        simpa [Φ, hrep, abs_neg, abs_of_nonneg dist_nonneg] using h
      · intro z w
        change |dist z.val w.val - dist (Φ z) (Φ w)| ≤ E
        simpa [Φ, hrep] using distort (hF (rep z.val)) (hF (rep w.val))
    _ ≤ _ := by
      have h : 0 ≤ ((Nat.card ι : ℝ) + 1) * ε := by positivity
      dsimp only [E]
      linarith

end BGW.MetricMeasure.IdentificationQuotient
