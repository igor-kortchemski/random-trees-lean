/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.ReducedTree
public import BGW.MetricMeasure.GHPSeparation
public import BGW.MetricMeasure.IdentificationQuotient
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Gluing labelled real trees by metric identification

Attachments to preceding finite spans prescribe zero-cost pairs. Prefix restriction is isometric
on the retained span, later attachments cost at most twice the net radius, and quotient projection
does not increase Hausdorff dimension.

For a fixed number of labels, marked common realizations control the attachment points and
the Gromov--Hausdorff distance between the glued trees. Vanishing marked costs or infima give
convergence of the glued trees, also on an almost-sure event.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped ENNReal NNReal Topology

namespace BGW.ContinuumTrees.RealTree

open BGW.MetricMeasure

variable {X : Type*} [MetricSpace X]

private theorem span_mono_nat {m n : ℕ} (hmn : m ≤ n) (x : ℕ → X) :
    span (fun j : Fin (m + 1) ↦ x j) ⊆ span (fun j : Fin (n + 1) ↦ x j) := by
  intro z hz
  simp only [span, mem_iUnion] at hz ⊢
  obtain ⟨i, j, hz⟩ := hz
  exact ⟨Fin.castLE (Nat.add_le_add_right hmn 1) i,
    Fin.castLE (Nat.add_le_add_right hmn 1) j, hz⟩

/-- Span projection is 1-Lipschitz. The proof uses the moved gate identity and `FourPoint`. -/
theorem lipschitzWith_spanProjection {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (y : Fin (n + 1) → X) :
    LipschitzWith 1 (spanProjection h4 hseg y) := by
  apply LipschitzWith.mk_one
  intro z w
  let p := spanProjection h4 hseg y z
  let q := spanProjection h4 hseg y w
  have hzq := dist_triangle z w q
  have hwp := dist_triangle w z p
  rw [dist_eq_dist_spanProjection_add_dist h4 hseg y z (spanProjection_mem h4 hseg y w)] at hzq
  rw [dist_eq_dist_spanProjection_add_dist h4 hseg y w (spanProjection_mem h4 hseg y z)] at hwp
  change dist p q ≤ dist z w
  rw [dist_comm w z] at hwp
  dsimp only [p, q] at hzq hwp ⊢
  linarith [dist_comm p q]

/-- In application order, projection onto the larger span followed by projection onto the smaller
span collapses to projection onto the smaller span. -/
theorem spanProjection_spanProjection_of_subset {m n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (y : Fin (m + 1) → X)
    (z : Fin (n + 1) → X) (hyz : span y ⊆ span z) (u : X) :
    spanProjection h4 hseg y (spanProjection h4 hseg z u) = spanProjection h4 hseg y u := by
  apply eq_spanProjection h4 hseg y u _ (spanProjection_mem h4 hseg y _)
  intro q hq
  calc
    dist u (spanProjection h4 hseg y (spanProjection h4 hseg z u)) =
        dist u (spanProjection h4 hseg z u) +
          dist (spanProjection h4 hseg z u)
            (spanProjection h4 hseg y (spanProjection h4 hseg z u)) :=
      dist_eq_dist_spanProjection_add_dist h4 hseg z u
        (hyz (spanProjection_mem h4 hseg y _))
    _ ≤ dist u (spanProjection h4 hseg z u) +
          dist (spanProjection h4 hseg z u) q := by
      exact add_le_add le_rfl (dist_spanProjection_le h4 hseg y _ hq)
    _ = dist u q := (dist_eq_dist_spanProjection_add_dist h4 hseg z u (hyz hq)).symm

/-- The attachment `p_{i+1}` of [CurienDuquesneKortchemskiManolescu2015] is the projection
of the new label onto the span through `x i`. -/
noncomputable def attachmentPoint (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (i : ℕ) : X :=
  spanProjection h4 hseg (fun j : Fin (i + 1) ↦ x j) (x (i + 1))

/-- The first attachment is the zeroth label, `p₁ = x₀` in
[CurienDuquesneKortchemskiManolescu2015]. -/
theorem attachmentPoint_zero (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) :
    attachmentPoint h4 hseg x 0 = x 0 := by
  unfold attachmentPoint
  symm
  apply eq_spanProjection h4 hseg _ _ (x 0) (sample_mem_span _ 0)
  intro q hq
  have hqeq : q = x 0 := by
    simp only [span, mem_iUnion] at hq
    obtain ⟨i, j, hq⟩ := hq
    fin_cases i
    fin_cases j
    rw [mem_segment_iff] at hq
    change dist (x 0) q + dist q (x 0) = dist (x 0) (x 0) at hq
    have hd : dist q (x 0) = 0 := by
      rw [dist_self] at hq
      have hq' : dist q (x 0) + dist q (x 0) = 0 := by simpa [dist_comm] using hq
      linarith [dist_nonneg (x := q) (y := x 0)]
    exact dist_eq_zero.mp hd
  subst q
  simp

/-- A new label already in the preceding span, for instance a repeated label, has a diagonal
attachment pair. -/
theorem attachmentPoint_of_mem_span (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (i : ℕ)
    (hi : x (i + 1) ∈ span (fun j : Fin (i + 1) ↦ x j)) :
    attachmentPoint h4 hseg x i = x (i + 1) := by
  exact spanProjection_of_mem h4 hseg _ _ hi

/-- Active pair indices: exactly those satisfying `(i+1 : ℕ∞) < N`. -/
def GluIndex (N : ℕ∞) : Type := {i : ℕ // (i + 1 : ℕ∞) < N}

/-- Left endpoints of the active gluing pairs. -/
def gluLeft (x : ℕ → X) (N : ℕ∞) (i : GluIndex N) : X :=
  x (i.1 + 1)

/-- Right endpoints of the active gluing pairs, namely their preceding-span attachments. -/
noncomputable def gluRight (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : ℕ → X) (N : ℕ∞) (i : GluIndex N) : X :=
  attachmentPoint h4 hseg x i.1

/-- Metric identification quotient obtained by gluing every active label to its attachment.
Cutoffs `0` and `1` prescribe no pairs, `⊤` activates every pair, and the quotient identifies
points at zero chain distance. -/
abbrev Glu (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : ℕ → X) (N : ℕ∞) :=
  IdentificationQuotient.Space (gluLeft x N) (gluRight h4 hseg x N)

/-- Canonical projection from the labelled real tree to `Glu`. -/
noncomputable def gluProj (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : ℕ → X) (N : ℕ∞) (u : X) : Glu h4 hseg x N :=
  IdentificationQuotient.proj (gluLeft x N) (gluRight h4 hseg x N) u

/-- Labels make every `Glu` quotient nonempty, including cutoff zero. -/
noncomputable instance Glu.instNonempty (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (N : ℕ∞) :
    Nonempty (Glu h4 hseg x N) :=
  ⟨gluProj h4 hseg x N (x 0)⟩

/-- Every active label is identified with its attachment point. -/
theorem gluProj_label_eq (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) {N : ℕ∞}
    (i : GluIndex N) :
    gluProj h4 hseg x N (x (i.1 + 1)) =
      gluProj h4 hseg x N (attachmentPoint h4 hseg x i.1) := by
  exact IdentificationQuotient.proj_left_eq_right _ _ i

/-- Two labellings agreeing strictly below `N` have canonically isometric glued spaces, with the
isometry respecting projections. Finite tuples may therefore be extended arbitrarily. -/
theorem exists_gluIsometryEquiv_of_eq (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x y : ℕ → X) (N : ℕ∞)
    (hxy : ∀ i : ℕ, (i : ℕ∞) < N → x i = y i) :
    ∃ e : Glu h4 hseg x N ≃ᵢ Glu h4 hseg y N,
      ∀ u, e (gluProj h4 hseg x N u) = gluProj h4 hseg y N u := by
  apply IdentificationQuotient.exists_isometryEquiv_of_eq
  · intro i
    exact hxy (i.1 + 1) i.2
  · intro i
    unfold gluRight attachmentPoint
    congr 1
    · funext j
      apply hxy j
      exact lt_trans (by exact_mod_cast j.isLt) i.2
    · exact hxy (i.1 + 1) i.2

/-- The full and prefix quotients agree exactly on the span of the retained labels. -/
theorem dist_gluProj_prefix_eq (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) {N : ℕ∞} {k : ℕ}
    (hN : (k + 1 : ℕ∞) ≤ N) {u v : X}
    (hu : u ∈ span (fun j : Fin (k + 1) ↦ x j))
    (hv : v ∈ span (fun j : Fin (k + 1) ↦ x j)) :
    dist (gluProj h4 hseg x (k + 1 : ℕ∞) u) (gluProj h4 hseg x (k + 1 : ℕ∞) v) =
      dist (gluProj h4 hseg x N u) (gluProj h4 hseg x N v) := by
  let r := spanProjection h4 hseg (fun j : Fin (k + 1) ↦ x j)
  have hr : LipschitzWith 1 r := lipschitzWith_spanProjection h4 hseg _
  have hforward : ∀ i : GluIndex (k + 1 : ℕ∞),
      IdentificationQuotient.IsPrescribedPair (gluLeft x N) (gluRight h4 hseg x N)
        (gluLeft x (k + 1 : ℕ∞) i) (gluRight h4 hseg x (k + 1 : ℕ∞) i) ∨
        gluLeft x (k + 1 : ℕ∞) i = gluRight h4 hseg x (k + 1 : ℕ∞) i := by
    intro i
    exact Or.inl ⟨⟨i.1, lt_of_lt_of_le i.2 hN⟩, Or.inl ⟨rfl, rfl⟩⟩
  have hbackward : ∀ i : GluIndex N,
      IdentificationQuotient.IsPrescribedPair (gluLeft x (k + 1 : ℕ∞))
        (gluRight h4 hseg x (k + 1 : ℕ∞)) (r (gluLeft x N i))
        (r (gluRight h4 hseg x N i)) ∨ r (gluLeft x N i) = r (gluRight h4 hseg x N i) := by
    intro i
    by_cases hi : (i.1 + 1 : ℕ∞) < (k + 1 : ℕ∞)
    · have hik : i.1 + 1 < k + 1 := by exact_mod_cast hi
      apply Or.inl
      refine ⟨⟨i.1, hi⟩, Or.inl ⟨?_, ?_⟩⟩
      · exact spanProjection_of_mem h4 hseg _ _ (sample_mem_span _ ⟨i.1 + 1, hik⟩)
      · apply spanProjection_of_mem
        unfold gluRight attachmentPoint
        exact span_mono_nat (m := i.1) (n := k) (by omega) x
          (spanProjection_mem h4 hseg (fun j : Fin (i.1 + 1) ↦ x j) (x (i.1 + 1)))
    · apply Or.inr
      have hki : k ≤ i.1 := by
        have : k + 1 ≤ i.1 + 1 := by exact_mod_cast (not_lt.mp hi)
        omega
      change r (x (i.1 + 1)) = r (spanProjection h4 hseg (fun j : Fin (i.1 + 1) ↦ x j) _)
      exact (spanProjection_spanProjection_of_subset h4 hseg _ _ (span_mono_nat hki x) _).symm
  have hid := IdentificationQuotient.dist_proj_map_le (a := gluLeft x (k + 1 : ℕ∞))
    (b := gluRight h4 hseg x (k + 1 : ℕ∞)) (a' := gluLeft x N)
    (b' := gluRight h4 hseg x N) id LipschitzWith.id hforward u v
  have hmap := IdentificationQuotient.dist_proj_map_le (a := gluLeft x N)
    (b := gluRight h4 hseg x N) (a' := gluLeft x (k + 1 : ℕ∞))
    (b' := gluRight h4 hseg x (k + 1 : ℕ∞)) r hr hbackward u v
  rw [show r u = u from spanProjection_of_mem h4 hseg _ _ hu,
    show r v = v from spanProjection_of_mem h4 hseg _ _ hv] at hmap
  exact le_antisymm hmap hid

/-- For the metric identification quotient, discarding the pairs after a finite prefix costs
at most twice its net radius, as in `prop:lipschitz` of [CurienDuquesneKortchemskiManolescu2015]. -/
theorem ghDist_glu_prefix_le [CompactSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) {N : ℕ∞} {k : ℕ}
    (hN : (k + 1 : ℕ∞) ≤ N) :
    GromovHausdorff.ghDist (Glu h4 hseg x (k + 1 : ℕ∞)) (Glu h4 hseg x N) ≤
      2 * netRadius (fun j : Fin (k + 1) ↦ x j) := by
  let incl : GluIndex (k + 1 : ℕ∞) → GluIndex N :=
    fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hN⟩
  have hincl : Function.Injective incl := by
    intro i j hij
    exact Subtype.ext (congrArg (fun z : GluIndex N ↦ z.1) hij)
  let s : Set (GluIndex N) := Set.range incl
  let e0 : GluIndex (k + 1 : ℕ∞) ≃ s := Equiv.ofInjective incl hincl
  let a := gluLeft x N
  let b := gluRight h4 hseg x N
  let ak := gluLeft x (k + 1 : ℕ∞)
  let bk := gluRight h4 hseg x (k + 1 : ℕ∞)
  let ar : s → X := fun i ↦ a i
  let br : s → X := fun i ↦ b i
  let r := spanProjection h4 hseg (fun j : Fin (k + 1) ↦ x j)
  have hr : LipschitzWith 1 r := lipschitzWith_spanProjection h4 hseg _
  have hpairF : ∀ i, IdentificationQuotient.IsPrescribedPair ar br (ak i) (bk i) ∨
      ak i = bk i := by
    intro i
    exact Or.inl ⟨e0 i, Or.inl ⟨rfl, rfl⟩⟩
  have hpairG : ∀ i, IdentificationQuotient.IsPrescribedPair ak bk (ar i) (br i) ∨
      ar i = br i := by
    intro i
    apply Or.inl
    refine ⟨e0.symm i, Or.inl ⟨?_, ?_⟩⟩
    · have hi : incl (e0.symm i) = i := congrArg Subtype.val (e0.apply_symm_apply i)
      have hidx : (e0.symm i).1 = i.1.1 :=
        congrArg (fun z : GluIndex N ↦ z.1) hi
      exact (congrArg (fun n ↦ x (n + 1)) hidx).symm
    · have hi : incl (e0.symm i) = i := congrArg Subtype.val (e0.apply_symm_apply i)
      have hidx : (e0.symm i).1 = i.1.1 :=
        congrArg (fun z : GluIndex N ↦ z.1) hi
      exact (congrArg (attachmentPoint h4 hseg x) hidx).symm
  have hdistF (u v : X) :
      dist (IdentificationQuotient.proj ar br u) (IdentificationQuotient.proj ar br v) ≤
        dist (IdentificationQuotient.proj ak bk u) (IdentificationQuotient.proj ak bk v) :=
    IdentificationQuotient.dist_proj_map_le id LipschitzWith.id hpairF u v
  have hdistG (u v : X) :
      dist (IdentificationQuotient.proj ak bk u) (IdentificationQuotient.proj ak bk v) ≤
        dist (IdentificationQuotient.proj ar br u) (IdentificationQuotient.proj ar br v) :=
    IdentificationQuotient.dist_proj_map_le id LipschitzWith.id hpairG u v
  let Fcore : IdentificationQuotient.Point ak bk → IdentificationQuotient.Space ar br :=
    fun q ↦ IdentificationQuotient.proj ar br q.toX
  have hFcore : ∀ p q : IdentificationQuotient.Point ak bk,
      Inseparable p q → Fcore p = Fcore q := by
    intro p q hpq
    rw [← dist_eq_zero]
    apply le_antisymm _ dist_nonneg
    apply (hdistF p.toX q.toX).trans
    change dist p q ≤ 0
    exact (Metric.inseparable_iff.1 hpq).le
  let Gcore : IdentificationQuotient.Point ar br → IdentificationQuotient.Space ak bk :=
    fun q ↦ IdentificationQuotient.proj ak bk q.toX
  have hGcore : ∀ p q : IdentificationQuotient.Point ar br,
      Inseparable p q → Gcore p = Gcore q := by
    intro p q hpq
    rw [← dist_eq_zero]
    apply le_antisymm _ dist_nonneg
    apply (hdistG p.toX q.toX).trans
    change dist p q ≤ 0
    exact (Metric.inseparable_iff.1 hpq).le
  let F : IdentificationQuotient.Space ak bk → IdentificationQuotient.Space ar br :=
    SeparationQuotient.lift Fcore hFcore
  let G : IdentificationQuotient.Space ar br → IdentificationQuotient.Space ak bk :=
    SeparationQuotient.lift Gcore hGcore
  have hF (u : X) : F (IdentificationQuotient.proj ak bk u) =
      IdentificationQuotient.proj ar br u := rfl
  have hG (u : X) : G (IdentificationQuotient.proj ar br u) =
      IdentificationQuotient.proj ak bk u := rfl
  have hFG (q : IdentificationQuotient.Space ak bk) : G (F q) = q := by
    obtain ⟨u, rfl⟩ := IdentificationQuotient.proj_surjective ak bk q
    rw [hF, hG]
  have hGF (q : IdentificationQuotient.Space ar br) : F (G q) = q := by
    obtain ⟨u, rfl⟩ := IdentificationQuotient.proj_surjective ar br q
    rw [hG, hF]
  let e : IdentificationQuotient.Space ak bk ≃ᵢ IdentificationQuotient.Space ar br :=
    { toEquiv := { toFun := F, invFun := G, left_inv := hFG, right_inv := hGF }
      isometry_toFun := by
        intro z w
        obtain ⟨u, rfl⟩ := IdentificationQuotient.proj_surjective ak bk z
        obtain ⟨v, rfl⟩ := IdentificationQuotient.proj_surjective ak bk w
        rw [hF, hF]
        rw [edist_dist, edist_dist]
        congr 1
        exact le_antisymm (hdistF u v) (hdistG u v) }
  have hfix : ∀ i ∈ s, r (a i) = a i ∧ r (b i) = b i := by
    rintro i ⟨j, rfl⟩
    have hik : j.1 + 1 < k + 1 := by exact_mod_cast j.2
    constructor
    · exact spanProjection_of_mem h4 hseg _ _ (sample_mem_span _ ⟨j.1 + 1, hik⟩)
    · apply spanProjection_of_mem
      exact span_mono_nat (m := j.1) (n := k) (by omega) x
        (spanProjection_mem h4 hseg (fun t : Fin (j.1 + 1) ↦ x t) (x (j.1 + 1)))
  have hcollapse : ∀ i, i ∉ s → r (a i) = r (b i) := by
    intro i hi
    have hki : k ≤ i.1 := by
      by_contra hnot
      have hlt : i.1 + 1 < k + 1 := by omega
      apply hi
      have hiN : (i.1 + 1 : ℕ∞) < (k + 1 : ℕ∞) := by exact_mod_cast hlt
      exact ⟨⟨i.1, hiN⟩, by apply Subtype.ext; rfl⟩
    exact (spanProjection_spanProjection_of_subset h4 hseg _ _ (span_mono_nat hki x) _).symm
  have : Nonempty X := ⟨x 0⟩
  have hclose : ∀ u, dist u (r u) ≤ netRadius (fun j : Fin (k + 1) ↦ x j) := by
    intro u
    rw [dist_spanProjection]
    apply (Metric.infDist_le_hausdorffDist_of_mem (Set.mem_univ u) ?_).trans
    · exact hausdorffDist_univ_span_le_netRadius _ isCompact_univ.isBounded
    · exact Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded Set.univ_nonempty
        (span_nonempty _) isCompact_univ.isBounded (isCompact_span h4 hseg _).isBounded
  have hgh := IdentificationQuotient.ghDist_le_of_retraction a b s r hr hfix hcollapse hclose
  have hspace : GromovHausdorff.toGHSpace (IdentificationQuotient.Space ak bk) =
      GromovHausdorff.toGHSpace (IdentificationQuotient.Space ar br) :=
    GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.2 ⟨e⟩
  calc
    GromovHausdorff.ghDist (Glu h4 hseg x (k + 1 : ℕ∞)) (Glu h4 hseg x N) =
        GromovHausdorff.ghDist (IdentificationQuotient.Space ar br)
          (IdentificationQuotient.Space a b) := by
      unfold GromovHausdorff.ghDist
      rw [hspace]
    _ ≤ 2 * netRadius (fun j : Fin (k + 1) ↦ x j) := hgh

/-- For dense labels, finite-prefix glued compacta converge to the infinitely glued compactum.
This is the deterministic `W_k` step of [CurienDuquesneKortchemskiManolescu2015], not a
random-tree convergence theorem. -/
theorem tendsto_ghDist_glu_prefix [CompactSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (hx : DenseRange x) :
    Tendsto
      (fun k : ℕ ↦ GromovHausdorff.ghDist (Glu h4 hseg x (k + 1 : ℕ∞))
        (Glu h4 hseg x ⊤)) atTop (𝓝 0) := by
  have hnet : Tendsto (fun k : ℕ ↦ netRadius (fun j : Fin (k + 1) ↦ x j)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcover : (Set.univ : Set X) ⊆ ⋃ n, Metric.ball (x n) (ε / 2) := by
      intro u _
      obtain ⟨n, hn⟩ := hx.exists_dist_lt u (by linarith : 0 < ε / 2)
      exact Set.mem_iUnion.2 ⟨n, hn⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun n ↦ Metric.ball (x n) (ε / 2))
      (fun _ ↦ isOpen_ball) hcover
    refine ⟨t.sup id + 1, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (netRadius_nonneg _)]
    have hle : netRadius (fun j : Fin (k + 1) ↦ x j) ≤ ε / 2 := by
      apply csInf_le ⟨0, fun r hr ↦ hr.1.le⟩
      refine ⟨by linarith, fun u ↦ ?_⟩
      have hu := ht (Set.mem_univ u)
      simp only [Set.mem_iUnion] at hu
      obtain ⟨n, hn⟩ := hu
      obtain ⟨hnt, hun⟩ := hn
      refine ⟨⟨n, ?_⟩, hun⟩
      have hnk : n ≤ k := (Finset.le_sup (f := id) hnt).trans
        (Nat.succ_le_iff.mp hk).le
      omega
    linarith
  apply squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ghDist_glu_prefix_le h4 hseg x le_top)
  simpa using tendsto_const_nhds.mul hnet

/-- Quotient projection does not increase Hausdorff dimension, giving the upper-bound mechanism
of `prop:hausdorff` in [CurienDuquesneKortchemskiManolescu2015]. -/
theorem dimH_univ_glu_le (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (N : ℕ∞) :
    dimH (univ : Set (Glu h4 hseg x N)) ≤ dimH (univ : Set X) := by
  have hrange : Set.range (IdentificationQuotient.proj (gluLeft x N)
      (gluRight h4 hseg x N)) = Set.univ := Set.range_eq_univ.mpr
    (IdentificationQuotient.proj_surjective _ _)
  rw [← hrange]
  exact (IdentificationQuotient.lipschitzWith_proj _ _).dimH_range_le

end BGW.ContinuumTrees.RealTree

/-! ## Part B. Continuity under marked couplings -/

namespace BGW.ContinuumTrees.RealTree

open BGW.MetricMeasure MeasureTheory

universe u

/-- At cutoff `k+1`, active indices are exactly `Fin k`. This non-instance equivalence supplies
finiteness and cardinality locally, including when `k = 0`. -/
def gluIndexEquivFin (k : ℕ) : GluIndex (k + 1 : ℕ∞) ≃ Fin k where
  toFun i := ⟨i.1, by
    have h : i.1 + 1 < k + 1 := by exact_mod_cast i.2
    omega⟩
  invFun i := ⟨i.1, by
    have h : i.1 + 1 < k + 1 := by omega
    exact_mod_cast h⟩
  left_inv i := Subtype.ext rfl
  right_inv i := Fin.ext rfl

section FixedCarrier

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

/-- The fixed-label cost of a common realization: the maximum of whole-image Hausdorff distance
and all `k+1` corresponding mark distances, including the zeroth mark. Compact domains make the
Hausdorff edistance finite, while marks witness nonemptiness; the compactness arguments restrict
the definition to compact carriers and are otherwise unused, hence the intentional
`@[nolint unusedArguments]`. -/
@[nolint unusedArguments]
noncomputable def markedCouplingCost [CompactSpace X] [CompactSpace Y] (k : ℕ)
    (C : GHPCoupling X Y) (x : ℕ → X) (y : ℕ → Y) : ℝ :=
  max (hausdorffDist (range C.left) (range C.right))
    (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (k + 1) ↦
      dist (C.left (x i)) (C.right (y i)))

variable [CompactSpace X] [CompactSpace Y]

/-- Marked cost is bounded by `r` exactly when the Hausdorff term and every corresponding mark
distance, including the zeroth mark, are bounded by `r`. -/
theorem markedCouplingCost_le_iff (k : ℕ) (C : GHPCoupling X Y)
    (x : ℕ → X) (y : ℕ → Y) {r : ℝ} :
    markedCouplingCost k C x y ≤ r ↔
      hausdorffDist (range C.left) (range C.right) ≤ r ∧
        ∀ i : Fin (k + 1), dist (C.left (x i)) (C.right (y i)) ≤ r := by
  simp [markedCouplingCost, Finset.sup'_le_iff]

/-- Marked coupling cost is nonnegative. -/
theorem markedCouplingCost_nonneg (k : ℕ) (C : GHPCoupling X Y)
    (x : ℕ → X) (y : ℕ → Y) : 0 ≤ markedCouplingCost k C x y := by
  exact hausdorffDist_nonneg.trans (le_max_left _ _)

/-- The whole-image Hausdorff distance is bounded by the marked coupling cost. -/
theorem hausdorffDist_le_markedCouplingCost (k : ℕ) (C : GHPCoupling X Y)
    (x : ℕ → X) (y : ℕ → Y) :
    hausdorffDist (range C.left) (range C.right) ≤ markedCouplingCost k C x y := by
  exact ((markedCouplingCost_le_iff k C x y).mp le_rfl).1

/-- Every corresponding mark distance, including the zeroth one, is bounded by the cost. -/
theorem dist_marked_le_markedCouplingCost (k : ℕ) (C : GHPCoupling X Y)
    (x : ℕ → X) (y : ℕ → Y) (i : Fin (k + 1)) :
    dist (C.left (x i)) (C.right (y i)) ≤ markedCouplingCost k C x y := by
  exact ((markedCouplingCost_le_iff k C x y).mp le_rfl).2 i

/-- The represented costs of all same-universe common realizations at a fixed label count. -/
private def markedCouplingCosts (k : ℕ) (x : ℕ → X) (y : ℕ → Y) : Set ℝ :=
  {r | ∃ C : GHPCoupling X Y, r = markedCouplingCost k C x y}

/-- Common realizations exist. The proof uses a private inline `metricSpaceSum` coupling on the
disjoint sum, with no public general existence theorem or instance. -/
private theorem markedCouplingCosts_nonempty (k : ℕ) (x : ℕ → X) (y : ℕ → Y) :
    (markedCouplingCosts k x y).Nonempty := by
  let : MetricSpace (X ⊕ Y) := metricSpaceSum
  let C : GHPCoupling X Y :=
    ⟨X ⊕ Y, inferInstance, Sum.inl, Sum.inr,
      Isometry.of_dist_eq (fun _ _ ↦ rfl), Isometry.of_dist_eq (fun _ _ ↦ rfl)⟩
  exact ⟨markedCouplingCost k C x y, C, rfl⟩

/-- Zero is a lower bound for every represented marked coupling cost. -/
private theorem markedCouplingCosts_bddBelow (k : ℕ) (x : ℕ → X) (y : ℕ → Y) :
    BddBelow (markedCouplingCosts k x y) := by
  refine ⟨0, ?_⟩
  rintro r ⟨C, rfl⟩
  exact markedCouplingCost_nonneg k C x y

/-- The fixed-label Gromov--Hausdorff infimum from
[CurienDuquesneKortchemskiManolescu2015], represented directly by common realizations. -/
noncomputable def markedGHDist (k : ℕ) (x : ℕ → X) (y : ℕ → Y) : ℝ :=
  sInf {r | ∃ C : GHPCoupling X Y, r = markedCouplingCost k C x y}

/-- The marked GH infimum is nonnegative. -/
theorem markedGHDist_nonneg (k : ℕ) (x : ℕ → X) (y : ℕ → Y) :
    0 ≤ markedGHDist k x y := by
  apply le_csInf (markedCouplingCosts_nonempty k x y)
  rintro r ⟨C, rfl⟩
  exact markedCouplingCost_nonneg k C x y

/-- Every common realization gives an upper bound for the marked GH infimum. -/
theorem markedGHDist_le (k : ℕ) (C : GHPCoupling X Y) (x : ℕ → X) (y : ℕ → Y) :
    markedGHDist k x y ≤ markedCouplingCost k C x y := by
  exact csInf_le (markedCouplingCosts_bddBelow k x y) ⟨C, rfl⟩

/-- A positive allowance supplies a coupling within that allowance of the marked GH infimum.
Taking the allowance `1/(n+1)` gives a near-optimal selection. -/
theorem exists_markedCouplingCost_lt_markedGHDist_add (k : ℕ) (x : ℕ → X) (y : ℕ → Y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : GHPCoupling X Y,
      markedCouplingCost k C x y < markedGHDist k x y + δ := by
  have hlt : sInf (markedCouplingCosts k x y) < markedGHDist k x y + δ :=
    lt_add_of_pos_right _ hδ
  obtain ⟨_, ⟨C, rfl⟩, hC⟩ :=
    (csInf_lt_iff (markedCouplingCosts_bddBelow k x y)
      (markedCouplingCosts_nonempty k x y)).mp hlt
  exact ⟨C, hC⟩

/-- Vanishing marked GH infima are equivalent to existence of couplings whose costs tend to zero.
The proof chooses within `1/(n+1)` of each infimum and makes no measurability assertion. -/
theorem tendsto_markedGHDist_iff_exists_coupling
    {E F : ℕ → Type u} [∀ n, MetricSpace (E n)] [∀ n, MetricSpace (F n)]
    [∀ n, CompactSpace (E n)] [∀ n, CompactSpace (F n)]
    (k : ℕ) (x : ∀ n, ℕ → E n) (y : ∀ n, ℕ → F n) :
    Tendsto (fun n ↦ markedGHDist k (x n) (y n)) atTop (𝓝 0) ↔
      ∃ C : ∀ n, GHPCoupling (E n) (F n),
        Tendsto (fun n ↦ markedCouplingCost k (C n) (x n) (y n)) atTop (𝓝 0) := by
  constructor
  · intro h
    have hex (n : ℕ) := exists_markedCouplingCost_lt_markedGHDist_add k (x n) (y n)
      (δ := 1 / ((n : ℝ) + 1)) (by positivity)
    choose C hC using hex
    refine ⟨C, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ markedCouplingCost_nonneg k (C n) (x n) (y n)) (fun n ↦ (hC n).le)⟩
    simpa using h.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · rintro ⟨C, hC⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC
      (fun n ↦ markedGHDist_nonneg k (x n) (y n)) (fun n ↦ markedGHDist_le k (C n) (x n) (y n))

/-! ## §C. Stability of attachments, nets, and glued trees -/

private theorem exists_right_near_marked (k : ℕ) (C : GHPCoupling X Y)
    (x : ℕ → X) (y : ℕ → Y) (z : X) :
    ∃ w : Y, dist (C.left z) (C.right w) ≤ markedCouplingCost k C x y := by
  have hX := isCompact_range C.left_isometry.continuous
  have hY := isCompact_range C.right_isometry.continuous
  have hneX : (range C.left).Nonempty := ⟨_, mem_range_self (x 0)⟩
  have hneY : (range C.right).Nonempty := ⟨_, mem_range_self (y 0)⟩
  obtain ⟨_, ⟨w, rfl⟩, hdist⟩ := hY.exists_infDist_eq_dist hneY (C.left z)
  refine ⟨w, ?_⟩
  rw [← hdist]
  exact (infDist_le_hausdorffDist_of_mem (mem_range_self z)
    (hausdorffEDist_ne_top_of_nonempty_of_bounded hneX hneY hX.isBounded hY.isBounded)).trans
      (hausdorffDist_le_markedCouplingCost k C x y)

/-- Attachment points are stable under a marked common realization. The bound uses all labels
through `x (i+1)` and `y (i+1)`, together with the whole-image Hausdorff term. -/
theorem dist_attachmentPoint_le_of_coupling (k : ℕ) (C : GHPCoupling X Y)
    (h4X : FourPoint X) (hsegX : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (h4Y : FourPoint Y) (hsegY : ∀ a b : Y, ∃ γ, IsSegment a b γ)
    (x : ℕ → X) (y : ℕ → Y) (i : Fin k) :
    dist (C.left (attachmentPoint h4X hsegX x i))
      (C.right (attachmentPoint h4Y hsegY y i)) ≤ 12 * markedCouplingCost k C x y := by
  let r := markedCouplingCost k C x y
  let Xs : Fin (i.val + 1) → X := fun j ↦ x j
  let Ys : Fin (i.val + 1) → Y := fun j ↦ y j
  let z := x (i.val + 1)
  let w := y (i.val + 1)
  let p := spanProjection h4X hsegX Xs z
  let q := spanProjection h4Y hsegY Ys w
  change dist (C.left p) (C.right q) ≤ 12 * r
  have hr : 0 ≤ r := markedCouplingCost_nonneg k C x y
  have hm (j : Fin (i.val + 1)) : dist (C.left (Xs j)) (C.right (Ys j)) ≤ r :=
    dist_marked_le_markedCouplingCost k C x y ⟨j, by omega⟩
  have hw : dist (C.left z) (C.right w) ≤ r :=
    dist_marked_le_markedCouplingCost k C x y i.succ
  obtain ⟨p', hp'⟩ := exists_right_near_marked k C x y p
  have hdis {a b : X} {a' b' : Y} (ha : dist (C.left a) (C.right a') ≤ r)
      (hb : dist (C.left b) (C.right b') ≤ r) : |dist a b - dist a' b'| ≤ 2 * r := by
    have h := dist_dist_dist_le (C.left a) (C.left b) (C.right a') (C.right b')
    rw [C.left_isometry.dist_eq, C.right_isometry.dist_eq, Real.dist_eq] at h
    exact h.trans (by linarith)
  have hX (j : Fin (i.val + 1)) : dist z (Xs j) = dist z p + dist p (Xs j) :=
    dist_eq_dist_spanProjection_add_dist h4X hsegX Xs z (sample_mem_span Xs j)
  have hY (j : Fin (i.val + 1)) : dist w (Ys j) = dist w q + dist q (Ys j) :=
    dist_eq_dist_spanProjection_add_dist h4Y hsegY Ys w (sample_mem_span Ys j)
  obtain ⟨j, l, hjl⟩ : ∃ j l, p ∈ segment (Xs j) (Xs l) := by
    simpa only [span, mem_iUnion] using spanProjection_mem h4X hsegX Xs z
  have hgap : dist w q ≤ dist z p + 3 * r := by
    have hs := mem_segment_iff.mp hjl
    rw [dist_comm (Xs j) p] at hs
    have htri := dist_triangle (Ys j) q (Ys l)
    rw [dist_comm (Ys j) q] at htri
    linarith [hX j, hX l, hY j, hY l,
      (abs_le.mp (hdis hw (hm j))).1, (abs_le.mp (hdis hw (hm l))).1,
      (abs_le.mp (hdis (hm j) (hm l))).2]
  have hprof (j : Fin (i.val + 1)) : dist p' (Ys j) ≤ dist q (Ys j) + 7 * r := by
    linarith [hX j, hY j, (abs_le.mp (hdis hp' (hm j))).1,
      (abs_le.mp (hdis hw (hm j))).2]
  obtain ⟨j', l', hjl'⟩ : ∃ j l, q ∈ segment (Ys j) (Ys l) := by
    simpa only [span, mem_iUnion] using spanProjection_mem h4Y hsegY Ys w
  have hs := mem_segment_iff.mp hjl'
  rw [dist_comm (Ys j') q] at hs
  have hfour := h4Y p' q (Ys j') (Ys l')
  have hclose : dist p' q ≤ 7 * r := by
    rcases le_max_iff.mp hfour with h | h <;> linarith [hprof j', hprof l']
  have htri := dist_triangle (C.left p) (C.right p') (C.right q)
  rw [C.right_isometry.dist_eq] at htri
  linarith

/-- A marked coupling transfers a strict finite-net radius with loss at most twice its cost.
This is also a forward interface for the later Brownian/net consumer. -/
theorem netRadius_le_of_coupling (k : ℕ) (C : GHPCoupling X Y)
    (x : ℕ → X) (y : ℕ → Y) :
    netRadius (fun j : Fin (k + 1) ↦ x j) ≤
      netRadius (fun j : Fin (k + 1) ↦ y j) + 2 * markedCouplingCost k C x y := by
  let r := markedCouplingCost k C x y
  let Xs : Fin (k + 1) → X := fun j ↦ x j
  let Ys : Fin (k + 1) → Y := fun j ↦ y j
  change netRadius Xs ≤ netRadius Ys + 2 * r
  apply sub_le_iff_le_add.mp
  obtain ⟨R, hR⟩ :=
    (isCompact_univ (X := Y)).isBounded.subset_closedBall (y 0)
  have hne : {t : ℝ | 0 < t ∧ IsNet Ys t}.Nonempty := by
    refine ⟨max 1 (R + 1), zero_lt_one.trans_le (le_max_left _ _), fun w ↦ ⟨0, ?_⟩⟩
    exact (hR (mem_univ w)).trans_lt ((lt_add_one R).trans_le (le_max_right _ _))
  apply le_csInf hne
  rintro t ⟨ht, hnet⟩
  apply sub_le_iff_le_add.mpr
  rw [netRadius]
  have hr : 0 ≤ r := markedCouplingCost_nonneg k C x y
  refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨by linarith, ?_⟩
  intro z
  obtain ⟨w, hw⟩ := exists_right_near_marked k C x y z
  obtain ⟨j, hj⟩ := hnet w
  have hm := dist_marked_le_markedCouplingCost k C x y j
  have h := dist_triangle4 (C.left z) (C.right w) (C.right (y j)) (C.left (x j))
  rw [C.left_isometry.dist_eq, C.right_isometry.dist_eq,
    dist_comm (C.right (y j)) (C.left (x j))] at h
  change dist w (y j) < t at hj
  refine ⟨j, ?_⟩
  change dist z (x j) < t + 2 * r
  linarith

/-- Quantitative fixed-label form of [CurienDuquesneKortchemskiManolescu2015],
`lem:gluecv`: attachment errors and the generic finite-pair estimate bound GH distance of the
two glued quotients by an explicit linear multiple of marked cost. -/
theorem ghDist_glu_le_of_coupling (k : ℕ) (C : GHPCoupling X Y)
    (h4X : FourPoint X) (hsegX : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (h4Y : FourPoint Y) (hsegY : ∀ a b : Y, ∃ γ, IsSegment a b γ)
    (x : ℕ → X) (y : ℕ → Y) :
    GromovHausdorff.ghDist (Glu h4X hsegX x (k + 1 : ℕ∞))
      (Glu h4Y hsegY y (k + 1 : ℕ∞)) ≤
        (192 * ((k : ℝ) + 1)) * markedCouplingCost k C x y := by
  let : Nonempty X := ⟨x 0⟩
  let : Nonempty Y := ⟨y 0⟩
  let e := gluIndexEquivFin k
  let : Finite (GluIndex (k + 1 : ℕ∞)) := Finite.of_injective e e.injective
  let r := markedCouplingCost k C x y
  have hr : 0 ≤ r := markedCouplingCost_nonneg k C x y
  have hcard : Nat.card (GluIndex (k + 1 : ℕ∞)) = k :=
    (Nat.card_congr e).trans (Nat.card_fin k)
  have hH : hausdorffDist (range C.left) (range C.right) ≤ 12 * r :=
    (hausdorffDist_le_markedCouplingCost k C x y).trans (by linarith)
  have ha (i : GluIndex (k + 1 : ℕ∞)) :
      dist (C.left (gluLeft x _ i)) (C.right (gluLeft y _ i)) ≤ 12 * r :=
    (dist_marked_le_markedCouplingCost k C x y (e i).succ).trans (by linarith)
  have hb (i : GluIndex (k + 1 : ℕ∞)) :
      dist (C.left (gluRight h4X hsegX x _ i))
        (C.right (gluRight h4Y hsegY y _ i)) ≤ 12 * r :=
    dist_attachmentPoint_le_of_coupling k C h4X hsegX h4Y hsegY x y (e i)
  refine (IdentificationQuotient.ghDist_le_of_coupling C.left C.right
    C.left_isometry C.right_isometry _ _ _ _ hH ha hb).trans_eq ?_
  rw [hcard]
  dsimp only [r]
  ring

/-- If marked costs of actual couplings tend to zero, the fixed-prefix glued trees converge in
Gromov--Hausdorff distance. Both tree families may vary with `n`; the fixed-limit almost-sure
specialization is [CurienDuquesneKortchemskiManolescu2015], `lem:gluecv`. -/
theorem tendsto_ghDist_glu_of_coupling
    {E F : ℕ → Type u}
    [∀ n, MetricSpace (E n)] [∀ n, CompactSpace (E n)]
    [∀ n, MetricSpace (F n)] [∀ n, CompactSpace (F n)]
    (k : ℕ) (C : ∀ n, GHPCoupling (E n) (F n))
    (h4E : ∀ n, FourPoint (E n))
    (hsegE : ∀ n (a b : E n), ∃ γ, IsSegment a b γ)
    (h4F : ∀ n, FourPoint (F n))
    (hsegF : ∀ n (a b : F n), ∃ γ, IsSegment a b γ)
    (x : ∀ n, ℕ → E n) (y : ∀ n, ℕ → F n)
    (hC : Tendsto (fun n ↦ markedCouplingCost k (C n) (x n) (y n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ GromovHausdorff.ghDist (Glu (h4E n) (hsegE n) (x n) (k + 1 : ℕ∞))
      (Glu (h4F n) (hsegF n) (y n) (k + 1 : ℕ∞))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ dist_nonneg) (fun n ↦
      ghDist_glu_le_of_coupling k (C n) (h4E n) (hsegE n) (h4F n) (hsegF n) (x n) (y n))
  simpa only [mul_zero] using hC.const_mul (192 * ((k : ℝ) + 1))

/-- Vanishing marked GH infima imply GH convergence of fixed-prefix glued trees with two
varying tree families. The proof uses near-optimal couplings and the quantitative estimate. -/
theorem tendsto_ghDist_glu_of_markedGHDist
    {E F : ℕ → Type u}
    [∀ n, MetricSpace (E n)] [∀ n, CompactSpace (E n)]
    [∀ n, MetricSpace (F n)] [∀ n, CompactSpace (F n)]
    (k : ℕ)
    (h4E : ∀ n, FourPoint (E n))
    (hsegE : ∀ n (a b : E n), ∃ γ, IsSegment a b γ)
    (h4F : ∀ n, FourPoint (F n))
    (hsegF : ∀ n (a b : F n), ∃ γ, IsSegment a b γ)
    (x : ∀ n, ℕ → E n) (y : ∀ n, ℕ → F n)
    (h : Tendsto (fun n ↦ markedGHDist k (x n) (y n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ GromovHausdorff.ghDist (Glu (h4E n) (hsegE n) (x n) (k + 1 : ℕ∞))
      (Glu (h4F n) (hsegF n) (y n) (k + 1 : ℕ∞))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := (tendsto_markedGHDist_iff_exists_coupling k x y).mp h
  exact tendsto_ghDist_glu_of_coupling k C h4E hsegE h4F hsegF x y hC

end FixedCarrier

/-- Almost-sure `(k+1)`-pointed marked-GH convergence gives almost-sure GH convergence of the
fixed-prefix glued trees, with random limit data. This pathwise form of
[CurienDuquesneKortchemskiManolescu2015], `lem:gluecv`, drops the source's leaf, binary, and
distinctness premises and uses no measurable selection or label measurability. -/
theorem tendsto_ghDist_glu_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Ω → ℕ → Type u} {Y : Ω → Type u}
    [∀ ω n, MetricSpace (X ω n)] [∀ ω n, CompactSpace (X ω n)]
    [∀ ω, MetricSpace (Y ω)] [∀ ω, CompactSpace (Y ω)]
    (k : ℕ)
    (h4X : ∀ ω n, FourPoint (X ω n))
    (hsegX : ∀ ω n (a b : X ω n), ∃ γ, IsSegment a b γ)
    (h4Y : ∀ ω, FourPoint (Y ω))
    (hsegY : ∀ ω (a b : Y ω), ∃ γ, IsSegment a b γ)
    (x : ∀ ω n, ℕ → X ω n) (y : ∀ ω, ℕ → Y ω)
    (h : ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ markedGHDist k (x ω n) (y ω)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ GromovHausdorff.ghDist
      (Glu (h4X ω n) (hsegX ω n) (x ω n) (k + 1 : ℕ∞))
      (Glu (h4Y ω) (hsegY ω) (y ω) (k + 1 : ℕ∞))) atTop (𝓝 0) := by
  filter_upwards [h] with ω hω
  exact tendsto_ghDist_glu_of_markedGHDist k (h4X ω) (hsegX ω)
    (fun _ ↦ h4Y ω) (fun _ ↦ hsegY ω) (x ω) (fun _ ↦ y ω) hω

end BGW.ContinuumTrees.RealTree
