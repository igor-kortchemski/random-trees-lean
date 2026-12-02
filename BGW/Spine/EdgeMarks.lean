/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.Branching
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Genuine-edge marks and their finite observations

Raw mark fields are indexed by locally finite or finite plane-tree addresses. Raw truncation
reindexes these fields to zero-based addresses, and genuine-edge vectors discard root and absent
coordinates. Product laws and uniform permutation ranks supply independent and ordered decorations
of those genuine edges.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite
open scoped ENNReal Topology unitInterval BoundedContinuousFunction

namespace BGW.Spine

/-- The local discrete measurable space used only for finite permutation sources. -/
private local instance permMeasurableSpace (n : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Raw mark coordinates on positive locally finite-tree addresses. -/
abbrev EdgeMarks (α : Type*) := Address → α

/-- A locally finite tree together with raw marks at all addresses. -/
abbrev EdgeMarkedTree (α : Type*) := Tree × EdgeMarks α

/-- Raw mark coordinates on zero-based finite plane-tree addresses. -/
abbrev PlaneEdgeMarks (α : Type*) := List ℕ → α

/-- A finite plane tree together with raw marks at all zero-based addresses. -/
abbrev EdgeMarkedPlaneTree (α : Type*) := PlaneTree × PlaneEdgeMarks α

/-- Restrict the tree to depth `k` and convert its mark field to zero-based addresses. Root and
absent coordinates remain unobserved junk. -/
def markedTruncate {α : Type*} (k : ℕ) (x : EdgeMarkedTree α) : EdgeMarkedPlaneTree α :=
  (truncate k x.1, fun u => x.2 (PlaneTree.positiveAddress u))

/-- The shape coordinate of `markedTruncate` is ordinary tree truncation. -/
@[simp] theorem markedTruncate_fst {α : Type*} (k : ℕ) (x : EdgeMarkedTree α) :
    (markedTruncate k x).1 = truncate k x.1 := by
  rfl

/-- The mark coordinate of `markedTruncate` uses `positiveAddress`. -/
@[simp] theorem markedTruncate_snd {α : Type*} (k : ℕ) (x : EdgeMarkedTree α) (u : List ℕ) :
    (markedTruncate k x).2 u = x.2 (PlaneTree.positiveAddress u) := by
  rfl

/-- Every mark coordinate of a marked truncation depends continuously on the mark field. -/
theorem continuous_markedTruncate_mark {α : Type*} [TopologicalSpace α] (k : ℕ) (u : List ℕ) :
    Continuous fun x : EdgeMarkedTree α => (markedTruncate k x).2 u := by
  exact (continuous_apply (PlaneTree.positiveAddress u)).comp continuous_snd

/-- Every mark coordinate of a marked truncation is measurable. -/
theorem measurable_markedTruncate_mark {α : Type*} [MeasurableSpace α] (k : ℕ) (u : List ℕ) :
    Measurable fun x : EdgeMarkedTree α => (markedTruncate k x).2 u := by
  change Measurable fun x : EdgeMarkedTree α => x.2 (PlaneTree.positiveAddress u)
  exact (measurable_pi_iff.mp measurable_id _).comp measurable_snd

/-- The whole marked truncation is measurable when `PlaneTree` carries the discrete measurable
space. Its tree-cylinder measurability is supplied by `measurableSet_truncate_eq`. -/
theorem measurable_markedTruncate {α : Type*} [MeasurableSpace α] (k : ℕ) :
    letI : MeasurableSpace PlaneTree := ⊤
    Measurable (markedTruncate k : EdgeMarkedTree α → EdgeMarkedPlaneTree α) := by
  let _ : MeasurableSpace PlaneTree := ⊤
  apply Measurable.prodMk
  · have htr : Measurable (truncate k : Tree → PlaneTree) := by
      apply measurable_to_countable'
      intro t
      exact LocallyFinite.measurableSet_truncate_eq k t
    exact htr.comp measurable_fst
  · exact measurable_pi_iff.mpr fun u => measurable_markedTruncate_mark k u

/-- The address at zero-based DFS rank `i` after deleting the root. The length cast is certified
by `PlaneTree.length_vertices`. -/
def nonRootDfsAddress (t : PlaneTree) (i : Fin (t.size - 1)) : List ℕ :=
  t.vertices.tail.get (Fin.cast (by simp) i)

/-- The genuine-edge vector of a raw finite mark field. No absent or root coordinate is read. -/
def planeEdgeMarkVector {α : Type*} (t : PlaneTree) (ℓ : PlaneEdgeMarks α) :
    Fin (t.size - 1) → α :=
  fun i => ℓ (nonRootDfsAddress t i)

/-- The genuine-edge vector of a raw infinite mark field reindexed by `positiveAddress`. -/
def edgeMarkVector {α : Type*} (t : PlaneTree) (ℓ : EdgeMarks α) : Fin (t.size - 1) → α :=
  fun i => ℓ (PlaneTree.positiveAddress (nonRootDfsAddress t i))

/-- Non-root DFS addresses are precisely the addresses read by `planeEdgeMarkVector`. -/
theorem nonRootDfsAddress_mem (t : PlaneTree) (i : Fin (t.size - 1)) :
    nonRootDfsAddress t i ∈ t.vertices.tail := by
  exact List.get_mem _ _

/-- Finite edge observations agree when their raw fields agree on present non-root edges. -/
theorem planeEdgeMarkVector_congr {α : Type*} (t : PlaneTree) {ℓ ℓ' : PlaneEdgeMarks α}
    (h : ∀ u ∈ t.vertices.tail, ℓ u = ℓ' u) :
    planeEdgeMarkVector t ℓ = planeEdgeMarkVector t ℓ' := by
  funext i
  exact h _ (nonRootDfsAddress_mem t i)

/-- Infinite edge observations agree when their raw fields agree on converted DFS edges. -/
theorem edgeMarkVector_congr {α : Type*} (t : PlaneTree) {ℓ ℓ' : EdgeMarks α}
    (h : ∀ u ∈ t.vertices.tail,
      ℓ (PlaneTree.positiveAddress u) = ℓ' (PlaneTree.positiveAddress u)) :
    edgeMarkVector t ℓ = edgeMarkVector t ℓ' := by
  funext i
  exact h _ (nonRootDfsAddress_mem t i)

/-- Marked-truncation vectors at the selected reference shape `t` depend only on its genuine
edges; no equality of the two truncated shapes is assumed. -/
theorem markedTruncate_vector_congr {α : Type*} {k : ℕ} {x y : EdgeMarkedTree α} {t : PlaneTree}
    (h : ∀ u ∈ t.vertices.tail,
      x.2 (PlaneTree.positiveAddress u) = y.2 (PlaneTree.positiveAddress u)) :
    planeEdgeMarkVector t (markedTruncate k x).2 =
      planeEdgeMarkVector t (markedTruncate k y).2 := by
  exact planeEdgeMarkVector_congr t h

/-- The marked truncation restricts exactly to the genuine-edge vector of the original field. -/
theorem edgeMarkVector_eq_planeEdgeMarkVector_markedTruncate {α : Type*} {k : ℕ}
    (x : EdgeMarkedTree α) :
    planeEdgeMarkVector (truncate k x.1) (markedTruncate k x).2 =
      edgeMarkVector (truncate k x.1) x.2 := by
  rfl

/-- Evaluation of every genuine-edge vector is continuous. -/
theorem continuous_planeEdgeMarkVector {α : Type*} [TopologicalSpace α] (t : PlaneTree) :
    Continuous (fun ℓ : PlaneEdgeMarks α => planeEdgeMarkVector t ℓ) := by
  exact continuous_pi fun i => continuous_apply (nonRootDfsAddress t i)

/-- Reindexing infinite marks onto a finite genuine-edge vector is continuous. -/
theorem continuous_edgeMarkVector {α : Type*} [TopologicalSpace α] (t : PlaneTree) :
    Continuous (fun ℓ : EdgeMarks α => edgeMarkVector t ℓ) := by
  exact continuous_pi fun i => continuous_apply _

/-- The uniform law on $[0,1]$, as a real measure obtained by coercing unit-interval volume. -/
def unitMarkLaw : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map
    (⟨(volume : Measure unitInterval), inferInstance⟩ : ProbabilityMeasure unitInterval)
    ((↑) : unitInterval → ℝ)

/-- On a measurable real set, the unit law is the volume of its unit-interval preimage. -/
theorem unitMarkLaw_apply {s : Set ℝ} (hs : MeasurableSet s) :
    unitMarkLaw.toMeasure s = (volume : Measure unitInterval) ((↑) ⁻¹' s) := by
  exact Measure.map_apply measurable_subtype_coe hs

/-- Every real singleton is null for the unit mark law. -/
theorem unitMarkLaw_measure_singleton (x : ℝ) : unitMarkLaw.toMeasure {x} = 0 := by
  change (Measure.map ((↑) : unitInterval → ℝ) volume) {x} = 0
  rw [unitInterval.measurePreserving_coe.map_eq,
    Measure.restrict_apply (measurableSet_singleton _)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton x)

/-- Independent unit-interval marks at every raw address. -/
def unitIidEdgeMarkLaw : ProbabilityMeasure (EdgeMarks unitInterval) :=
  ⟨Measure.infinitePi (fun _ : Address => (volume : Measure unitInterval)), inferInstance⟩

/-- Independent unit-interval decoration of a locally finite-tree law. -/
def unitIidEdgeMarkedLaw (P : ProbabilityMeasure Tree) :
    ProbabilityMeasure (EdgeMarkedTree unitInterval) :=
  P.prod unitIidEdgeMarkLaw

/-- The marked tree law is the product of the tree law and the independent unit-mark law. -/
theorem unitIidEdgeMarkedLaw_toMeasure (P : ProbabilityMeasure Tree) :
    (unitIidEdgeMarkedLaw P).toMeasure = P.toMeasure.prod unitIidEdgeMarkLaw.toMeasure := by
  rfl

/-- The first marginal of independent unit-interval decoration is the original tree law. -/
theorem unitIidEdgeMarkedLaw_map_fst (P : ProbabilityMeasure Tree) :
    (unitIidEdgeMarkedLaw P).map Prod.fst = P := by
  exact ProbabilityMeasure.map_fst_prod P unitIidEdgeMarkLaw

/-- The target law of `d` independent unit-interval marks. -/
def unitIidUnitMarginalLaw (d : ℕ) : ProbabilityMeasure (Fin d → unitInterval) :=
  ProbabilityMeasure.pi
    (fun _ : Fin d =>
      (⟨(volume : Measure unitInterval), inferInstance⟩ : ProbabilityMeasure unitInterval))

/-- The target law of `d` independent real unit marks. -/
def unitIidMarginalLaw (d : ℕ) : ProbabilityMeasure (Fin d → ℝ) :=
  ProbabilityMeasure.pi (fun _ : Fin d => unitMarkLaw)

/-- Select finitely many coordinates of the unit-interval address-product law. -/
def iidEdgeMarkVectorLaw {d : ℕ} (e : Fin d → Address) :
    ProbabilityMeasure (Fin d → unitInterval) :=
  ProbabilityMeasure.map unitIidEdgeMarkLaw (fun ℓ i => ℓ (e i))

/-- Distinct coordinates of the iid field have exactly the finite unit-product law. -/
theorem iidEdgeMarkVectorLaw_eq {d : ℕ} {e : Fin d → Address} (he : Function.Injective e) :
    iidEdgeMarkVectorLaw e = unitIidUnitMarginalLaw d := by
  apply Subtype.ext
  change Measure.map (fun ℓ i => ℓ (e i))
    (Measure.infinitePi (fun _ : Address => (volume : Measure unitInterval))) =
      Measure.pi (fun _ : Fin d => (volume : Measure unitInterval))
  simpa only [Measure.infinitePi_eq_pi] using
    (Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : Address => (volume : Measure unitInterval)) he)

/-- Coordinatewise real coercion transports distinct iid unit coordinates to the real law used
as the finite marginal target. -/
theorem iidEdgeMarkVectorLaw_map_coe {d : ℕ} {e : Fin d → Address} (he : Function.Injective e) :
    (iidEdgeMarkVectorLaw e).map (fun z i => (z i : ℝ)) = unitIidMarginalLaw d := by
  rw [iidEdgeMarkVectorLaw_eq he]
  apply Subtype.ext
  change Measure.map (fun z i => (z i : ℝ))
    (Measure.pi fun _ : Fin d => (volume : Measure unitInterval)) =
      Measure.pi fun _ : Fin d => unitMarkLaw.toMeasure
  rw [Measure.pi_map_pi (μ := fun _ : Fin d => (volume : Measure unitInterval))
    fun _ => measurable_subtype_coe.aemeasurable]
  rfl

/-- Almost surely, all coordinates of the countable iid unit field are pairwise distinct. In
particular this holds on every finite genuine-edge set, independently of the tree shape. -/
theorem ae_pairwise_ne_unitIidEdgeMarkLaw :
    ∀ᵐ ℓ ∂unitIidEdgeMarkLaw.toMeasure, ∀ u v, u ≠ v → ℓ u ≠ ℓ v := by
  have hdiag : ((volume : Measure unitInterval).prod volume) {p | p.1 = p.2} = 0 := by
    change ((volume : Measure unitInterval).prod volume) (Set.diagonal unitInterval) = 0
    rw [Measure.prod_apply measurableSet_diagonal]
    have hsec (x : unitInterval) : Prod.mk x ⁻¹' Set.diagonal unitInterval = {x} := by
      ext y
      simp [eq_comm]
    simp_rw [hsec, measure_singleton]
    simp
  rw [ae_all_iff]
  intro u
  rw [ae_all_iff]
  intro v
  by_cases huv : u = v
  · subst v
    exact Filter.Eventually.of_forall fun ℓ => by simp
  rw [ae_iff]
  change Measure.infinitePi (fun _ : Address => (volume : Measure unitInterval))
    {ℓ | ¬(u ≠ v → ℓ u ≠ ℓ v)} = 0
  have hset : {ℓ : EdgeMarks unitInterval | ¬(u ≠ v → ℓ u ≠ ℓ v)} =
      {ℓ | ℓ u = ℓ v} := by
    ext ℓ
    simp [huv]
  rw [hset]
  have hmap := Measure.infinitePi_map_eval_prod
    (P := fun _ : Address => (volume : Measure unitInterval)) huv
  have hpre : {ℓ : EdgeMarks unitInterval | ℓ u = ℓ v} =
      (fun ℓ => (ℓ u, ℓ v)) ⁻¹' Set.diagonal unitInterval := rfl
  rw [hpre, ← Measure.map_apply (by fun_prop) measurableSet_diagonal, hmap]
  exact hdiag

/-- The uniform law on permutations of `n - 1` ranks. Both `n = 0` and `n = 1` give the singleton
empty permutation in the auxiliary law. -/
private def uniformPermLaw (n : ℕ) : ProbabilityMeasure (Equiv.Perm (Fin (n - 1))) :=
  ⟨uniformOn Set.univ, inferInstance⟩

/-- The private uniform permutation law has equal counting mass on every event. -/
private theorem uniformPermLaw_apply (n : ℕ) (s : Set (Equiv.Perm (Fin (n - 1)))) :
    (uniformPermLaw n).toMeasure s = Measure.count s / (Nat.factorial (n - 1) : ℝ≥0∞) := by
  change (uniformOn Set.univ : Measure (Equiv.Perm (Fin (n - 1)))) s = _
  rw [uniformOn_univ, Fintype.card_perm, Fintype.card_fin]

/-- Put the ranks of a uniform permutation on non-root DFS addresses. The root and all absent
addresses receive the unobserved default zero. -/
def uniformEdgeOrderMarks (t : PlaneTree) (π : Equiv.Perm (Fin (t.size - 1))) :
    PlaneEdgeMarks ℝ :=
  fun u =>
    if hu : u ∈ t.vertices.tail then
      let r : Fin (t.size - 1) :=
        ⟨t.vertices.tail.idxOf u, by
          simpa using List.idxOf_lt_length_iff.mpr hu⟩
      (((π r).val + 1 : ℕ) : ℝ) / (t.size : ℝ)
    else
      0

/-- The exactly normalized random rank field associated with a full finite plane tree. -/
def uniformEdgeOrderLaw (t : PlaneTree) : ProbabilityMeasure (PlaneEdgeMarks ℝ) :=
  letI : MeasurableSpace (Equiv.Perm (Fin (t.size - 1))) := ⊤
  ProbabilityMeasure.map
    (⟨uniformOn Set.univ, inferInstance⟩ :
      ProbabilityMeasure (Equiv.Perm (Fin (t.size - 1))))
    (uniformEdgeOrderMarks t)

/-- At a non-root DFS address, the raw field contains its normalized permutation rank. -/
theorem uniformEdgeOrderMarks_nonRootDfsAddress (t : PlaneTree)
    (π : Equiv.Perm (Fin (t.size - 1))) (i : Fin (t.size - 1)) :
    uniformEdgeOrderMarks t π (nonRootDfsAddress t i) =
      (((π i).val + 1 : ℕ) : ℝ) / (t.size : ℝ) := by
  have hmem := nonRootDfsAddress_mem t i
  have hidx : t.vertices.tail.idxOf (nonRootDfsAddress t i) = i.val := by
    change t.vertices.tail.idxOf (t.vertices.tail.get (Fin.cast (by simp) i)) = i.val
    simpa using List.get_idxOf t.nodup_vertices.tail (Fin.cast (by simp) i)
  simp [uniformEdgeOrderMarks, hmem, hidx]

/-- Outside the present non-root edges, the finite permutation field has the documented junk
value zero. -/
theorem uniformEdgeOrderMarks_of_not_mem (t : PlaneTree)
    (π : Equiv.Perm (Fin (t.size - 1))) {u : List ℕ} (hu : u ∉ t.vertices.tail) :
    uniformEdgeOrderMarks t π u = 0 := by
  simp [uniformEdgeOrderMarks, hu]

/-- The leaf has the empty permutation and its raw law is the point mass at the zero field. -/
theorem uniformEdgeOrderLaw_leaf :
    (uniformEdgeOrderLaw PlaneTree.leaf).toMeasure =
      Measure.dirac (0 : PlaneEdgeMarks ℝ) := by
  classical
  have hsource : (uniformOn Set.univ : Measure (Equiv.Perm (Fin (PlaneTree.leaf.size - 1)))) =
      Measure.dirac 1 := by
    have hsize : PlaneTree.leaf.size - 1 = 0 := by simp [PlaneTree.leaf]
    have hu : (Set.univ : Set (Equiv.Perm (Fin (PlaneTree.leaf.size - 1)))) = {1} := by
      ext π
      have hπ : π = 1 := by
        ext i
        exact Fin.elim0 (Fin.cast hsize i)
      simp [hπ]
    rw [hu]
    ext s hs
    simp [uniformOn_singleton, Set.indicator_apply]
  change Measure.map (uniformEdgeOrderMarks PlaneTree.leaf)
    (uniformOn Set.univ) = Measure.dirac 0
  rw [hsource, Measure.map_dirac' (by fun_prop)]
  congr 1

/-- The normalized rank vector selected by an injection of DFS positions. -/
private def uniformEdgeRankVector (t : PlaneTree) {d : ℕ} (e : Fin d ↪ Fin (t.size - 1))
    (π : Equiv.Perm (Fin (t.size - 1))) : Fin d → ℝ :=
  fun i => (((π (e i)).val + 1 : ℕ) : ℝ) / (t.size : ℝ)

/-- The selected finite marginal of the uniform edge-order law. -/
def uniformEdgeOrderMarginalLaw (t : PlaneTree) {d : ℕ}
    (e : Fin d ↪ Fin (t.size - 1)) : ProbabilityMeasure (Fin d → ℝ) :=
  letI : MeasurableSpace (Equiv.Perm (Fin (t.size - 1))) := ⊤
  ProbabilityMeasure.map
    (⟨uniformOn Set.univ, inferInstance⟩ :
      ProbabilityMeasure (Equiv.Perm (Fin (t.size - 1))))
    (fun π i => (((π (e i)).val + 1 : ℕ) : ℝ) / (t.size : ℝ))

private theorem uniformPermLaw_map_equiv (n : ℕ)
    (F : Equiv.Perm (Fin (n - 1)) ≃ Equiv.Perm (Fin (n - 1))) :
    (uniformPermLaw n).map F = uniformPermLaw n := by
  apply Subtype.ext
  ext s hs
  change Measure.map F (uniformOn Set.univ) s = uniformOn Set.univ s
  rw [Measure.map_apply (by intro s _; exact MeasurableSpace.measurableSet_top) hs,
    uniformOn_univ, uniformOn_univ]
  congr 1
  simpa using (Measure.count_injective_image F.injective (F ⁻¹' s)).symm

/-- Exchangeability for every injected selection: the selected rank law is independent of the
injection. The existence of the injection itself certifies `d ≤ t.size - 1`. -/
theorem uniformEdgeOrderMarginalLaw_eq (t : PlaneTree) {d : ℕ}
    (e e' : Fin d ↪ Fin (t.size - 1)) :
    uniformEdgeOrderMarginalLaw t e = uniformEdgeOrderMarginalLaw t e' := by
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair e e' e.injective e'.injective
  let F : Equiv.Perm (Fin (t.size - 1)) ≃ Equiv.Perm (Fin (t.size - 1)) :=
    { toFun := fun π => τ.trans π
      invFun := fun π => τ.symm.trans π
      left_inv := by
        intro π
        change τ.symm.trans (τ.trans π) = π
        rw [← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans]
      right_inv := by
        intro π
        change τ.trans (τ.symm.trans π) = π
        rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans] }
  have hsource := congrArg ProbabilityMeasure.toMeasure (uniformPermLaw_map_equiv t.size F)
  change Measure.map F (uniformOn Set.univ) = (uniformOn Set.univ) at hsource
  apply ProbabilityMeasure.toMeasure_injective
  simp only [uniformEdgeOrderMarginalLaw]
  symm
  change Measure.map (uniformEdgeRankVector t e') (uniformOn Set.univ) =
    Measure.map (uniformEdgeRankVector t e) (uniformOn Set.univ)
  let R := uniformEdgeRankVector t e
  have hfun : uniformEdgeRankVector t e' = R ∘ F := by
    funext π i
    change (((π (e' i)).val + 1 : ℕ) : ℝ) / (t.size : ℝ) =
      (((π (τ (e i))).val + 1 : ℕ) : ℝ) / (t.size : ℝ)
    rw [hτ]
  rw [hfun, ← Measure.map_map (by intro s _; exact MeasurableSpace.measurableSet_top) (by fun_prop)]
  change Measure.map R (Measure.map F (uniformOn Set.univ)) = Measure.map R (uniformOn Set.univ)
  rw [hsource]

/-- The marginal rank law depends only on the full size and the number of selected edges. -/
theorem uniformEdgeOrderMarginalLaw_eq_of_size_eq {S T : PlaneTree} {d : ℕ}
    (h : S.size = T.size) (e : Fin d ↪ Fin (S.size - 1)) (e' : Fin d ↪ Fin (T.size - 1)) :
    uniformEdgeOrderMarginalLaw S e = uniformEdgeOrderMarginalLaw T e' := by
  have hdS : d ≤ S.size - 1 := by simpa using Fintype.card_le_of_embedding e
  have hdT : d ≤ T.size - 1 := by simpa using Fintype.card_le_of_embedding e'
  rw [uniformEdgeOrderMarginalLaw_eq S e (Fin.castLEEmb hdS),
    uniformEdgeOrderMarginalLaw_eq T e' (Fin.castLEEmb hdT)]
  let L (n : ℕ) (hd : d ≤ n - 1) : ProbabilityMeasure (Fin d → ℝ) :=
    (uniformPermLaw n).map (fun π i => (((π (Fin.castLE hd i)).val + 1 : ℕ) : ℝ) / (n : ℝ))
  change L S.size hdS = L T.size hdT
  congr 1

private theorem isVertex_of_isVertex_truncate {T : PlaneTree} {k : ℕ} {u : List ℕ}
    (hu : (truncate k T.toLocallyFinite).IsVertex u) : T.IsVertex u := by
  induction T generalizing k u with
  | node ts ih =>
      cases u with
      | nil => exact PlaneTree.isVertex_nil _
      | cons i v =>
          cases k with
          | zero => simp [truncate, PlaneTree.leaf, PlaneTree.IsVertex] at hu
          | succ k =>
              obtain ⟨s, hs⟩ := hu
              simp only [truncate, PlaneTree.fringe?_node_cons] at hs
              by_cases hi : i < ts.length
              · have hs' : ∃ s, (truncate k (ts[i]).toLocallyFinite).fringe? v = some s := by
                  refine ⟨s, ?_⟩
                  simpa [hi, PlaneTree.child_toLocallyFinite] using hs
                obtain ⟨r, hr⟩ := ih ts[i] (List.getElem_mem hi) hs'
                exact ⟨r, by simpa [PlaneTree.fringe?_node_cons, hi] using hr⟩
              · simp [hi] at hs

/-- For a truncation and any full shape with that truncation, there is an embedding
`e : Fin (t.size - 1) ↪ Fin (T.size - 1)` of DFS positions recovering every truncation address.
Positions are recomputed in the full tree, not assumed to be numerically fixed. -/
theorem exists_truncationEdgeInjection {T t : PlaneTree} {k : ℕ}
    (ht : truncate k T.toLocallyFinite = t) :
    ∃ e : Fin (t.size - 1) ↪ Fin (T.size - 1), ∀ i,
      nonRootDfsAddress T (e i) = nonRootDfsAddress t i := by
  have hmem (i : Fin (t.size - 1)) : nonRootDfsAddress t i ∈ T.vertices.tail := by
    have hu : nonRootDfsAddress t i ∈ t.vertices := List.mem_of_mem_tail (nonRootDfsAddress_mem t i)
    have hv : t.IsVertex (nonRootDfsAddress t i) := (PlaneTree.mem_vertices_iff t _).mp hu
    have hv' : (truncate k T.toLocallyFinite).IsVertex (nonRootDfsAddress t i) := by
      rw [ht]
      exact hv
    have hfull := isVertex_of_isVertex_truncate hv'
    have hroot : nonRootDfsAddress t i ≠ [] := by
      have hnd := t.nodup_vertices
      cases t with
      | node ts =>
          rw [PlaneTree.vertices_node, List.nodup_cons] at hnd
          intro hr
          apply hnd.1
          rw [← hr]
          simpa only [PlaneTree.vertices_node, List.tail_cons] using
            nonRootDfsAddress_mem (PlaneTree.node ts) i
    have hm : nonRootDfsAddress t i ∈ T.vertices := (PlaneTree.mem_vertices_iff T _).mpr hfull
    cases T with
    | node ts =>
        simp only [PlaneTree.vertices_node, List.mem_cons] at hm
        simp only [PlaneTree.vertices_node, List.tail_cons]
        exact hm.resolve_left hroot
  let index (i : Fin (t.size - 1)) : Fin (T.size - 1) :=
    ⟨T.vertices.tail.idxOf (nonRootDfsAddress t i), by
      simpa using List.idxOf_lt_length_iff.mpr (hmem i)⟩
  let e : Fin (t.size - 1) ↪ Fin (T.size - 1) :=
    { toFun := index
      inj' := by
        intro i j hij
        have haddr : nonRootDfsAddress t i = nonRootDfsAddress t j := by
          apply (List.idxOf_inj (hmem i)).mp
          exact congrArg Fin.val hij
        have hget := t.nodup_vertices.tail.injective_get haddr
        exact Fin.cast_injective (by simp) hget }
  refine ⟨e, fun i => ?_⟩
  change T.vertices.tail.get (Fin.cast (by simp) (index i)) = nonRootDfsAddress t i
  exact List.idxOf_get _

/-- Conditional on a full shape, address agreement identifies law-level pushforwards for embedded
truncation edges. This is the finite factorization used by the marked local limit. -/
theorem uniformEdgeOrderLaw_map_of_nonRootDfsAddress_eq {T t : PlaneTree}
    (e : Fin (t.size - 1) ↪ Fin (T.size - 1))
    (he : ∀ i, nonRootDfsAddress T (e i) = nonRootDfsAddress t i) :
    (uniformEdgeOrderLaw T).map (planeEdgeMarkVector t) = uniformEdgeOrderMarginalLaw T e := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [uniformEdgeOrderLaw, uniformEdgeOrderMarginalLaw]
  change Measure.map (planeEdgeMarkVector t) (Measure.map (uniformEdgeOrderMarks T)
    (uniformOn Set.univ)) = Measure.map _ (uniformOn Set.univ)
  rw [Measure.map_map (continuous_planeEdgeMarkVector t).measurable (by fun_prop)]
  congr 1
  funext π i
  change uniformEdgeOrderMarks T π (nonRootDfsAddress t i) = _
  rw [← he i]
  exact uniformEdgeOrderMarks_nonRootDfsAddress T π (e i)

/-- Every measurable-set mass of embedded truncation-edge marks equals its selected marginal. -/
theorem uniformEdgeOrderLaw_apply_of_nonRootDfsAddress_eq {T t : PlaneTree}
    (e : Fin (t.size - 1) ↪ Fin (T.size - 1))
    (he : ∀ i, nonRootDfsAddress T (e i) = nonRootDfsAddress t i)
    (A : Set (Fin (t.size - 1) → ℝ)) (hA : MeasurableSet A) :
    (uniformEdgeOrderLaw T).toMeasure {ℓ | planeEdgeMarkVector t ℓ ∈ A} =
      (uniformEdgeOrderMarginalLaw T e).toMeasure A := by
  have hmap := congrArg ProbabilityMeasure.toMeasure
    (uniformEdgeOrderLaw_map_of_nonRootDfsAddress_eq e he)
  change (uniformEdgeOrderLaw T).toMeasure ((planeEdgeMarkVector t) ⁻¹' A) = _
  rw [← hmap]
  exact (Measure.map_apply (continuous_planeEdgeMarkVector t).measurable hA).symm

private theorem aesm_uniformPermLaw_map (n d : ℕ) (g : Equiv.Perm (Fin (n - 1)) → (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) :
    AEStronglyMeasurable f (Measure.map g (uniformPermLaw n).toMeasure) := by
  classical
  let R : Set (Fin d → ℝ) := Set.range g
  let _ : Fintype R := (Set.finite_range g).fintype
  have hR : MeasurableSet R := (Set.finite_range g).measurableSet
  have hs : ∀ᵐ z ∂(Measure.map g (uniformPermLaw n).toMeasure), z ∈ R := by
    change ∀ᵐ z ∂(Measure.map g (uniformPermLaw n).toMeasure), z ∈ Set.range g
    apply (MeasureTheory.mem_ae_map_iff
      (show AEMeasurable g (uniformPermLaw n).toMeasure by fun_prop) hR).mpr
    exact Filter.Eventually.of_forall fun π => ⟨π, rfl⟩
  have hrestr : (Measure.map g (uniformPermLaw n).toMeasure).restrict R =
      Measure.map g (uniformPermLaw n).toMeasure := Measure.restrict_eq_self_of_ae_mem hs
  have hsub : AEStronglyMeasurable (f ∘ ((↑) : R → Fin d → ℝ))
      (Measure.comap ((↑) : R → Fin d → ℝ) (Measure.map g (uniformPermLaw n).toMeasure)) :=
    AEStronglyMeasurable.of_discrete
  have hm := (MeasurableEmbedding.subtype_coe hR).aestronglyMeasurable_map_iff.mpr hsub
  rw [map_comap_subtype_coe hR, hrestr] at hm
  exact hm

/-- The integral identity follows by integrating against the law-level marginal equality. No
continuity hypothesis is needed for this statement. -/
theorem uniformEdgeOrderLaw_integral_of_nonRootDfsAddress_eq {T t : PlaneTree}
    (e : Fin (t.size - 1) ↪ Fin (T.size - 1))
    (he : ∀ i, nonRootDfsAddress T (e i) = nonRootDfsAddress t i)
    (f : (Fin (t.size - 1) → ℝ) → ℝ) :
    ∫ ℓ, f (planeEdgeMarkVector t ℓ) ∂(uniformEdgeOrderLaw T).toMeasure =
      ∫ z, f z ∂(uniformEdgeOrderMarginalLaw T e).toMeasure := by
  have hmap := congrArg ProbabilityMeasure.toMeasure
    (uniformEdgeOrderLaw_map_of_nonRootDfsAddress_eq e he)
  rw [← hmap]
  symm
  apply MeasureTheory.integral_map (continuous_planeEdgeMarkVector t).measurable.aemeasurable
  change AEStronglyMeasurable f (Measure.map (planeEdgeMarkVector t)
    (Measure.map (uniformEdgeOrderMarks T) (uniformOn Set.univ)))
  rw [Measure.map_map (continuous_planeEdgeMarkVector t).measurable (by fun_prop)]
  exact aesm_uniformPermLaw_map T.size (t.size - 1)
    (planeEdgeMarkVector t ∘ uniformEdgeOrderMarks T) f

/-- Rounding a unit uniform selects a discrete rank. The endpoint one has zero mass. -/
private def gridIndex (N : ℕ) (hN : 0 < N) (x : unitInterval) : Fin N :=
  if h : ⌊(N : ℝ) * (x : ℝ)⌋₊ < N then ⟨_, h⟩ else ⟨0, hN⟩

private theorem gridIndex_val {N : ℕ} (hN : 0 < N) {x : unitInterval} (hx : (x : ℝ) < 1) :
    (gridIndex N hN x).val = ⌊(N : ℝ) * (x : ℝ)⌋₊ := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlt : (N : ℝ) * (x : ℝ) < N := by nlinarith
  have h : ⌊(N : ℝ) * (x : ℝ)⌋₊ < N := (Nat.floor_lt (mul_nonneg hpos.le x.2.1)).2 hlt
  simp [gridIndex, h]

private theorem measurable_gridIndex (N : ℕ) (hN : 0 < N) :
    Measurable (gridIndex N hN) := by
  let g (k : ℕ) : Fin N := if h : k < N then ⟨k, h⟩ else ⟨0, hN⟩
  exact (Measurable.of_discrete (f := g)).comp
    ((measurable_const.mul measurable_subtype_coe).nat_floor)

private theorem map_gridIndex (N : ℕ) (hN : 0 < N) :
    Measure.map (gridIndex N hN) volume = uniformOn Set.univ := by
  apply Measure.ext_of_singleton
  intro i
  rw [Measure.map_apply (measurable_gridIndex N hN) (measurableSet_singleton _)]
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  let a : unitInterval := ⟨(i.val : ℝ) / N, div_nonneg (by positivity) hpos.le,
    (div_le_iff₀ hpos).2 (by linarith)⟩
  let b : unitInterval := ⟨((i.val : ℝ) + 1) / N, by positivity,
    (div_le_iff₀ hpos).2 (by simpa using hi)⟩
  have ha : ∀ᵐ x : unitInterval ∂volume, (x : ℝ) < 1 := by
    have hne : ∀ᵐ x : unitInterval ∂volume, x ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with x hx
    exact lt_of_le_of_ne x.2.2 (fun he => hx (Subtype.ext he))
  have he : (gridIndex N hN ⁻¹' {i}) =ᵐ[(volume : Measure unitInterval)] Set.Ico a b := by
    filter_upwards [ha] with x hx
    apply propext
    change gridIndex N hN x = i ↔ (a : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < (b : ℝ)
    rw [← Fin.val_eq_val, gridIndex_val hN hx, Nat.floor_eq_iff (mul_nonneg hpos.le x.2.1)]
    dsimp [a, b]
    rw [div_le_iff₀ hpos, lt_div_iff₀ hpos, mul_comm (x : ℝ)]
  rw [measure_congr he, unitInterval.volume_Ico]
  change ENNReal.ofReal (((i.val : ℝ) + 1) / N - (i.val : ℝ) / N) = _
  rw [← sub_div, add_sub_cancel_left, ENNReal.ofReal_div_of_pos hpos]
  simp

private theorem map_gridVector {d N : ℕ} (hN : 0 < N) :
    Measure.map (fun (z : Fin d → unitInterval) i => gridIndex N hN (z i))
      (unitIidUnitMarginalLaw d).toMeasure = uniformOn Set.univ := by
  change Measure.map (fun (z : Fin d → unitInterval) i => gridIndex N hN (z i))
    (Measure.pi fun _ : Fin d => volume) = uniformOn Set.univ
  rw [Measure.pi_map_pi (fun _ => (measurable_gridIndex N hN).aemeasurable)]
  simp_rw [map_gridIndex N hN]
  rw [← uniformOn_pi]
  simp

open scoped Classical in
private theorem probabilityMeasure_eq_of_singleton_weights {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : Set X} {p q : ℝ≥0∞}
    (hp : ∀ x, P {x} = if x ∈ s then p else 0)
    (hq : ∀ x, Q {x} = if x ∈ s then q else 0) : P = Q := by
  classical
  let F := s.toFinite.toFinset
  have hcard (M : Measure X) [IsProbabilityMeasure M] (c : ℝ≥0∞)
      (hc : ∀ x, M {x} = if x ∈ s then c else 0) : (F.card : ℝ≥0∞) * c = 1 := by
    calc
      _ = ∑ x : X, if x ∈ s then c else 0 := by
        rw [← Finset.sum_filter]
        simp [F, nsmul_eq_mul]
      _ = ∑ x : X, M {x} := by simp_rw [hc]
      _ = 1 := by rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  have hp' := hcard P p hp
  have hq' := hcard Q q hq
  have hne : (F.card : ℝ≥0∞) ≠ 0 := by
    intro h
    simp [h] at hp'
  have heq : p = q :=
    (ENNReal.mul_right_inj hne (ENNReal.natCast_ne_top _)).1 (hp'.trans hq'.symm)
  exact Measure.ext_of_singleton (fun x => by rw [hp, hq, heq])

private theorem map_samplePermutation {d n : ℕ} (e : Fin d ↪ Fin (n - 1)) :
    Measure.map (fun (π : Equiv.Perm (Fin (n - 1))) => π ∘ e)
      (uniformPermLaw n).toMeasure =
      uniformOn {v : Fin d → Fin (n - 1) | Function.Injective v} := by
  classical
  let s : Set (Fin d → Fin (n - 1)) := {v | Function.Injective v}
  let F (π : Equiv.Perm (Fin (n - 1))) := π ∘ e
  have hF : Measurable F := by intro u _; exact MeasurableSpace.measurableSet_top
  let P := Measure.map F (uniformPermLaw n).toMeasure
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (uniformOn s) :=
    isProbabilityMeasure_uniformOn s.toFinite ⟨e, e.injective⟩
  change P = uniformOn s
  apply probabilityMeasure_eq_of_singleton_weights (s := s)
    (p := P {(e : Fin d → Fin (n - 1))}) (q := (Measure.count s)⁻¹)
  · intro v
    by_cases hv : v ∈ s
    · rw [ite_eq_left hv]
      obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair e v e.injective hv
      let G : Equiv.Perm (Fin (n - 1)) ≃ Equiv.Perm (Fin (n - 1)) :=
        { toFun := fun π => π.trans τ
          invFun := fun π => π.trans τ.symm
          left_inv := by intro π; simp [Equiv.trans_assoc]
          right_inv := by intro π; simp [Equiv.trans_assoc] }
      have hpre : G '' (F ⁻¹' {↑e}) = F ⁻¹' {v} := by
        ext π
        constructor
        · rintro ⟨ρ, hρ, rfl⟩
          change F ρ = e at hρ
          change F (G ρ) = v
          funext i
          exact (congrArg τ (congrFun hρ i)).trans (hτ i)
        · intro hπ
          refine ⟨G.symm π, ?_, G.apply_symm_apply π⟩
          change F (G.symm π) = e
          change F π = v at hπ
          funext i
          change τ.symm (π (e i)) = e i
          rw [show π (e i) = v i from congrFun hπ i, ← hτ i, Equiv.symm_apply_apply]
      change (Measure.map F (uniformPermLaw n).toMeasure) {v} = _
      rw [Measure.map_apply hF (measurableSet_singleton _)]
      change (uniformPermLaw n).toMeasure (F ⁻¹' {v}) =
        (Measure.map F (uniformPermLaw n).toMeasure) {↑e}
      rw [Measure.map_apply hF (measurableSet_singleton _), uniformPermLaw_apply,
        uniformPermLaw_apply, ← hpre, Measure.count_injective_image G.injective]
    · rw [ite_eq_right hv]
      change (Measure.map F (uniformPermLaw n).toMeasure) {v} = 0
      rw [Measure.map_apply hF (measurableSet_singleton _)]
      have he : F ⁻¹' ({v} : Set _) = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun π hπ => hv ?_
        change F π = v at hπ
        rw [← hπ]
        exact π.injective.comp e.injective
      rw [he, measure_empty]
  · intro v
    rw [uniformOn, cond_apply (MeasurableSet.of_discrete : MeasurableSet s)]
    by_cases hv : v ∈ s
    · rw [ite_eq_left hv, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hv),
        Measure.count_singleton, mul_one]
    · rw [ite_eq_right hv, Set.inter_singleton_eq_empty.mpr hv, measure_empty, mul_zero]

private def rankValue (n : ℕ) (i : Fin (n - 1)) : ℝ :=
  ((i.val + 1 : ℕ) : ℝ) / n

private theorem dist_rankValue_gridIndex {n : ℕ} (hn : 0 < n - 1)
    (x : unitInterval) (hx : (x : ℝ) < 1) :
    dist (rankValue n (gridIndex (n - 1) hn x)) (x : ℝ) ≤ 1 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h0 := x.2.1
  have h1 := x.2.2
  let y : ℝ := ⌊((n - 1 : ℕ) : ℝ) * (x : ℝ)⌋₊
  have hfloor : y ≤ ((n : ℝ) - 1) * (x : ℝ) := by
    rw [← hN]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg (n - 1)) h0)
  have hceil : ((n : ℝ) - 1) * (x : ℝ) < y + 1 := by
    rw [← hN]
    exact Nat.lt_floor_add_one _
  rw [Real.dist_eq, rankValue, gridIndex_val hn hx, Nat.cast_add, Nat.cast_one, abs_le]
  change -(1 / (n : ℝ)) ≤ (y + 1) / n - (x : ℝ) ∧
    (y + 1) / n - (x : ℝ) ≤ 1 / (n : ℝ)
  rw [show (y + 1) / n - (x : ℝ) = (y + 1 - (x : ℝ) * n) / n by field_simp, ← neg_div]
  rw [div_le_div_iff_of_pos_right hn0, div_le_div_iff_of_pos_right hn0]
  constructor <;> nlinarith

private theorem ae_injective_unitVector (d : ℕ) :
    ∀ᵐ z ∂(unitIidUnitMarginalLaw d).toMeasure, Function.Injective z := by
  let a (i : Fin d) : Address := [i.val]
  have ha : Function.Injective a := fun i j h => Fin.ext (by simpa [a] using h)
  have hmap := congrArg ProbabilityMeasure.toMeasure (iidEdgeMarkVectorLaw_eq ha)
  change Measure.map (fun (ℓ : EdgeMarks unitInterval) i => ℓ (a i))
    unitIidEdgeMarkLaw.toMeasure = (unitIidUnitMarginalLaw d).toMeasure at hmap
  have hm : Measurable (fun (ℓ : EdgeMarks unitInterval) i => ℓ (a i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (a i)
  rw [← hmap, ae_map_iff hm.aemeasurable]
  · filter_upwards [ae_pairwise_ne_unitIidEdgeMarkLaw] with ℓ hℓ i j hij
    exact ha (by_contra fun h => hℓ _ _ h hij)
  · have heq : {z : Fin d → unitInterval | Function.Injective z} =
        ⋂ (i : Fin d) (j : Fin d) (_ : i ≠ j), {z | z i ≠ z j} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun hz i j hij he => hij (hz he), fun hz i j he => by_contra fun hij => hz i j hij he⟩
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl

private theorem gridVector_restrict {n d : ℕ} (hn : 0 < n - 1) (e : Fin d ↪ Fin (n - 1)) :
    let P := (unitIidUnitMarginalLaw d).toMeasure
    let G (z : Fin d → unitInterval) i := gridIndex (n - 1) hn (z i)
    let A := {z | Function.Injective (G z)}
    Measure.map G (P.restrict A) = P A • Measure.map
      (fun (π : Equiv.Perm (Fin (n - 1))) => π ∘ e) (uniformPermLaw n).toMeasure := by
  classical
  intro P G A
  let s : Set (Fin d → Fin (n - 1)) := {v | Function.Injective v}
  have hG : Measurable G := Measurable.of_eval fun i =>
    (measurable_gridIndex _ hn).comp (measurable_pi_apply i)
  have hs : MeasurableSet s := .of_discrete
  change Measure.map G (P.restrict (G ⁻¹' s)) = P (G ⁻¹' s) • _
  rw [← Measure.restrict_map hG hs, map_samplePermutation, ← Measure.map_apply hG hs]
  change (Measure.map G P).restrict s = (Measure.map G P) s • uniformOn s
  rw [show Measure.map G P = uniformOn Set.univ from map_gridVector hn]
  ext B hB
  rw [Measure.restrict_apply hB, Measure.smul_apply, smul_eq_mul, Set.inter_comm]
  simpa [Set.univ_inter, mul_comm] using
    (uniformOn_inter (s := (Set.univ : Set (Fin d → Fin (n - 1)))) Set.finite_univ
      (t := s) (u := B))

private theorem integral_gridVector_restrict {t : PlaneTree} {d : ℕ}
    (hn : 0 < t.size - 1) (e : Fin d ↪ Fin (t.size - 1)) (f : (Fin d → ℝ) →ᵇ ℝ) :
    let P := (unitIidUnitMarginalLaw d).toMeasure
    let G (z : Fin d → unitInterval) i := gridIndex (t.size - 1) hn (z i)
    let A := {z | Function.Injective (G z)}
    ∫ z in A, f (fun i => rankValue t.size (G z i)) ∂P =
      (P A).toReal * ∫ w, f w ∂(uniformEdgeOrderMarginalLaw t e).toMeasure := by
  intro P G A
  let R (v : Fin d → Fin (t.size - 1)) (i : Fin d) := rankValue t.size (v i)
  have hR : Measurable R := .of_discrete
  have hG : Measurable G := Measurable.of_eval fun i =>
    (measurable_gridIndex _ hn).comp (measurable_pi_apply i)
  have hF : Measurable (fun (π : Equiv.Perm (Fin (t.size - 1))) => π ∘ e) := by
    intro s _
    exact MeasurableSpace.measurableSet_top
  calc
    ∫ z in A, f (R (G z)) ∂P =
        ∫ v, f (R v) ∂Measure.map G (P.restrict A) :=
      (integral_map hG.aemeasurable (f.continuous.measurable.comp hR).aestronglyMeasurable).symm
    _ = (P A).toReal * ∫ w, f w ∂(uniformEdgeOrderMarginalLaw t e).toMeasure := by
      rw [gridVector_restrict hn e, integral_smul_measure]
      congr 1
      have h := integral_map (μ := Measure.map
        (fun (π : Equiv.Perm (Fin (t.size - 1))) => π ∘ e) (uniformPermLaw t.size).toMeasure)
        hR.aemeasurable f.continuous.measurable.aestronglyMeasurable
      rw [Measure.map_map hR hF] at h
      exact h.symm

private theorem ae_tendsto_grid {n : ℕ → ℕ} (hn0 : ∀ m, 0 < n m - 1)
    (hn : Tendsto n atTop atTop) (d : ℕ) :
    ∀ᵐ z ∂(unitIidUnitMarginalLaw d).toMeasure,
      Tendsto (fun m i => rankValue (n m) (gridIndex (n m - 1) (hn0 m) (z i))) atTop
        (𝓝 fun i => (z i : ℝ)) ∧
      ∀ᶠ m in atTop, Function.Injective (fun i => gridIndex (n m - 1) (hn0 m) (z i)) := by
  have hunit : ∀ᵐ z ∂(unitIidUnitMarginalLaw d).toMeasure, ∀ i, (z i : ℝ) < 1 := by
    refine eventually_all.mpr fun i => ?_
    have hi := Measure.ae_eval_ne (fun _ : Fin d => (volume : Measure unitInterval)) i 1
    filter_upwards [hi] with z hz
    exact lt_of_le_of_ne (z i).2.2 (fun he => hz (Subtype.ext he))
  filter_upwards [hunit, ae_injective_unitVector d] with z hz hinj
  let v (m : ℕ) (i : Fin d) := rankValue (n m) (gridIndex (n m - 1) (hn0 m) (z i))
  have hi (i : Fin d) : Tendsto (fun m => v m i) atTop (𝓝 (z i : ℝ)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun m => dist_rankValue_gridIndex (hn0 m) (z i) (hz i))
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hn)
  refine ⟨tendsto_pi_nhds.mpr hi, ?_⟩
  have he (i j : Fin d) : ∀ᶠ m in atTop, i ≠ j → v m i ≠ v m j := by
    by_cases hij : i = j
    · simp [hij]
    · have hne : ((z i : ℝ), (z j : ℝ)) ∉ Set.diagonal ℝ :=
        fun heq => hij (hinj (Subtype.ext heq))
      exact (((hi i).prodMk_nhds (hi j)).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds hne)).mono (fun _ h _ => h)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i)] with m h
  exact fun i j hEq => by_contra fun hij => h i j hij (congrArg (rankValue (n m)) hEq)

private theorem tendsto_integral_on_eventually_full_sets
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] {P : Measure X} [IsFiniteMeasure P] {A : ℕ → Set X}
    (hA : ∀ n, MeasurableSet (A n)) {v : ℕ → X → Y} (hv : ∀ n, Measurable (v n))
    {c : X → Y} (hc : ∀ᵐ z ∂P, Tendsto (fun n => v n z) atTop (𝓝 (c z)) ∧
      ∀ᶠ n in atTop, z ∈ A n) (f : Y →ᵇ ℝ) :
    Tendsto (fun n => ∫ z in A n, f (v n z) ∂P) atTop (𝓝 (∫ z, f (c z) ∂P)) := by
  have hD : Tendsto (fun n => ∫ z, (A n).indicator (fun w => f (v n w)) z ∂P) atTop
      (𝓝 (∫ z, f (c z) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · exact fun n => ((f.continuous.measurable.comp (hv n)).indicator (hA n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Eventually.of_forall fun z => by
        by_cases hz : z ∈ A n
        · rw [Set.indicator_of_mem hz]
          exact f.norm_coe_le_norm _
        · simp [Set.indicator_of_notMem hz]
    · filter_upwards [hc] with z hz
      apply ((f.continuous.tendsto _).comp hz.1).congr'
      exact hz.2.mono fun n hn => (Set.indicator_of_mem hn (fun w => f (v n w))).symm
  exact hD.congr fun n => integral_indicator (hA n)

private theorem map_unitVector_coe (d : ℕ) :
    Measure.map (fun (z : Fin d → unitInterval) i => (z i : ℝ))
      (unitIidUnitMarginalLaw d).toMeasure = (unitIidMarginalLaw d).toMeasure := by
  let a (i : Fin d) : Address := [i.val]
  have ha : Function.Injective a := fun i j h => Fin.ext (by simpa [a] using h)
  have he := iidEdgeMarkVectorLaw_map_coe ha
  rw [iidEdgeMarkVectorLaw_eq ha] at he
  exact congrArg ProbabilityMeasure.toMeasure he

private theorem tendsto_integral_on_grid {n : ℕ → ℕ} (hn0 : ∀ m, 0 < n m - 1)
    (hn : Tendsto n atTop atTop) {d : ℕ} (f : (Fin d → ℝ) →ᵇ ℝ) :
    let P := (unitIidUnitMarginalLaw d).toMeasure
    let G (m : ℕ) (z : Fin d → unitInterval) i := gridIndex (n m - 1) (hn0 m) (z i)
    let A (m : ℕ) := {z | Function.Injective (G m z)}
    let v (m : ℕ) (z : Fin d → unitInterval) i := rankValue (n m) (G m z i)
    Tendsto (fun m => ∫ z in A m, f (v m z) ∂P) atTop
      (𝓝 (∫ w, f w ∂(unitIidMarginalLaw d).toMeasure)) := by
  intro P G A v
  let c (z : Fin d → unitInterval) (i : Fin d) : ℝ := z i
  have hG (m : ℕ) : Measurable (G m) := Measurable.of_eval fun i =>
    (measurable_gridIndex _ (hn0 m)).comp (measurable_pi_apply i)
  have hA (m : ℕ) : MeasurableSet (A m) := by
    change MeasurableSet (G m ⁻¹' {w | Function.Injective w})
    exact hG m MeasurableSet.of_discrete
  have hv (m : ℕ) : Measurable (v m) := by
    let R (w : Fin d → Fin (n m - 1)) (i : Fin d) := rankValue (n m) (w i)
    change Measurable (R ∘ G m)
    exact (Measurable.of_discrete (f := R)).comp (hG m)
  have hc : Measurable c := Measurable.of_eval fun i =>
    measurable_subtype_coe.comp (measurable_pi_apply i)
  have he : (∫ w, f w ∂(unitIidMarginalLaw d).toMeasure) = ∫ z, f (c z) ∂P := by
    have hm := integral_map (μ := P) hc.aemeasurable f.continuous.measurable.aestronglyMeasurable
    change (∫ w, f w ∂Measure.map c P) = (∫ z, f (c z) ∂P) at hm
    rw [map_unitVector_coe d] at hm
    exact hm
  rw [he]
  exact tendsto_integral_on_eventually_full_sets (P := P) (A := A) (v := v) (c := c)
    hA hv (ae_tendsto_grid hn0 hn d) f

/-- Weak convergence of fixed finite uniform-order marginals to independent unit volumes. -/
theorem tendsto_uniformEdgeOrderMarginalLaw (T : ℕ → PlaneTree) (d : ℕ)
    (hT : Tendsto (fun n => (T n).size) atTop atTop)
    (e : ∀ n, Fin d ↪ Fin ((T n).size - 1)) :
    Tendsto (fun n => uniformEdgeOrderMarginalLaw (T n) (e n)) atTop
      (𝓝 (unitIidMarginalLaw d)) := by
  by_cases hd : d = 0
  · subst d
    apply tendsto_const_nhds.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_singleton
    intro z
    have hz : ({z} : Set (Fin 0 → ℝ)) = Set.univ := Set.eq_univ_of_forall fun _ =>
      Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
    rw [hz, measure_univ, measure_univ]
  have hn (n : ℕ) : 0 < (T n).size - 1 :=
    Nat.zero_lt_of_lt (e n ⟨0, Nat.pos_of_ne_zero hd⟩).isLt
  let P := (unitIidUnitMarginalLaw d).toMeasure
  let G (n : ℕ) (z : Fin d → unitInterval) i := gridIndex ((T n).size - 1) (hn n) (z i)
  let A (n : ℕ) : Set (Fin d → unitInterval) := {z | Function.Injective (G n z)}
  let v (n : ℕ) (z : Fin d → unitInterval) i := rankValue (T n).size (G n z i)
  have hD (f : (Fin d → ℝ) →ᵇ ℝ) :
      Tendsto (fun n => ∫ z in A n, f (v n z) ∂P) atTop
        (𝓝 (∫ w, f w ∂(unitIidMarginalLaw d).toMeasure)) := tendsto_integral_on_grid hn hT f
  have hmass : Tendsto (fun n => (P (A n)).toReal) atTop (𝓝 1) := by
    simpa only [BoundedContinuousFunction.coe_one, Pi.one_apply, integral_const, smul_eq_mul,
      mul_one, measureReal_def, Measure.restrict_apply_univ, measure_univ, ENNReal.toReal_one]
      using hD 1
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hlim := (hD f).div hmass one_ne_zero
  rw [div_one] at hlim
  apply hlim.congr'
  filter_upwards [hmass.eventually_ne one_ne_zero] with n hne
  change ((∫ z in A n, f (v n z) ∂P) / (P (A n)).toReal) = _
  rw [integral_gridVector_restrict (hn n) (e n) f, mul_div_cancel_left₀ _ hne]

private local instance : NullSingletonClass unitMarkLaw.toMeasure where
  measure_singleton := unitMarkLaw_measure_singleton

private theorem frontier_box_null (d : ℕ) (a b : Fin d → ℝ) :
    (unitIidMarginalLaw d).toMeasure (frontier (Set.univ.pi fun i => Set.Icc (a i) (b i))) = 0 := by
  let S := Set.univ.pi fun i => Set.Icc (a i) (b i)
  let U := Set.univ.pi fun i => Set.Ioo (a i) (b i)
  have hS : IsClosed S := isClosed_set_pi fun _ _ => isClosed_Icc
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hUS : U ⊆ S := fun z hz i hi => ⟨(hz i hi).1.le, (hz i hi).2.le⟩
  apply measure_mono_null (t := (⋃ i, {z | z i = a i}) ∪ ⋃ i, {z | z i = b i})
  · intro z hz
    change z ∈ frontier S at hz
    rw [frontier, hS.closure_eq] at hz
    by_contra h
    apply hz.2
    apply interior_maximal hUS hU
    intro i hi
    have hs := hz.1 i hi
    exact ⟨lt_of_le_of_ne hs.1 (fun he => h (Or.inl (Set.mem_iUnion.2 ⟨i, he.symm⟩))),
      lt_of_le_of_ne hs.2 (fun he => h (Or.inr (Set.mem_iUnion.2 ⟨i, he⟩)))⟩
  · apply measure_union_null
    · exact measure_iUnion_null fun i => Measure.pi_hyperplane (fun _ => unitMarkLaw.toMeasure) i _
    · exact measure_iUnion_null fun i => Measure.pi_hyperplane (fun _ => unitMarkLaw.toMeasure) i _

/-- Closed rectangle masses of the normalized ranks converge to the finite iid product masses. -/
theorem tendsto_uniformEdgeOrder_rectangle (T : ℕ → PlaneTree) (d : ℕ)
    (hT : Tendsto (fun n => (T n).size) atTop atTop)
    (e : ∀ n, Fin d ↪ Fin ((T n).size - 1)) (a b : Fin d → ℝ) :
    Tendsto (fun n => (uniformEdgeOrderMarginalLaw (T n) (e n)).toMeasure
      (Set.univ.pi fun i => Set.Icc (a i) (b i))) atTop
      (𝓝 ((unitIidMarginalLaw d).toMeasure
        (Set.univ.pi fun i => Set.Icc (a i) (b i)))) := by
  exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (tendsto_uniformEdgeOrderMarginalLaw T d hT e) (frontier_box_null d a b)

end BGW.Spine

end
