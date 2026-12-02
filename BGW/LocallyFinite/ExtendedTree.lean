/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.Cylinders
public import BGW.Tree.LocallyFinite
public import Mathlib.Topology.Instances.ENat
import Mathlib.Order.SuccPred.ENat

/-!
# Extended ordered plane trees

Canonical `ℕ∞`-valued offspring fields, their coordinatewise topology, finite-tree embedding,
pruning, and finite or capped address-window cylinders. Child indices are one-based and `⊤`
admits every positive child.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open BGW BGW.LocallyFinite
open scoped ENNReal BigOperators Topology

namespace BGW.LocallyFinite.Extended

/-- An offspring count in `ℕ∞`; `⊤` means infinitely many ordered children. -/
abbrev Offspring := Address → ℕ∞

/-- Invalid children have zero offspring, uniformly for finite and infinite degrees. -/
def Canonical (f : Offspring) : Prop :=
  ∀ (u : Address) (j : ℕ), ¬(1 ≤ j ∧ (j : ℕ∞) ≤ f u) → f (u ++ [j]) = 0

/-- Canonical extended fields are ordered plane trees with degrees in `ℕ∞`. -/
abbrev Tree := {f : Offspring // Canonical f}

/-- Coordinate evaluation is continuous for the subtype product topology. -/
theorem continuous_offspring (u : Address) : Continuous (fun T : Tree => T.val u) := by
  exact (continuous_apply u).comp continuous_subtype_val


/-- Convergence of extended trees is exactly convergence of every offspring coordinate. -/
theorem tendsto_iff_coord {ι : Type*} {l : Filter ι} {f : ι → Tree} {T : Tree} :
    Tendsto f l (𝓝 T) ↔ ∀ u, Tendsto (fun i => (f i).val u) l (𝓝 (T.val u)) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]


/-- The extended root degree; `⊤` is the condensation boundary value. -/
def degree (T : Tree) : ℕ∞ := T.val []

/-- A rooted star with root degree `d` and zero offspring at every nonroot address. -/
def rootedStar (d : ℕ∞) : Tree :=
  ⟨fun u => if u = [] then d else 0, by intro u j _; simp⟩

/-- The extended tree with only its root; all invalid-address junk values are zero. -/
def leaf : Tree := ⟨fun _ => 0, fun _ _ _ => rfl⟩

/-- Every coordinate of the extended leaf is zero. -/
@[simp] theorem leaf_offspring (u : Address) : leaf.val u = 0 := by
  rfl


/-- The extended leaf has no children. -/
@[simp] theorem degree_leaf : degree leaf = 0 := by
  rfl


/-- Reroot at child `j`; an absent child is represented by `leaf`. -/
def child (T : Tree) (j : ℕ) : Tree :=
  ⟨fun u => T.val (j :: u), fun u k hk => T.property (j :: u) k hk⟩

/-- Rerooting at a child shifts addresses by that child index. -/
@[simp] theorem child_offspring (T : Tree) (j : ℕ) (u : Address) :
    (child T j).val u = T.val (j :: u) := by
  rfl


/-- Reroot at an arbitrary address; absent addresses have canonical zero junk values. -/
def subtree (T : Tree) (u : Address) : Tree :=
  ⟨fun v => T.val (u ++ v), fun v j hj => by
    simpa only [List.append_assoc] using T.property (u ++ v) j hj⟩

/-- Rerooting at an address prepends it to every coordinate address. -/
@[simp] theorem subtree_offspring (T : Tree) (u v : Address) :
    (subtree T u).val v = T.val (u ++ v) := by
  rfl


/-- Membership of an address, including the root and present leaves. -/
def Present (T : Tree) : Address → Prop
  | [] => True
  | j :: u => 1 ≤ j ∧ (j : ℕ∞) ≤ degree T ∧ Present (child T j) u

/-- The root is present in every extended tree. -/
@[simp] theorem present_nil (T : Tree) : Present T [] := by
  trivial


/-- Presence at a cons address is validity of its head plus presence in its child. -/
@[simp] theorem present_cons (T : Tree) (j : ℕ) (u : Address) :
    Present T (j :: u) ↔ 1 ≤ j ∧ (j : ℕ∞) ≤ degree T ∧ Present (child T j) u := by
  rfl


/-- Every positive child is present below a degree-`⊤` vertex. -/
theorem present_of_degree_eq_top {T : Tree} {j : ℕ} (hj : 1 ≤ j)
    (hT : degree T = ⊤) : Present T [j] := by
  simp [Present, hj, hT]


/-- Keep a coordinate only if every prefix is a valid child in the retained field. -/
private def pruneRaw (f : Offspring) : Address → ℕ∞
  | [] => f []
  | j :: u => if 1 ≤ j ∧ (j : ℕ∞) ≤ f [] then pruneRaw (fun v => f (j :: v)) u else 0


private theorem canonical_zero_descendants {f : Offspring} (hf : Canonical f)
    {u : Address} (hu : f u = 0) : ∀ v, f (u ++ v) = 0
  | [] => by simpa using hu
  | j :: v => by
      exact canonical_zero_descendants
        (fun v k hk => by simpa only [List.append_assoc] using hf (u ++ v) k hk)
        (by
          simpa only [List.append_nil] using hf u j (by
            intro h
            have hzero : (j : ℕ∞) ≤ 0 := by simpa [hu] using h.2
            have hj : j = 0 := by exact_mod_cast (le_zero_iff.mp hzero)
            omega)) v

private theorem canonical_zero_of_absent {f : Offspring} (hf : Canonical f)
    (u : Address) (j : ℕ) (hj : ¬(1 ≤ j ∧ (j : ℕ∞) ≤ f u)) (v : Address) :
    f (u ++ j :: v) = 0 := by
  simpa only [List.append_assoc, List.singleton_append] using
    canonical_zero_descendants hf (hf u j hj) v

/-- Pruning an extended raw field produces a canonical field. -/
private theorem canonical_pruneRaw (f : Offspring) : Canonical (pruneRaw f) := by
  intro u j
  induction u generalizing f with
  | nil =>
      simp only [List.nil_append, pruneRaw]
      intro hj
      rw [ite_eq_right hj]
  | cons i u ih =>
      by_cases hi : 1 ≤ i ∧ (i : ℕ∞) ≤ f []
      · simpa only [List.cons_append, pruneRaw, ite_eq_left hi] using ih (fun v => f (i :: v))
      · simp [List.cons_append, pruneRaw, hi]


/-- The extended tree obtained by discarding counts at absent addresses. -/
@[no_expose] def prune (f : Offspring) : Tree := ⟨pruneRaw f, canonical_pruneRaw f⟩

/-- Pruning preserves the root coordinate. -/
@[simp] theorem degree_prune (f : Offspring) : degree (prune f) = f [] := by
  rfl


/-- Pruning below the root keeps valid children and turns every absent child into a leaf. -/
theorem child_prune (f : Offspring) (j : ℕ) :
    child (prune f) j =
      if 1 ≤ j ∧ (j : ℕ∞) ≤ f [] then prune (fun v => f (j :: v)) else leaf := by
  apply Subtype.ext
  funext u
  by_cases hj : 1 ≤ j ∧ (j : ℕ∞) ≤ f [] <;>
    simp [child, prune, pruneRaw, hj]


/-- Pruning leaves every coordinate of an already canonical field unchanged. -/
@[simp] theorem prune_val {f : Offspring} (hf : Canonical f) (u : Address) :
    (prune f).val u = f u := by
  induction u generalizing f with
  | nil => rfl
  | cons j u ih =>
      have hs : Canonical (fun v => f (j :: v)) := fun v k hk => hf (j :: v) k hk
      by_cases hj : 1 ≤ j ∧ (j : ℕ∞) ≤ f []
      · simpa only [prune, pruneRaw, ite_eq_left hj] using ih hs
      · change pruneRaw f (j :: u) = f (j :: u)
        rw [pruneRaw, ite_eq_right hj]
        exact (canonical_zero_of_absent hf [] j hj u).symm


/-- Coordinate evaluation of extended pruning is measurable. -/
private theorem measurable_pruneRaw_eval (u : Address) :
    Measurable (fun f : Offspring => pruneRaw f u) := by
  induction u with
  | nil => exact measurable_pi_apply []
  | cons j u ih =>
      have hs : Measurable (fun f : Offspring => fun v => f (j :: v)) :=
        Measurable.of_eval fun v => measurable_pi_apply (j :: v)
      have hP : MeasurableSet {f : Offspring | 1 ≤ j ∧ (j : ℕ∞) ≤ f []} := by
        have hs : MeasurableSet {k : ℕ∞ | 1 ≤ j ∧ (j : ℕ∞) ≤ k} :=
          (Set.to_countable _).measurableSet
        exact hs.preimage (measurable_pi_apply [])
      exact Measurable.ite hP (ih.comp hs) measurable_const


/-- Extended pruning is measurable for the product and subtype σ-algebras. -/
theorem measurable_prune : Measurable prune := by
  exact Measurable.subtype_mk (Measurable.of_eval measurable_pruneRaw_eval)


private theorem canonical_natCast_offspring (T : LocallyFinite.Tree) :
    Canonical (fun u => (T.val u : ℕ∞)) := by
  intro u j hj
  have hz : T.val (u ++ [j]) = 0 := by
    apply T.property u j
    intro h
    apply hj
    refine ⟨h.1, ?_⟩
    change (j : ℕ∞) ≤ (T.val u : ℕ∞)
    exact_mod_cast h.2
  change ((T.val (u ++ [j]) : ℕ) : ℕ∞) = 0
  rw [hz]
  rfl

/-- Embed a locally finite tree by casting every finite degree to `ℕ∞`. -/
def ofTree (T : LocallyFinite.Tree) : Tree := prune (fun u => (T.val u : ℕ∞))

/-- The natural finite-tree embedding agrees coordinatewise with the cast. -/
@[simp] theorem ofTree_offspring (T : LocallyFinite.Tree) (u : Address) :
    (ofTree T).val u = (T.val u : ℕ∞) := by
  exact prune_val (canonical_natCast_offspring T) u

/-- The natural embedding of locally finite trees is injective. -/
theorem ofTree_injective : Function.Injective ofTree := by
  intro S T h
  apply Subtype.ext
  funext u
  have hu := congrArg (fun R : Tree => R.val u) h
  simpa only [ofTree_offspring, ENat.natCast_inj] using hu


/-- The natural finite embedding is measurable. -/
theorem measurable_ofTree : Measurable ofTree := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro u
  have hm : Measurable (fun T : LocallyFinite.Tree => (T.val u : ℕ∞)) :=
    (measurable_of_countable (fun k : ℕ => (k : ℕ∞))).comp
      (LocallyFinite.continuous_offspring u).measurable
  convert hm using 1
  funext T
  exact prune_val (canonical_natCast_offspring T) u


/-- The natural embedding is continuous for the two coordinatewise tree topologies. -/
theorem continuous_ofTree : Continuous ofTree := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro u
  have hc : Continuous (fun T : LocallyFinite.Tree => (T.val u : ℕ∞)) :=
    ENat.isEmbedding_natCast.continuous.comp (LocallyFinite.continuous_offspring u)
  exact hc.congr fun T => (ofTree_offspring T u).symm


/-- The natural embedding is a topological embedding, not merely an injective map. -/
theorem isEmbedding_ofTree : Topology.IsEmbedding ofTree := by
  apply (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp
  have hval : Topology.IsEmbedding (fun T : LocallyFinite.Tree => T.val) :=
    Topology.IsEmbedding.subtypeVal
  have h := (Topology.IsEmbedding.piMap fun _ : Address => ENat.isEmbedding_natCast).comp hval
  convert h using 1
  funext T u
  simp only [Function.comp_apply, Pi.map_apply, ofTree_offspring]


/-- Embed an existing finite `PlaneTree` through its locally finite representation. -/
def ofPlaneTree (t : PlaneTree) : Tree := ofTree t.toLocallyFinite

/-- The finite plane-tree leaf embeds as the extended leaf. -/
@[simp] theorem ofPlaneTree_leaf : ofPlaneTree PlaneTree.leaf = leaf := by
  apply Subtype.ext
  funext u
  simp [ofPlaneTree]


/-- The finite embedding has the same root degree as the source tree. -/
@[simp] theorem degree_ofPlaneTree (t : PlaneTree) :
    degree (ofPlaneTree t) = (t.rootDegree : ℕ∞) := by
  change (LocallyFinite.degree t.toLocallyFinite : ℕ∞) = (t.rootDegree : ℕ∞)
  rw [PlaneTree.degree_toLocallyFinite]



/-- A finite address-window cylinder, fixing exactly the listed coordinates. -/
def cylinder (A : Finset Address) (a : Address → ℕ∞) : Set Tree :=
  {T | ∀ u ∈ A, T.val u = a u}

/-- Membership in a finite address-window cylinder unfolds to finitely many equations. -/
@[simp] theorem mem_cylinder {A : Finset Address} {a : Address → ℕ∞} {T : Tree} :
    T ∈ cylinder A a ↔ ∀ u ∈ A, T.val u = a u := by
  rfl


/-- Every finite address-window cylinder is measurable. -/
theorem measurableSet_cylinder (A : Finset Address) (a : Address → ℕ∞) :
    MeasurableSet (cylinder A a) := by
  rw [show cylinder A a = ⋂ u : Address, ⋂ (_ : u ∈ A),
      (fun T : Tree => T.val u) ⁻¹' {a u} by ext T; simp [cylinder]]
  exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
    ((measurable_pi_apply u).comp measurable_subtype_coe) (by trivial)



/-- Extended cylinders pull back to offspring cylinders with singleton constraints at
finite values and empty constraints at `⊤`. -/
theorem preimage_ofTree_cylinder (A : Finset Address) (a : Address → ℕ∞) :
    ofTree ⁻¹' cylinder A a =
      offspringCylinder A (fun u => {k | (k : ℕ∞) = a u}) := by
  ext T
  simp [cylinder, offspringCylinder]


/-- Every finite-valued address-window cylinder is clopen. -/
theorem isClopen_cylinder (A : Finset Address) (a : Address → ℕ) :
    IsClopen (cylinder A (fun u => (a u : ℕ∞))) := by
  rw [show cylinder A (fun u => (a u : ℕ∞)) = ⋂ u : Address, ⋂ (_ : u ∈ A),
      (fun T : Tree => T.val u) ⁻¹' {(a u : ℕ∞)} by ext T; simp [cylinder]]
  apply A.finite_toSet.isClopen_biInter
  intro u hu
  have hs : IsClopen ({(a u : ℕ∞)} : Set ℕ∞) :=
    ⟨isClosed_singleton, ENat.isOpen_singleton (ENat.natCast_ne_top _)⟩
  exact hs.preimage (continuous_offspring u)


/-- A mixed clopen window caps every coordinate at its finite threshold `K u + 1`.
Finite equations use `K u ≥ a u`; a `⊤` pattern expresses `K u < T.val u`. -/
def cappedCylinder (A : Finset Address) (a : Address → ℕ∞) (K : Address → ℕ) : Set Tree :=
  {T | ∀ u ∈ A, min (T.val u) ((K u : ℕ∞) + 1) = min (a u) ((K u : ℕ∞) + 1)}

/-- Membership in a capped window is the conjunction of its capped coordinate equations. -/
@[simp] theorem mem_cappedCylinder {A : Finset Address} {a : Address → ℕ∞}
    {K : Address → ℕ} {T : Tree} :
    T ∈ cappedCylinder A a K ↔
      ∀ u ∈ A, min (T.val u) ((K u : ℕ∞) + 1) = min (a u) ((K u : ℕ∞) + 1) := by
  rfl


/-- Every capped address window is clopen, including its `⊤`-threshold constraints. -/
theorem isClopen_cappedCylinder (A : Finset Address) (a : Address → ℕ∞)
    (K : Address → ℕ) :
    IsClopen (cappedCylinder A a K) := by
  rw [show cappedCylinder A a K = ⋂ u : Address, ⋂ (_ : u ∈ A),
      (fun T : Tree => min (T.val u) ((K u : ℕ∞) + 1)) ⁻¹'
        {min (a u) ((K u : ℕ∞) + 1)} by ext T; simp [cappedCylinder]]
  apply A.finite_toSet.isClopen_biInter
  intro u hu
  have hfin : min (a u) ((K u : ℕ∞) + 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (min_le_right _ _)
  have hs : IsClopen ({min (a u) ((K u : ℕ∞) + 1)} : Set ℕ∞) :=
    ⟨isClosed_singleton, ENat.isOpen_singleton hfin⟩
  exact hs.preimage ((continuous_offspring u).min continuous_const)


/-- With sufficiently large caps, a capped window is its finite-valued exact cylinder. -/
theorem cappedCylinder_eq_cylinder (A : Finset Address) (a : Address → ℕ) (K : Address → ℕ)
    (hK : ∀ u ∈ A, a u ≤ K u) :
    cappedCylinder A (fun u => (a u : ℕ∞)) K = cylinder A (fun u => (a u : ℕ∞)) := by
  ext T
  simp only [mem_cappedCylinder, mem_cylinder]
  apply forall_congr'
  intro u
  apply imp_congr_right
  intro hu
  have ha : min (a u : ℕ∞) ((K u : ℕ∞) + 1) = (a u : ℕ∞) :=
    min_eq_left (by exact_mod_cast Nat.le.step (hK u hu))
  rw [ha]
  constructor
  · intro h
    have hax : (a u : ℕ∞) ≤ T.val u := by rw [← h]; exact min_le_left _ _
    have haK : (a u : ℕ∞) < (K u : ℕ∞) + 1 := by
      exact_mod_cast Nat.lt_succ_of_le (hK u hu)
    rcases min_choice (T.val u) ((K u : ℕ∞) + 1) with hx | hx
    · exact hx.symm.trans h
    · have hxa : (K u : ℕ∞) + 1 = (a u : ℕ∞) := hx.symm.trans h
      rw [hxa] at haK
      exact (lt_irrefl _ haK).elim
  · intro h
    rw [h]
    exact ha


/-- At one address and with a `⊤` pattern, a capped window is a strict degree threshold. -/
theorem cappedCylinder_singleton_top (u : Address) (K : ℕ) :
    cappedCylinder {u} (fun _ => ⊤) (fun _ => K) = {T | (K : ℕ∞) < T.val u} := by
  ext T
  simp only [cappedCylinder, Finset.mem_singleton, forall_eq, Set.mem_ofPred_eq]
  rw [min_eq_right le_top, min_eq_right_iff]
  exact ENat.natCast_add_one_le_iff


/-- The empty window imposes no restriction, including at infinite degree. -/
@[simp] theorem cylinder_empty (a : Address → ℕ∞) : cylinder ∅ a = Set.univ := by
  ext T
  simp [cylinder]


/-- Inserting an address intersects the old cylinder with one coordinate equation. -/
theorem cylinder_insert (u : Address) (A : Finset Address) (a : Address → ℕ∞) :
    cylinder (insert u A) a = cylinder A a ∩ {T | T.val u = a u} := by
  ext T
  simp [cylinder, and_comm]


/-- Finite rooted stars converge to the `⊤`-rooted star in the tree topology. -/
theorem tendsto_rootedStar_natCast :
    Tendsto (fun n : ℕ => rootedStar (n : ℕ∞)) atTop (𝓝 (rootedStar ⊤)) := by
  rw [tendsto_iff_coord]
  intro u
  by_cases hu : u = []
  · subst u
    simpa [rootedStar] using ENat.tendsto_natCast_nhds_top
  · simp [rootedStar, hu]


end BGW.LocallyFinite.Extended
