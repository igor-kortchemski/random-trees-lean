/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.RemyLoopGlu
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Infinite Rémy and plane preferential-attachment processes

The plane preferential-attachment process grows a planted plane tree by grafting in a uniform
corner. Rémy's process grows a leaf-labelled tree by splitting a uniform edge and attaching a new
leaf. Both are packaged as trajectory measures on sequences indexed by `ℕ`: coordinate `n`
contains a plane tree with `n + 1` vertices and a Rémy tree with `n + 2` labelled leaves.
The planted looptree and glued Rémy tree are observed as isomorphism classes of simplified finite
graphs. Their whole-sequence equality in law is the simplified-graph form of the joint equality in
distribution in Proposition `prop:coupling` in [CurienDuquesneKortchemskiManolescu2015].

The four Markov-kernel and trajectory-probability instances are scoped to `BGW.RandomGrowth`.
Downstream modules activate them and the six discrete component instances as follows, without
introducing another discrete instance:

```lean
open scoped BGW.RandomGrowth

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.remyStateMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSingletonClass
  BGW.RandomGrowth.remyStateFinite
  BGW.RandomGrowth.graphIsoClassMeasurableSpace
```
-/

@[expose] public section

namespace BGW.RandomGrowth

open BGW.Looptrees BGW.StableTrees
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped BGW.RandomGrowth

/-- The natural index equivalence between an initial interval and `Fin (k + 1)`. -/
private def iicFinEquiv (k : ℕ) : Finset.Iic k ≃ Fin (k + 1) where
  toFun i := ⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩
  invFun i := ⟨i, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindex an initial-segment history by `Fin (k + 1)`. -/
private def historyEquiv (X : ℕ → Type*) (k : ℕ) :
    (Π i : Finset.Iic k, X (i : ℕ)) ≃ ((i : Fin (k + 1)) → X (i : ℕ)) :=
  Equiv.piCongrLeft (fun i : Fin (k + 1) => X (i : ℕ)) (iicFinEquiv k)

private theorem measurable_historyEquiv {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (k : ℕ) : Measurable (historyEquiv X k) := by
  unfold historyEquiv
  apply measurable_piCongrLeft

private def singleHistory (X : ℕ → Type*) (x : X 0) : (i : Fin 1) → X (i : ℕ) :=
  Fin.cons (α := fun i : Fin 1 => X (i : ℕ)) x (fun i => i.elim0)

private theorem measurable_historyEquiv_symm {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] (k : ℕ) : Measurable (historyEquiv X k).symm := by
  exact (MeasurableEquiv.piCongrLeft (fun i : Fin (k + 1) => X (i : ℕ))
    (iicFinEquiv k)).symm.measurable

private def finHistory (X : ℕ → Type*) (k : ℕ) (ω : (n : ℕ) → X n) :
    (i : Fin (k + 1)) → X (i : ℕ) :=
  historyEquiv X k (Preorder.frestrictLe k ω)

private theorem measurable_finHistory {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (k : ℕ) : Measurable (finHistory X k) := by
  exact (measurable_historyEquiv k).comp (Preorder.measurable_frestrictLe k)

private noncomputable def qKernel {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSingletonClass (X n)] [∀ n, Countable (X n)]
    (q : (n : ℕ) → (Π i : Finset.Iic n, X (i : ℕ)) → PMF (X (n + 1))) (n : ℕ) :
    Kernel (Π i : Finset.Iic n, X (i : ℕ)) (X (n + 1)) :=
  Kernel.ofFunOfCountable fun h => (q n h).toMeasure

private instance qKernel_isMarkov {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSingletonClass (X n)] [∀ n, Countable (X n)]
    (q : (n : ℕ) → (Π i : Finset.Iic n, X (i : ℕ)) → PMF (X (n + 1))) (n : ℕ) :
    IsMarkovKernel (qKernel q n) where
  isProbabilityMeasure h := by
    change IsProbabilityMeasure (q n h).toMeasure
    infer_instance

private theorem map_finHistory_zero {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSingletonClass (X n)] [∀ n, Countable (X n)]
    (μ : Measure (X 0))
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X (i : ℕ)) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure μ κ).map (finHistory X 0) =
      μ.map (singleHistory X) := by
  rw [show finHistory X 0 = historyEquiv X 0 ∘ Preorder.frestrictLe 0 from rfl,
    ← Measure.map_map (measurable_historyEquiv 0) (Preorder.measurable_frestrictLe 0),
    Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_zero,
    Measure.map_comp _ _ (measurable_historyEquiv 0),
    Kernel.deterministic_map (Preorder.measurable_frestrictLe₂ _)
      (measurable_historyEquiv 0), Measure.deterministic_comp_eq_map,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x i
  have hi : i = 0 := by apply Fin.ext; exact Nat.lt_one_iff.mp i.isLt
  subst i
  simp [singleHistory, historyEquiv, Equiv.piCongrLeft_apply, iicFinEquiv,
    Preorder.frestrictLe₂, uniqueElim]

private theorem bind_pmf_toMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α] (p : PMF α) (f : α → PMF β) :
    p.toMeasure.bind (fun a => (f a).toMeasure) = (p.bind f).toMeasure := by
  ext s hs
  rw [Measure.bind_apply hs (measurable_of_countable _).aemeasurable,
    PMF.toMeasure_bind_apply p f s hs, lintegral_countable']
  apply tsum_congr
  intro a
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]

private theorem map_finHistory_succ {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSingletonClass (X n)] [∀ n, Countable (X n)]
    (μ : Measure (X 0)) [IsProbabilityMeasure μ]
    (q : (n : ℕ) → (Π i : Finset.Iic n, X (i : ℕ)) → PMF (X (n + 1))) (k : ℕ) :
    (Kernel.trajMeasure μ (qKernel q)).map (finHistory X (k + 1)) =
      ((Kernel.trajMeasure μ (qKernel q)).map (finHistory X k)).bind fun h =>
        (q k ((historyEquiv X k).symm h)).toMeasure.map (Fin.snoc h) := by
  let g : ((Π i : Finset.Iic k, X (i : ℕ)) × X (k + 1)) →
      ((i : Fin (k + 2)) → X (i : ℕ)) :=
    fun p => Fin.snoc (historyEquiv X k p.1) p.2
  have hg : Measurable g := measurable_of_countable _
  have hfun : finHistory X (k + 1) =
      g ∘ fun ω => (Preorder.frestrictLe k ω, ω (k + 1)) := by
    funext ω i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, g, Fin.snoc_last]
      simp [finHistory, historyEquiv, Equiv.piCongrLeft_apply, iicFinEquiv,
        Preorder.frestrictLe]
    · simp only [Function.comp_apply, g, Fin.snoc_castSucc]
      simp [finHistory, historyEquiv, Equiv.piCongrLeft_apply, iicFinEquiv,
        Preorder.frestrictLe]
  have hpair := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (μ₀ := μ) (κ := qKernel q) (a := k)
  calc
    (Kernel.trajMeasure μ (qKernel q)).map (finHistory X (k + 1)) =
        ((Kernel.trajMeasure μ (qKernel q)).map
          (fun ω => (Preorder.frestrictLe k ω, ω (k + 1)))).map g := by
      rw [hfun]
      exact (Measure.map_map hg (by fun_prop)).symm
    _ = (((Kernel.trajMeasure μ (qKernel q)).map (Preorder.frestrictLe k)) ⊗ₘ
        qKernel q k).map g := by rw [hpair]
    _ = ((Kernel.trajMeasure μ (qKernel q)).map (finHistory X k)).bind fun h =>
        (q k ((historyEquiv X k).symm h)).toMeasure.map (Fin.snoc h) := by
      ext s hs
      rw [Measure.map_apply hg hs, Measure.compProd_apply (hg hs),
        Measure.bind_apply hs (measurable_of_countable _).aemeasurable]
      change (∫⁻ u, (q k u).toMeasure (Prod.mk u ⁻¹' (g ⁻¹' s))
          ∂(Kernel.trajMeasure μ (qKernel q)).map (Preorder.frestrictLe k)) = _
      rw [show (Kernel.trajMeasure μ (qKernel q)).map (finHistory X k) =
        ((Kernel.trajMeasure μ (qKernel q)).map (Preorder.frestrictLe k)).map
          (historyEquiv X k) by
            exact (Measure.map_map (measurable_historyEquiv k)
              (Preorder.measurable_frestrictLe k)).symm]
      rw [lintegral_map (measurable_of_countable _) (measurable_historyEquiv k)]
      apply lintegral_congr
      intro u
      rw [Equiv.symm_apply_apply, Measure.map_apply (measurable_of_countable _) hs]
      rfl

/-- The discrete measurable space used for plane trees in this module. -/
local instance planeTreeMeasurableSpace : MeasurableSpace PlaneTree := ⊤

/-- Singletons are measurable for the discrete plane-tree measurable space. -/
local instance planeTreeMeasurableSingletonClass : MeasurableSingletonClass PlaneTree :=
  ⟨fun _ => trivial⟩

/-- The discrete measurable space used for Marchal states in this module. -/
local instance remyStateMeasurableSpace (n : ℕ) : MeasurableSpace (Marchal.State n) := ⊤

/-- Singletons are measurable for the discrete Marchal-state measurable space. -/
local instance remyStateMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (Marchal.State n) :=
  ⟨fun _ => trivial⟩

/-- Marchal states at a fixed size are finite, hence countable. -/
local instance remyStateFinite (n : ℕ) : Finite (Marchal.State n) :=
  Marchal.finite_state n

/-- The discrete measurable space used for simplified graph classes in this module. -/
local instance graphIsoClassMeasurableSpace : MeasurableSpace GraphIsoClass := ⊤

/-- The last-history-coordinate step kernel for plane preferential attachment. -/
noncomputable def planeStepKernel (n : ℕ) :
    Kernel (Π _i : Finset.Iic n, PlaneTree) PlaneTree :=
  Kernel.ofFunOfCountable fun h => (planeStep (h ⟨n, by simp⟩)).toMeasure

/-- Evaluating the plane step kernel at a history gives the last state's step PMF as a measure. -/
theorem planeStepKernel_apply (n : ℕ) (h : Π _i : Finset.Iic n, PlaneTree) :
    planeStepKernel n h = (planeStep (h ⟨n, by simp⟩)).toMeasure := rfl

/-- Every plane preferential-attachment step kernel is Markov. -/
scoped instance planeStepKernel_isMarkov (n : ℕ) : IsMarkovKernel (planeStepKernel n) where
  isProbabilityMeasure h := by
    change IsProbabilityMeasure (planeStep (h ⟨n, by simp⟩)).toMeasure
    infer_instance

/-- The Ionescu–Tulcea trajectory law of plane preferential attachment from the one-vertex
seed. -/
noncomputable def planeProcessLaw : Measure (ℕ → PlaneTree) :=
  Kernel.trajMeasure (X := fun _ : ℕ => PlaneTree)
    (Measure.dirac PlaneTree.leaf) planeStepKernel

/-- The plane preferential-attachment trajectory law is a probability measure. -/
scoped instance planeProcessLaw_isProbability : IsProbabilityMeasure planeProcessLaw := by
  unfold planeProcessLaw
  infer_instance

/-- The first `k + 1` coordinates of a plane trajectory, in the finite history space. -/
def planeHistory (k : ℕ) (ω : ℕ → PlaneTree) : Fin (k + 1) → PlaneTree :=
  fun i => ω (i : ℕ)

/-- Finite plane-history projection is measurable. -/
theorem measurable_planeHistory (k : ℕ) : Measurable (planeHistory k) := by
  change Measurable (finHistory _ k)
  exact measurable_finHistory k

/-- Projection of the infinite plane process recovers the joint finite-history law. -/
theorem planeProcessLaw_map_history (k : ℕ) :
    planeProcessLaw.map (planeHistory k) = (planeHistoryLaw k).toMeasure := by
  let q : (n : ℕ) → (Π _i : Finset.Iic n, PlaneTree) → PMF PlaneTree :=
    fun n h => planeStep (h ⟨n, by simp⟩)
  have hseed : singleHistory (fun _ : ℕ => PlaneTree) PlaneTree.leaf =
      (fun _ : Fin 1 => PlaneTree.leaf) := by
    funext i
    have hi : i = 0 := by apply Fin.ext; exact Nat.lt_one_iff.mp i.isLt
    subst i
    rfl
  induction k with
  | zero =>
    change (Kernel.trajMeasure (Measure.dirac PlaneTree.leaf) (qKernel q)).map
      (finHistory (fun _ : ℕ => PlaneTree) 0) = (planeHistoryLaw 0).toMeasure
    rw [map_finHistory_zero, Measure.map_dirac' (measurable_of_countable _),
      planeHistoryLaw, PMF.toMeasure_pure]
    exact congrArg Measure.dirac hseed
  | succ k ih =>
    change (Kernel.trajMeasure (Measure.dirac PlaneTree.leaf) (qKernel q)).map
      (finHistory (fun _ : ℕ => PlaneTree) (k + 1)) = (planeHistoryLaw (k + 1)).toMeasure
    change (Kernel.trajMeasure (Measure.dirac PlaneTree.leaf) (qKernel q)).map
      (finHistory (fun _ : ℕ => PlaneTree) k) = (planeHistoryLaw k).toMeasure at ih
    rw [map_finHistory_succ, ih, planeHistoryLaw]
    rw [← bind_pmf_toMeasure]
    congr 1
    funext h
    change Measure.map (Fin.snoc (α := fun _ : Fin (k + 2) => PlaneTree) h)
      (planeStep (h (Fin.last k))).toMeasure = _
    rw [PMF.toMeasure_map _ _ (measurable_of_countable _)]

/-- The last-history-coordinate Marchal kernel at `α = 2`, defined on all histories. On binary
inputs it is Rémy's uniform-edge growth; the seeded process stays binary. -/
noncomputable def remyStepKernel (n : ℕ) :
    Kernel (Π i : Finset.Iic n, Marchal.State ((i : ℕ) + 1)) (Marchal.State (n + 2)) :=
  Kernel.ofFunOfCountable fun h =>
    (Marchal.step (α := 2) one_lt_two le_rfl n (h ⟨n, by simp⟩)).toMeasure

/-- Evaluating the Rémy step kernel at a history gives the last state's step PMF as a measure. -/
theorem remyStepKernel_apply (n : ℕ)
    (h : Π i : Finset.Iic n, Marchal.State ((i : ℕ) + 1)) :
    remyStepKernel n h =
      (Marchal.step (α := 2) one_lt_two le_rfl n (h ⟨n, by simp⟩)).toMeasure := rfl

/-- Every Rémy step kernel is Markov. -/
scoped instance remyStepKernel_isMarkov (n : ℕ) : IsMarkovKernel (remyStepKernel n) where
  isProbabilityMeasure h := by
    change IsProbabilityMeasure
      (Marchal.step (α := 2) one_lt_two le_rfl n (h ⟨n, by simp⟩)).toMeasure
    infer_instance

/-- The Ionescu–Tulcea trajectory law of Rémy's algorithm from the one-edge seed. -/
noncomputable def remyProcessLaw : Measure ((n : ℕ) → Marchal.State (n + 1)) :=
  Kernel.trajMeasure (X := fun n : ℕ => Marchal.State (n + 1))
    (Measure.dirac Marchal.startState) remyStepKernel

/-- The Rémy trajectory law is a probability measure. -/
scoped instance remyProcessLaw_isProbability : IsProbabilityMeasure remyProcessLaw := by
  unfold remyProcessLaw
  infer_instance

/-- The first `k + 1` coordinates of a Rémy trajectory, in the finite history space. -/
def remyHistory (k : ℕ) (ω : (n : ℕ) → Marchal.State (n + 1)) :
    (i : Fin (k + 1)) → Marchal.State ((i : ℕ) + 1) :=
  fun i => ω (i : ℕ)

/-- Finite Rémy-history projection is measurable. -/
theorem measurable_remyHistory (k : ℕ) : Measurable (remyHistory k) := by
  change Measurable (finHistory _ k)
  exact measurable_finHistory k

/-- Projection of the infinite Rémy process recovers the joint finite-history law. -/
theorem remyProcessLaw_map_history (k : ℕ) :
    remyProcessLaw.map (remyHistory k) = (remyHistoryLaw k).toMeasure := by
  let q : (n : ℕ) → (Π i : Finset.Iic n, Marchal.State ((i : ℕ) + 1)) →
      PMF (Marchal.State (n + 2)) :=
    fun n h => Marchal.step (α := 2) one_lt_two le_rfl n (h ⟨n, by simp⟩)
  have hkernel : qKernel (X := fun n : ℕ => Marchal.State (n + 1)) q = remyStepKernel := by
    rfl
  induction k with
  | zero =>
    rw [remyProcessLaw]
    simp only [← hkernel]
    rw [show remyHistory 0 = finHistory (fun n : ℕ => Marchal.State (n + 1)) 0 from rfl,
      map_finHistory_zero, Measure.map_dirac' (measurable_of_countable _)]
    rw [remyHistoryLaw, PMF.toMeasure_pure]
    rfl
  | succ k ih =>
    rw [remyProcessLaw] at ih ⊢
    simp only [← hkernel] at ih ⊢
    rw [show remyHistory k = finHistory (fun n : ℕ => Marchal.State (n + 1)) k from rfl]
      at ih
    rw [show remyHistory (k + 1) =
      finHistory (fun n : ℕ => Marchal.State (n + 1)) (k + 1) from rfl]
    rw [map_finHistory_succ, ih, remyHistoryLaw, ← bind_pmf_toMeasure]
    congr 1
    funext h
    change Measure.map (Fin.snoc
      (α := fun i : Fin (k + 2) => Marchal.State ((i : ℕ) + 1)) h)
      (Marchal.step (α := 2) one_lt_two le_rfl k (h (Fin.last k))).toMeasure = _
    rw [PMF.toMeasure_map _ _ (measurable_of_countable _)]

/-- The sequence of planted looptrees observed as simplified graph isomorphism classes. -/
noncomputable def plantedLoopSequence (ω : ℕ → PlaneTree) (n : ℕ) : GraphIsoClass :=
  plantedLoopClass (ω n)

/-- The planted-looptree observation of a trajectory is measurable. -/
theorem measurable_plantedLoopSequence : Measurable plantedLoopSequence := by
  rw [measurable_pi_iff]
  intro n
  exact (measurable_of_countable (fun t : PlaneTree => plantedLoopClass t)).comp
    (measurable_pi_apply n)

/-- The sequence of glued Rémy trees observed as simplified graph isomorphism classes. -/
noncomputable def remyGluSequence (ω : (n : ℕ) → Marchal.State (n + 1)) (n : ℕ) :
    GraphIsoClass :=
  remyGluClass (ω n)

/-- The glued-Rémy observation of a trajectory is measurable. -/
theorem measurable_remyGluSequence : Measurable remyGluSequence := by
  rw [measurable_pi_iff]
  intro n
  exact (measurable_of_countable
    (fun t : Marchal.State (n + 1) => remyGluClass t)).comp (measurable_pi_apply n)

/-- Projection of either observed sequence to a finite horizon is a finite graph-class history. -/
def graphClassHistory (k : ℕ) (ω : ℕ → GraphIsoClass) : Fin (k + 1) → GraphIsoClass :=
  fun i => ω (i : ℕ)

/-- Finite graph-class history projection is measurable. -/
theorem measurable_graphClassHistory (k : ℕ) : Measurable (graphClassHistory k) := by
  change Measurable (finHistory _ k)
  exact measurable_finHistory k

/-- The observed plane prefix law is the pushforward of the plane history law. -/
theorem planeProcessLaw_map_observedHistory (k : ℕ) :
    (planeProcessLaw.map plantedLoopSequence).map (graphClassHistory k) =
      ((planeHistoryLaw k).map (fun h i => plantedLoopClass (h i))).toMeasure := by
  calc
    (planeProcessLaw.map plantedLoopSequence).map (graphClassHistory k) =
        planeProcessLaw.map (graphClassHistory k ∘ plantedLoopSequence) :=
      Measure.map_map (measurable_graphClassHistory k) measurable_plantedLoopSequence
    _ = planeProcessLaw.map
        ((fun h i => plantedLoopClass (h i)) ∘ planeHistory k) := by
      rfl
    _ = (planeProcessLaw.map (planeHistory k)).map
        (fun h i => plantedLoopClass (h i)) :=
      (Measure.map_map (measurable_of_countable _) (measurable_planeHistory k)).symm
    _ = ((planeHistoryLaw k).toMeasure).map (fun h i => plantedLoopClass (h i)) := by
      rw [planeProcessLaw_map_history]
    _ = ((planeHistoryLaw k).map (fun h i => plantedLoopClass (h i))).toMeasure :=
      PMF.toMeasure_map _ _ (measurable_of_countable _)

/-- The observed Rémy prefix law is the pushforward of the Rémy history law. -/
theorem remyProcessLaw_map_observedHistory (k : ℕ) :
    (remyProcessLaw.map remyGluSequence).map (graphClassHistory k) =
      ((remyHistoryLaw k).map (fun h i => remyGluClass (h i))).toMeasure := by
  calc
    (remyProcessLaw.map remyGluSequence).map (graphClassHistory k) =
        remyProcessLaw.map (graphClassHistory k ∘ remyGluSequence) :=
      Measure.map_map (measurable_graphClassHistory k) measurable_remyGluSequence
    _ = remyProcessLaw.map ((fun h i => remyGluClass (h i)) ∘ remyHistory k) := by
      rfl
    _ = (remyProcessLaw.map (remyHistory k)).map (fun h i => remyGluClass (h i)) :=
      (Measure.map_map (measurable_of_countable _) (measurable_remyHistory k)).symm
    _ = ((remyHistoryLaw k).toMeasure).map (fun h i => remyGluClass (h i)) := by
      rw [remyProcessLaw_map_history]
    _ = ((remyHistoryLaw k).map (fun h i => remyGluClass (h i))).toMeasure :=
      PMF.toMeasure_map _ _ (measurable_of_countable _)

/-- The two observed-prefix bridges and `loopGlu_historyLaw_eq k` prove this cylinder equality,
which is used for product-measure uniqueness. -/
theorem loopGlu_observedHistoryLaw_eq (k : ℕ) :
    (planeProcessLaw.map plantedLoopSequence).map (graphClassHistory k) =
      (remyProcessLaw.map remyGluSequence).map (graphClassHistory k) := by
  rw [planeProcessLaw_map_observedHistory, remyProcessLaw_map_observedHistory,
    loopGlu_historyLaw_eq]

/-- Proposition `prop:coupling` in [CurienDuquesneKortchemskiManolescu2015], at the level of
whole sequence laws: the planted looptrees of the plane LPAM and the glued Rémy trees have the same
distribution as simplified graphs up to isomorphism. Equality on the product sigma-algebra is
obtained from the observed-prefix bridges and finite-cylinder uniqueness; no pathwise coupling is
claimed. -/
theorem loopGlu_processLaw_eq :
    planeProcessLaw.map plantedLoopSequence = remyProcessLaw.map remyGluSequence := by
  apply ext_of_generate_finite (measurableCylinders (fun _ : ℕ => GraphIsoClass))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro s hs
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
    let k := I.sup id
    let J := Finset.Iic k
    have hIJ : I ⊆ J := by
      intro i hi
      exact Finset.mem_Iic.mpr (Finset.le_sup (f := id) hi)
    let T : Set ((i : J) → GraphIsoClass) :=
      Finset.restrict₂ (π := fun _ : ℕ => GraphIsoClass) hIJ ⁻¹' S
    have hT : MeasurableSet T := by
      apply hS.preimage
      rw [measurable_pi_iff]
      exact fun _ => measurable_pi_apply _
    let U : Set ((i : Fin (k + 1)) → GraphIsoClass) :=
      (historyEquiv (fun _ : ℕ => GraphIsoClass) k).symm ⁻¹' T
    have hU : MeasurableSet U := by
      apply hT.preimage
      exact measurable_historyEquiv_symm k
    have hcyl : MeasureTheory.cylinder (α := fun _ : ℕ => GraphIsoClass) I S =
        MeasureTheory.cylinder (α := fun _ : ℕ => GraphIsoClass) J T := by
      rfl
    rw [hcyl]
    calc
      (planeProcessLaw.map plantedLoopSequence)
        (MeasureTheory.cylinder (α := fun _ : ℕ => GraphIsoClass) J T) =
          ((planeProcessLaw.map plantedLoopSequence).map (graphClassHistory k)) U := by
        rw [Measure.map_apply (measurable_graphClassHistory k) hU]
        rfl
      _ = ((remyProcessLaw.map remyGluSequence).map (graphClassHistory k)) U := by
        rw [loopGlu_observedHistoryLaw_eq]
      _ = (remyProcessLaw.map remyGluSequence)
        (MeasureTheory.cylinder (α := fun _ : ℕ => GraphIsoClass) J T) := by
        rw [Measure.map_apply (measurable_graphClassHistory k) hU]
        rfl
  · simp

end BGW.RandomGrowth
