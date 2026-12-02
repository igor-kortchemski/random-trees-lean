/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.CayleyPairDistance
public import BGW.Tree.VertexGraphTree
public import BGW.LocallyFinite.NongenericHeight
public import Mathlib.Probability.Distributions.Poisson.Basic
import BGW.Combinatorics.PoissonCayleyAuxBorel

/-!
# Labelled plane trees

This module constructs labelled plane trees, forgets their child order, and defines the fixed-root
and randomized-root Cayley laws obtained from a size-conditioned Poisson plane tree.
-/

@[expose] public section

namespace BGW.Combinatorics.PoissonCayley

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology
open BGW.PlaneTree
open BGW.Combinatorics.CayleyPairDistance
open scoped BGW.Combinatorics.CayleyPairDistance

noncomputable section

/-- Discrete measurable structure on finite plane trees. -/
local instance : MeasurableSpace PlaneTree := ⊤
/-- Singleton measurability for finite plane trees. -/
local instance : MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩

/-- A plane tree of size `n` with a bijective vertex labelling fixing the root at `0`.
The other labels are uniformly distributed by `planeLabellingKernel`. The carrier is empty at
zero. -/
abbrev LabelledPlaneTree (n : ℕ) :=
  Σ t : {t : PlaneTree // t.size = n},
    {L : t.1.Vertex ≃ Fin n //
      L (BGW.ContinuumTrees.FiniteTree.root t.1) = ⟨0, by rw [←t.2]; exact t.1.size_pos⟩}

/-- Discrete measurable structure on labelled plane trees. -/
local instance (n : ℕ) : MeasurableSpace (LabelledPlaneTree n) := ⊤
/-- Singleton measurability for labelled plane trees. -/
local instance (n : ℕ) : MeasurableSingletonClass (LabelledPlaneTree n) := ⟨fun _ => trivial⟩

/-- Forget child order and transport the parent-child graph by a root-fixed labelling. -/
noncomputable def forgetPlaneOrder {n : ℕ} (x : LabelledPlaneTree n) : LabelledTree n :=
  ⟨x.1.1.vertexGraph.comap x.2.1.symm,
    (SimpleGraph.Iso.comap x.2.1.symm _).isTree_iff.mpr (PlaneTree.vertexGraph_isTree _)⟩

/-- Adjacency after forgetting order is transported adjacency under the inverse labelling. -/
theorem forgetPlaneOrder_adj {n : ℕ} (x : LabelledPlaneTree n) (i j : Fin n) :
    (forgetPlaneOrder x).1.Adj i j ↔
      x.1.1.vertexGraph.Adj (x.2.1.symm i) (x.2.1.symm j) := by
  rfl

open scoped Classical in
/-- Uniform choices of a root-fixed bijective labelling, mapped into `LabelledPlaneTree n`.
This private helper is zero when the plane tree does not have the requested size and has unit
mass on a matching nonempty labelling fibre. Its discrete domain and codomain make the later
`Measure.bind` safe without a measurable-kernel assumption. -/
private noncomputable def planeLabellingKernel (n : ℕ) (t : PlaneTree) :
    Measure (LabelledPlaneTree n) :=
  letI : MeasurableSpace (t.Vertex ≃ Fin n) := ⊤
  if h : t.size = n then
    (Measure.uniformOfFinset Finset.univ).map
      (fun L : {L : t.Vertex ≃ Fin n //
        L (BGW.ContinuumTrees.FiniteTree.root t) = ⟨0, by rw [←h]; exact t.size_pos⟩} =>
        (⟨⟨t, h⟩, L⟩ : LabelledPlaneTree n))
  else 0

open scoped Classical in
/-- A size witness together with an arbitrary bijective vertex labelling. -/
private abbrev RandomRootLabelledPlaneTree (n : ℕ) :=
  Σ t : {t : PlaneTree // t.size = n}, t.1.Vertex ≃ Fin n

/-- Discrete measurable structure on plane trees with arbitrary bijective labellings. -/
local instance (n : ℕ) :
    MeasurableSpace (Σ t : {t : PlaneTree // t.size = n}, t.1.Vertex ≃ Fin n) := ⊤
/-- Singleton measurability for plane trees with arbitrary labellings. -/
local instance (n : ℕ) :
    MeasurableSingletonClass (Σ t : {t : PlaneTree // t.size = n}, t.1.Vertex ≃ Fin n) :=
  ⟨fun _ => trivial⟩

open scoped Classical in
/-- Forget order for an arbitrary labelling without fixing the root label. -/
private noncomputable def forgetPlaneOrderRandomRoot {n : ℕ}
    (x : RandomRootLabelledPlaneTree n) : LabelledTree n :=
  ⟨x.1.1.vertexGraph.comap x.2.symm,
    (SimpleGraph.Iso.comap x.2.symm _).isTree_iff.mpr (PlaneTree.vertexGraph_isTree _)⟩

open scoped Classical in
/-- Uniform choices of an arbitrary bijective labelling, with no root-label constraint.
This private helper is zero off the requested size fibre. -/
private noncomputable def randomRootPlaneLabellingKernel (n : ℕ) (t : PlaneTree) :
    Measure (RandomRootLabelledPlaneTree n) :=
  letI : MeasurableSpace (t.Vertex ≃ Fin n) := ⊤
  if h : t.size = n then
    (Measure.uniformOfFinset Finset.univ).map
      (fun L : t.Vertex ≃ Fin n => (⟨⟨t, h⟩, L⟩ : RandomRootLabelledPlaneTree n))
  else 0

/-- Uniformly label the nonroot vertices of the positive-size-conditioned Poisson(1) plane tree,
keeping the root at `0`. This private intermediate bind is zero at `n = 0`; the discrete domain
σ-algebra makes `Measure.bind` well defined. Source: ALEA217 lines 1003--1007 and van der
Hofstad, Volume I, Theorem 3.17, second proof. -/
private noncomputable def labelledPlaneTreeLaw (n : ℕ) : Measure (LabelledPlaneTree n) :=
  (LocallyFinite.sizeConditionedPlaneTreeLaw (poissonMeasure 1) n).bind
    (planeLabellingKernel n)

/-- The Cayley law obtained by forgetting child order after root-fixed uniform labelling. It is
zero at `n = 0`; at positive size the plane-tree root retains fixed label `0`. -/
@[no_expose]
noncomputable def conditionedPoissonCayleyLaw (n : ℕ) : Measure (LabelledTree n) :=
  (labelledPlaneTreeLaw n).map forgetPlaneOrder


/-- The intermediate randomized-root Poisson plane-tree law; its discrete domain makes the bind
safe, and it is zero at `n = 0`. -/
private noncomputable def labelledPlaneTreeLawRandomRoot (n : ℕ) :
    Measure (RandomRootLabelledPlaneTree n) :=
  (LocallyFinite.sizeConditionedPlaneTreeLaw (poissonMeasure 1) n).bind
    (randomRootPlaneLabellingKernel n)

/-- The Cayley tree and root label obtained from arbitrary uniform vertex labelling of a
size-conditioned Poisson(1) plane tree. This is zero at `n = 0`. -/
@[no_expose]
noncomputable def conditionedPoissonRootedCayleyLaw (n : ℕ) :
    Measure (LabelledTree n × Fin n) :=
  (labelledPlaneTreeLawRandomRoot n).map (fun x =>
    (forgetPlaneOrderRandomRoot x, x.2 (BGW.ContinuumTrees.FiniteTree.root x.1.1)))

/-! ### Atoms of the labelled Poisson laws -/

open BGW.Combinatorics.PoissonCayleyAux

/-- A uniform law pushed forward by an injective map gives mass `1 / #α` to each image point. -/
private theorem map_uniform_self {α β : Type*} {_ : MeasurableSpace α} [MeasurableSpace β]
    [MeasurableSingletonClass β] {_ : Fintype α} (hα : ∀ s : Set α, MeasurableSet s)
    (g : α → β) (hg : Function.Injective g) (a : α) :
    ((Measure.uniformOfFinset (Finset.univ : Finset α)).map g) {g a} =
      (Fintype.card α : ℝ≥0∞)⁻¹ := by
  have : MeasurableSingletonClass α := ⟨fun _ => hα _⟩
  rw [Measure.map_apply (fun s _ => hα _) (measurableSet_singleton _),
    show g ⁻¹' {g a} = {a} from by ext b; simp [hg.eq_iff],
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a), Finset.card_univ]

/-- A pushforward gives no mass to a point outside the range. -/
private theorem map_uniform_notMem {α β : Type*} {_ : MeasurableSpace α} [MeasurableSpace β]
    [MeasurableSingletonClass β] {_ : Fintype α} (hα : ∀ s : Set α, MeasurableSet s)
    (g : α → β) (b : β) (hb : ∀ a, g a ≠ b) :
    ((Measure.uniformOfFinset (Finset.univ : Finset α)).map g) {b} = 0 := by
  rw [Measure.map_apply (fun s _ => hα _) (measurableSet_singleton _),
    show g ⁻¹' {b} = ∅ from by ext a; simp [hb a], measure_empty]

/-- Bijections fixing the image of one point are a `1 / n` share of all bijections. -/
private theorem card_rootFixed_mul {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (hV : Fintype.card V = n) (v0 : V) (b : Fin n) :
    Fintype.card {L : V ≃ Fin n // L v0 = b} * n = n.factorial := by
  classical
  have hb : ∀ b', Fintype.card {L : V ≃ Fin n // L v0 = b'} =
      Fintype.card {L : V ≃ Fin n // L v0 = b} := fun b' =>
    Fintype.card_congr
      { toFun := fun L => ⟨L.1.trans (Equiv.swap b' b), by simp [L.2]⟩
        invFun := fun L => ⟨L.1.trans (Equiv.swap b' b), by simp [L.2]⟩
        left_inv := fun L => Subtype.ext (Equiv.ext fun v => by simp)
        right_inv := fun L => Subtype.ext (Equiv.ext fun v => by simp) }
  have htot : Fintype.card (V ≃ Fin n) =
      ∑ b', Fintype.card {L : V ≃ Fin n // L v0 = b'} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv _).symm
  rw [Fintype.card_equiv (Fintype.equivFinOfCardEq hV), hV] at htot
  simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
  rw [htot, mul_comm]

/-- The bind of the size-conditioned Poisson law, evaluated on a measurable set. -/
private theorem bind_apply_sizeConditioned {X : Type*} [MeasurableSpace X] (n : ℕ)
    (κ : PlaneTree → Measure X) {A : Set X} (hA : MeasurableSet A) :
    ((LocallyFinite.sizeConditionedPlaneTreeLaw (poissonMeasure 1) n).bind κ) A =
      ∑ t : {t : PlaneTree // t.size = n},
        ((LocallyFinite.bienaymeLaw (poissonMeasure 1))[|LocallyFinite.sizeEvent n])
          {t.1.toLocallyFinite} * κ t.1 A := by
  rw [Measure.bind_apply hA measurable_from_top.aemeasurable,
    LocallyFinite.sizeConditionedPlaneTreeLaw, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- The total inverse-factorial weight of the plane trees of size `n` is positive. -/
private theorem totalWt_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < ∑ s : {t : PlaneTree // t.size = n}, wt s.1 := by
  have hS := sum_wt_size_mul n hn
  have h0 : 0 ≤ ∑ s : {t : PlaneTree // t.size = n}, wt s.1 :=
    Finset.sum_nonneg fun s _ => wt_nonneg s.1
  refine lt_of_le_of_ne h0 fun h => ?_
  rw [← h, zero_mul] at hS
  exact (pow_pos (by exact_mod_cast hn : (0 : ℝ) < n) (n - 1)).ne' hS.symm

/-- The conditioned Poisson mass of a plane tree of size `n`. -/
private theorem cond_singleton {n : ℕ} (hn : 1 ≤ n) (t : {t : PlaneTree // t.size = n}) :
    ((LocallyFinite.bienaymeLaw (poissonMeasure 1))[|LocallyFinite.sizeEvent n])
      {t.1.toLocallyFinite} =
      ENNReal.ofReal (wt t.1 / ∑ s : {t : PlaneTree // t.size = n}, wt s.1) := by
  have hSpos := totalWt_pos hn
  have hS0 := hSpos.ne'
  rw [cond_apply (LocallyFinite.measurableSet_sizeEvent n),
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr
      ((LocallyFinite.toLocallyFinite_mem_sizeEvent_iff t.1 n).mpr t.2)),
    LocallyFinite.bienaymeLaw_toLocallyFinite, weight_poisson, poisson_sizeEvent, t.2,
    ← ENNReal.ofReal_inv_of_pos (mul_pos (by positivity) hSpos),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

open Classical in
private theorem randomRootKernel_apply {n : ℕ} (x : RandomRootLabelledPlaneTree n)
    (t : {t : PlaneTree // t.size = n}) :
    randomRootPlaneLabellingKernel n t.1 {x} =
      if t = x.1 then (n.factorial : ℝ≥0∞)⁻¹ else 0 := by
  obtain ⟨t, ht⟩ := t
  obtain ⟨⟨s, hs⟩, L⟩ := x
  simp only [randomRootPlaneLabellingKernel]
  rw [dite_eq_left ht]
  split_ifs with h
  · obtain rfl : t = s := congrArg Subtype.val h
    rw [map_uniform_self (fun _ => MeasurableSpace.measurableSet_top)
      (fun L : t.Vertex ≃ Fin n => (⟨⟨t, ht⟩, L⟩ : RandomRootLabelledPlaneTree n))
      (fun a b hab => eq_of_heq (Sigma.mk.inj hab).2) L,
      Fintype.card_equiv (Fintype.equivFinOfCardEq
        ((BGW.ContinuumTrees.FiniteTree.card_vertex t).trans ht)),
      BGW.ContinuumTrees.FiniteTree.card_vertex, ht]
  · refine map_uniform_notMem (fun _ => MeasurableSpace.measurableSet_top) _ _ fun L hL => h ?_
    exact Subtype.ext (congrArg (fun z : RandomRootLabelledPlaneTree n => z.1.1) hL)

open Classical in
private theorem planeKernel_apply {n : ℕ} (hn : 1 ≤ n) (x : LabelledPlaneTree n)
    (t : {t : PlaneTree // t.size = n}) :
    planeLabellingKernel n t.1 {x} =
      if t = x.1 then ((n - 1).factorial : ℝ≥0∞)⁻¹ else 0 := by
  obtain ⟨t, ht⟩ := t
  obtain ⟨⟨s, hs⟩, L, hL⟩ := x
  simp only [planeLabellingKernel]
  rw [dite_eq_left ht]
  have hα : ∀ A : Set {L : t.Vertex ≃ Fin n //
      L (BGW.ContinuumTrees.FiniteTree.root t) = ⟨0, by rw [← ht]; exact t.size_pos⟩},
      @MeasurableSet _ (@Subtype.instMeasurableSpace _ _ ⊤) A :=
    fun A => ⟨Subtype.val '' A, trivial, Set.preimage_image_eq _ Subtype.val_injective⟩
  split_ifs with h
  · obtain rfl : t = s := congrArg Subtype.val h
    rw [map_uniform_self hα (fun L' : {L : t.Vertex ≃ Fin n //
        L (BGW.ContinuumTrees.FiniteTree.root t) = ⟨0, by rw [← ht]; exact t.size_pos⟩} =>
        (⟨⟨t, ht⟩, L'⟩ : LabelledPlaneTree n))
      (fun a b hab => eq_of_heq (Sigma.mk.inj hab).2) ⟨L, hL⟩]
    have hc := card_rootFixed_mul ((BGW.ContinuumTrees.FiniteTree.card_vertex t).trans ht)
      (BGW.ContinuumTrees.FiniteTree.root t) ⟨0, by rw [← ht]; exact t.size_pos⟩
    have hf : (n - 1).factorial * n = n.factorial := by
      rw [mul_comm, Nat.mul_factorial_pred (by omega)]
    congr 2
    exact Nat.eq_of_mul_eq_mul_right (by omega) (hc.trans hf.symm)
  · refine map_uniform_notMem hα _ _ fun L hL => h ?_
    exact Subtype.ext (congrArg (fun z : LabelledPlaneTree n => z.1.1) hL)

private theorem labelledPlaneTreeLawRandomRoot_singleton {n : ℕ} (hn : 1 ≤ n)
    (x : RandomRootLabelledPlaneTree n) :
    labelledPlaneTreeLawRandomRoot n {x} =
      ENNReal.ofReal (wt x.1.1 / ∑ s : {t : PlaneTree // t.size = n}, wt s.1) *
        (n.factorial : ℝ≥0∞)⁻¹ := by
  rw [labelledPlaneTreeLawRandomRoot, bind_apply_sizeConditioned n _ (measurableSet_singleton x),
    Finset.sum_eq_single x.1
      (fun t _ ht => by rw [randomRootKernel_apply, ite_eq_right ht, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h),
    randomRootKernel_apply, ite_eq_left rfl, cond_singleton hn]

private theorem labelledPlaneTreeLaw_singleton {n : ℕ} (hn : 1 ≤ n) (x : LabelledPlaneTree n) :
    labelledPlaneTreeLaw n {x} =
      ENNReal.ofReal (wt x.1.1 / ∑ s : {t : PlaneTree // t.size = n}, wt s.1) *
        ((n - 1).factorial : ℝ≥0∞)⁻¹ := by
  rw [labelledPlaneTreeLaw, bind_apply_sizeConditioned n _ (measurableSet_singleton x),
    Finset.sum_eq_single x.1
      (fun t _ ht => by rw [planeKernel_apply hn, ite_eq_right ht, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h),
    planeKernel_apply hn, ite_eq_left rfl, cond_singleton hn]

/-- Collapse a normalized mass `ofReal (1 / S) / a` to `1 / b` when `S * a = b`. -/
private theorem ofReal_one_div_mul_inv {a b : ℕ} {S : ℝ} (hS : 0 < S) (ha : 0 < a)
    (hab : S * a = b) : ENNReal.ofReal (1 / S) * (a : ℝ≥0∞)⁻¹ = (b : ℝ≥0∞)⁻¹ := by
  have hb : (0 : ℝ) < b := hab ▸ mul_pos hS (by exact_mod_cast ha)
  rw [← ENNReal.ofReal_natCast a, ← ENNReal.ofReal_inv_of_pos (by exact_mod_cast ha),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast b,
    ← ENNReal.ofReal_inv_of_pos hb, ← hab]
  congr 1
  field_simp

private theorem natCast_pow_pred {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (n - 1) = ((n ^ (n - 2) * n : ℕ) : ℝ) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    simp
  · rw [show n - 1 = n - 2 + 1 by omega, pow_succ]
    push_cast
    ring

/-- Uniformly labelling a size-conditioned Poisson(1) plane tree and forgetting child order gives
the uniform Cayley tree, with the root fixed at label `0`. Both sides are zero at `n = 0`.
Source: ALEA217 lines 1003--1007. -/
theorem conditionedPoissonCayleyLaw_eq_uniform {n : ℕ} :
    conditionedPoissonCayleyLaw n = uniformCayleyLaw n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (LabelledTree 0) := ⟨fun T => T.2.connected.nonempty.elim Fin.elim0⟩
    rw [Measure.eq_zero_of_isEmpty (conditionedPoissonCayleyLaw 0),
      Measure.eq_zero_of_isEmpty (uniformCayleyLaw 0)]
  apply Measure.ext_of_singleton
  intro T
  have hU : uniformCayleyLaw n {T} = ((n ^ (n - 2) : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [uniformCayleyLaw, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    congr 2
    convert card_labelledTree hn
  let y : LabelledTree n × Fin n := (T, ⟨0, hn⟩)
  have hsum : ∑ x ∈ Finset.univ.filter (fun x : LabelledPlaneTree n => forgetPlaneOrder x = T),
      wt x.1.1 = 1 := by
    rw [← fibre_sum_eq_one hn y]
    refine Finset.sum_bij' (fun x _ => (⟨x.1, x.2.1⟩ : RLPT n))
      (fun x hx => (⟨x.1, x.2, by
        have h := (Finset.mem_filter.mp hx).2
        exact congrArg Prod.snd h⟩ : LabelledPlaneTree n)) ?_ ?_ (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl)
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact Prod.ext (Subtype.ext (congrArg Subtype.val h)) x.2.2
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Subtype.ext (congrArg (fun z : LabelledTree n × Fin n => z.1.1) h)⟩
  have hpre : forgetPlaneOrder ⁻¹' {T} =
      ↑(Finset.univ.filter (fun x : LabelledPlaneTree n => forgetPlaneOrder x = T)) := by
    ext x
    simp
  have hS := sum_wt_size_mul n hn
  have hf : (n.factorial : ℝ) = n * (n - 1).factorial := by
    rw [← Nat.mul_factorial_pred (by omega : n ≠ 0), Nat.cast_mul]
  rw [hU, conditionedPoissonCayleyLaw, Measure.map_apply measurable_from_top
    (measurableSet_singleton T), hpre, ← sum_measure_singleton,
    Finset.sum_congr rfl fun x _ => labelledPlaneTreeLaw_singleton hn x, ← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg (wt_nonneg _)
      (totalWt_pos hn).le), ← Finset.sum_div, hsum]
  refine ofReal_one_div_mul_inv (totalWt_pos hn) (Nat.factorial_pos _) ?_
  apply mul_left_cancel₀ (by exact_mod_cast (by omega : n ≠ 0) : (n : ℝ) ≠ 0)
  rw [show (n : ℝ) * ((∑ s : {t : PlaneTree // t.size = n}, wt s.1) * (n - 1).factorial) =
    (∑ s : {t : PlaneTree // t.size = n}, wt s.1) * n.factorial by rw [hf]; ring, hS,
    natCast_pow_pred hn]
  push_cast
  ring

open Set BGW.ContinuumTrees.FiniteTree in
/-- A relabelling-invariant measure-valued observable under the uniform Cayley law can be
mixed directly over the size-conditioned Poisson plane-tree law. -/
theorem cayleyObservables_eq_mixture {Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (G : LabelledTree n → Measure Y) (F : PlaneTree → Measure Y)
    (hGF : ∀ x : LabelledPlaneTree n, G (forgetPlaneOrder x) = F x.1.1) :
    (uniformCayleyLaw n).bind G =
      (LocallyFinite.sizeConditionedPlaneTreeLaw (poissonMeasure 1) n).bind F := by
  classical
  have hG : Measurable G := measurable_of_countable _
  have hK : Measurable (fun x : LabelledPlaneTree n => G (forgetPlaneOrder x)) :=
    hG.comp measurable_from_top
  rw [← conditionedPoissonCayleyLaw_eq_uniform, conditionedPoissonCayleyLaw,
    Measure.bind_map measurable_from_top.aemeasurable hG.aemeasurable, labelledPlaneTreeLaw,
    Measure.bind_bind measurable_from_top.aemeasurable
      hK.aemeasurable]
  ext1 A hA
  rw [bind_apply_sizeConditioned n _ hA, bind_apply_sizeConditioned n _ hA]
  refine Finset.sum_congr rfl fun t _ => congrArg (_ * ·) ?_
  rw [Measure.bind_apply hA hK.aemeasurable]
  have hα : ∀ B : Set {L : t.1.Vertex ≃ Fin n //
      L (BGW.ContinuumTrees.FiniteTree.root t.1) = ⟨0, by rw [← t.2]; exact t.1.size_pos⟩},
      @MeasurableSet _ (@Subtype.instMeasurableSpace _ _ ⊤) B :=
    fun B => ⟨Subtype.val '' B, trivial, Set.preimage_image_eq _ Subtype.val_injective⟩
  have h0 : 0 < n := t.2 ▸ t.1.size_pos
  have hc := card_rootFixed_mul ((BGW.ContinuumTrees.FiniteTree.card_vertex t.1).trans t.2)
    (BGW.ContinuumTrees.FiniteTree.root t.1) ⟨0, h0⟩
  have hne : Fintype.card {L : t.1.Vertex ≃ Fin n //
      L (BGW.ContinuumTrees.FiniteTree.root t.1) = ⟨0, h0⟩} ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hc
    exact (Nat.factorial_pos n).ne' hc.symm
  simp only [planeLabellingKernel, dite_eq_left t.2]
  let : MeasurableSpace (t.1.Vertex ≃ Fin n) := ⊤
  have hKA : Measurable (fun x : LabelledPlaneTree n => G (forgetPlaneOrder x) A) :=
    (Measure.measurable_coe hA).comp hK
  let I (L : {L : t.1.Vertex ≃ Fin n // L (root t.1) = ⟨0, h0⟩}) : LabelledPlaneTree n :=
    ⟨t, L⟩
  have hI : Measurable I := fun B _ => hα (I ⁻¹' B)
  rw [lintegral_map hKA hI]
  simp only [I, hGF, lintegral_const]
  rw [show (Measure.uniformOfFinset Finset.univ :
      @Measure {L : t.1.Vertex ≃ Fin n //
        L (root t.1) = ⟨0, h0⟩} (@Subtype.instMeasurableSpace _ _ ⊤)) univ = 1 by
    rw [Measure.uniformOfFinset_apply]
    simp only [mem_univ, Finset.filter_true, Finset.card_univ]
    exact ENNReal.div_self (by exact_mod_cast hne) (ENNReal.natCast_ne_top _), mul_one]

/-- The randomized-root Poisson labelling gives the uniform Cayley tree with independent uniform
root, with the root label independent of the tree. -/
theorem conditionedPoissonRootedCayleyLaw_eq_uniformRooted (n : ℕ) :
    conditionedPoissonRootedCayleyLaw n = uniformRootedCayleyLaw n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (LabelledTree 0 × Fin 0) := ⟨fun y => Fin.elim0 y.2⟩
    rw [Measure.eq_zero_of_isEmpty (conditionedPoissonRootedCayleyLaw 0),
      Measure.eq_zero_of_isEmpty (uniformRootedCayleyLaw 0)]
  apply Measure.ext_of_singleton
  intro y
  have hU : uniformRootedCayleyLaw n {y} = ((n ^ (n - 2) * n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [uniformRootedCayleyLaw,
      Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    congr 3
    convert card_labelledTree hn
  have hpre : (fun x : RandomRootLabelledPlaneTree n =>
      (forgetPlaneOrderRandomRoot x, x.2 (BGW.ContinuumTrees.FiniteTree.root x.1.1))) ⁻¹' {y} =
      ↑(Finset.univ.filter (fun x : RLPT n => fibreMap x = y)) := by
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  rw [hU, conditionedPoissonRootedCayleyLaw, Measure.map_apply measurable_from_top
    (measurableSet_singleton y), hpre, ← sum_measure_singleton,
    Finset.sum_congr rfl fun x _ => labelledPlaneTreeLawRandomRoot_singleton hn x,
    ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg (wt_nonneg _)
      (totalWt_pos hn).le), ← Finset.sum_div, fibre_sum_eq_one hn y]
  refine ofReal_one_div_mul_inv (totalWt_pos hn) (Nat.factorial_pos _) ?_
  rw [sum_wt_size_mul n hn, natCast_pow_pred hn]

end
end BGW.Combinatorics.PoissonCayley
