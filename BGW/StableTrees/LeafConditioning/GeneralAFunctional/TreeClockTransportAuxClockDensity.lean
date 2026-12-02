/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.ClassicalLimits.Cited
import all BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAuxClockBase
public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeMoving
public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeResidue
public import BGW.StableTrees.ForestLocalLimitTail

/-!
# Moving marked-prefix densities and deterministic clocks
-/


namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux

namespace TreeKernel

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning BGW.StableTrees.Attraction
  BGW.StableTrees.LeafConditioning.Coding.Norming
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
  BGW.StableTrees.LeafConditioning.GeneralAFunctional
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
  BGW.StableTrees.LeafConditioning.GeneralAFunctional
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeMarkTail
open scoped ENNReal Topology

/-- The total-size forest-tail kernel allows arbitrary diverging reference sequences,
including sequences with repetitions. -/
theorem moving_forest_tail {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (h : StableDomain μ θ B)
    {q j r : ℕ → ℕ} (hq : Tendsto q atTop atTop) {x s : ℝ} (hx : 0 < x) (hs : 0 < s)
    (hj : Tendsto (fun k => (j k : ℝ) / B (q k)) atTop (𝓝 x))
    (hr : Tendsto (fun k => (r k : ℝ) / q k) atTop (𝓝 s)) :
    Tendsto (fun k => forestTail μ (j k) (r k)) atTop
      (𝓝 (BGW.StableTrees.sizeTailKernel θ s x)) := by
  have herr : Tendsto (fun k => forestTail μ (j k) (r k) -
      BGW.StableTrees.sizeTailKernel θ ((r k : ℝ) / q k) ((j k : ℝ) / B (q k))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hbnd := forestTailLimit_uniform h (half_pos hs) (by linarith : s / 2 ≤ s + 1)
      (half_pos hx) (by linarith : x / 2 ≤ x + 1) (half_pos hε)
    have hp := h.isRealStableAttracted.pos
    filter_upwards [hq.eventually hbnd, hq.eventually hp, hq.eventually_ge_atTop 1,
      hj.eventually (eventually_gt_nhds (half_lt_self hx)),
      hj.eventually (eventually_lt_nhds (show x < x + 1 by linarith)),
      hr.eventually (eventually_gt_nhds (half_lt_self hs)),
      hr.eventually (eventually_lt_nhds (show s < s + 1 by linarith))]
      with k hk hBk hqk hjlo hjhi hrlo hrhi
    have hqpos : (0 : ℝ) < q k := by exact_mod_cast hqk
    rw [Real.dist_eq, sub_zero]
    exact (hk (r k) (j k) ((lt_div_iff₀ hqpos).mp hrlo).le
      ((div_lt_iff₀ hqpos).mp hrhi).le hjlo.le hjhi.le).trans_lt (half_lt_self hε)
  have hdom : IsOpen {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have hcont := (BGW.StableTrees.continuousOn_sizeTailKernel h.alpha_mem).continuousAt
    (hdom.mem_nhds (show (s, x) ∈ {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} from ⟨hs, hx⟩))
  have ht := herr.add (hcont.tendsto.comp (hr.prodMk_nhds hj))
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using ht

/-- Subtracting a moving revealed-mark count respects the remaining-time ratio. -/
theorem remaining_count_ratio {q k : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    {b : ℝ} (hb : b < 1) (hk : Tendsto (fun i => (k i : ℝ) / q i) atTop (𝓝 b)) :
    Tendsto (fun i => ((q i - k i : ℕ) : ℝ) / q i) atTop (𝓝 (1 - b)) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hk
  apply ht.congr'
  filter_upwards [hq.eventually_ge_atTop 1, hk.eventually (eventually_lt_nhds hb)] with i hqi hki
  have hqpos : (0 : ℝ) < q i := by exact_mod_cast hqi
  have hkle : k i ≤ q i := by
    have hh := (div_lt_iff₀ hqpos).mp hki
    simp only [one_mul] at hh
    exact_mod_cast hh.le
  rw [Nat.cast_sub hkle]
  field_simp

/-- Pure kernel density; revealing a prefix supplies its length, mark count and stack. -/
noncomputable def kernelDensity (μ : PMF ℕ) (A : Set ℕ) (n r l k j : ℕ) : ℝ :=
  forestTail μ 1 r / markedMass μ A n *
    (((Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure)
      (markedForestEvent A j (n - k))).toReal / forestTail μ j (r - l))

theorem prefixDensity_eq_kernelDensity (μ : PMF ℕ) (A : Set ℕ) (n r : ℕ)
    (a : List ℕ) (hkn : prefixMarks A a ≤ n) :
    markedPrefixDensity μ A n r a =
      kernelDensity μ A n r a.length (prefixMarks A a) (prefixStack a) := by
  unfold markedPrefixDensity prefixRemainingMass kernelDensity
  rw [ite_eq_left hkn]

/-- Convergence of the marked deterministic-prefix density on every moving test sequence.
Here `B` is a total-size stable-domain norming, and `hscale` identifies it with
the canonical marked exploration scale at the chosen deterministic size clock. -/
theorem kernelDensity_tendsto {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) (hDA : ∃ a, StableDomain μ θ a)
    {A : Set ℕ} (hA : μ.toMeasure A ≠ 0)
    {q r l k j : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hqadm : ∀ i, ZetaAAdmissible μ A (q i)) (hr : Tendsto r atTop atTop)
    (hscale : Tendsto (fun i => markScale μ A θ (q i) / B (r i)) atTop (𝓝 1))
    {b x : ℝ} (hb1 : b < 1) (hx : 0 < x)
    (hl : Tendsto (fun i => (l i : ℝ) / r i) atTop (𝓝 b))
    (hk : Tendsto (fun i => (k i : ℝ) / q i) atTop (𝓝 b))
    (hj : Tendsto (fun i => (j i : ℝ) / markScale μ A θ (q i)) atTop (𝓝 x))
    (hjpos : ∀ᶠ i in atTop, 1 ≤ j i)
    (hres : ∀ᶠ i in atTop, (arithFactor μ A : ℤ) ∣ ((q i - k i : ℕ) : ℤ) - j i) :
    Tendsto (fun i => kernelDensity μ A (q i) (r i) (l i) (k i) (j i)) atTop
      (𝓝 (gammaA θ b x)) := by
  have hs : 0 < 1 - b := sub_pos.mpr hb1
  have hu := remaining_count_ratio hq hb1 hk
  have hnum := moving_forest_limit h.critical h.nondegenerate hDA hA hq hs hu hj hjpos hres
  have hden := normalized_markedMass_tendsto h.critical h.nondegenerate hDA hq hqadm
  have htail := (treeTail_asymp h).comp hr
  have htail' : Tendsto (fun i => markScale μ A θ (q i) * forestTail μ 1 (r i)) atTop
      (𝓝 (θ * Scalar.stableDensity θ 0)) := by
    have ht := hscale.mul htail
    simp only [one_mul] at ht
    apply ht.congr'
    filter_upwards [hr.eventually h.isRealStableAttracted.pos] with i hi
    dsimp only [Function.comp_def]
    field_simp [hi.ne']
  have hjB : Tendsto (fun i => (j i : ℝ) / B (r i)) atTop (𝓝 x) := by
    have ht := hj.mul hscale
    simp only [mul_one] at ht
    apply ht.congr'
    filter_upwards [((markScale_atTop h.critical h.nondegenerate hDA hA).comp hq).eventually
      (eventually_gt_atTop 0)] with i hi
    change 0 < markScale μ A θ (q i) at hi
    field_simp [hi.ne']
  have hG := moving_forest_tail h hr hx hs hjB (remaining_count_ratio hr hb1 hl)
  have hD0 : (arithFactor μ A : ℝ) * Scalar.stableDensity θ 0 ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast (GeneralA.Arithmetic.arithFactor_pos h.critical h.nondegenerate A).ne'
    · exact (Scalar.stableDensity_zero_pos h.alpha_mem).ne'
  have hG0 : BGW.StableTrees.sizeTailKernel θ (1 - b) x ≠ 0 :=
    (BGW.StableTrees.sizeTailKernel_pos h.alpha_mem hs hx).ne'
  have ht := (htail'.div hden hD0).mul (hnum.div hG hG0)
  have hconst : (θ * Scalar.stableDensity θ 0 /
      ((arithFactor μ A : ℝ) * Scalar.stableDensity θ 0)) *
      ((arithFactor μ A : ℝ) * qKernel θ (1 - b) x /
        BGW.StableTrees.sizeTailKernel θ (1 - b) x) = gammaA θ b x := by
    rw [ClassicalLimits.Cited.gammaA_eq_qKernel_div_sizeTailKernel,
      sizeTailKernel_eq_stableTrees_sizeTailKernel]
    have he : (arithFactor μ A : ℝ) ≠ 0 := by
      exact_mod_cast (GeneralA.Arithmetic.arithFactor_pos h.critical h.nondegenerate A).ne'
    field_simp [he, (Scalar.stableDensity_zero_pos h.alpha_mem).ne']
  rw [hconst] at ht
  apply ht.congr'
  filter_upwards [hq.eventually_ne_atTop 0,
    ((markScale_atTop h.critical h.nondegenerate hDA hA).comp hq).eventually
      (eventually_gt_atTop 0)] with i hqi hi
  have hq0 : (q i : ℝ) ≠ 0 := by exact_mod_cast hqi
  change 0 < markScale μ A θ (q i) at hi
  dsimp only [Pi.div_apply, Function.comp_def, kernelDensity]
  rw [measureReal_def]
  field_simp [hq0, hi.ne']

end TreeKernel

namespace TreeClocks

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning BGW.StableTrees.Attraction
  BGW.StableTrees.LeafConditioning.Coding.Norming
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeSurvival
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
open scoped ENNReal NNReal Topology

noncomputable def explorationIndex (μ : PMF ℕ) (A : Set ℕ) (n : ℕ) : ℕ :=
  ⌊(n : ℝ) / (μ.toMeasure A).toReal⌋₊

noncomputable def prefixLength (b : ℝ≥0) (r : ℕ) : ℕ := ⌊(b : ℝ) * r⌋₊

theorem explorationIndex_atTop {μ : PMF ℕ} {A : Set ℕ} (hA : μ.toMeasure A ≠ 0) :
    Tendsto (explorationIndex μ A) atTop atTop := by
  have hp : 0 < (μ.toMeasure A).toReal := ENNReal.toReal_pos hA (measure_ne_top _ _)
  exact tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hp)

theorem explorationIndex_ratio {μ : PMF ℕ} {A : Set ℕ} (hA : μ.toMeasure A ≠ 0) :
    Tendsto (fun n => (explorationIndex μ A n : ℝ) / n) atTop
      (𝓝 (1 / (μ.toMeasure A).toReal)) :=
  exploration_index_ratio (ENNReal.toReal_pos hA (measure_ne_top _ _))

theorem prefixLength_ratio (b : ℝ≥0) :
    Tendsto (fun r : ℕ => (prefixLength b r : ℝ) / r) atTop (𝓝 (b : ℝ)) :=
  (tendsto_nat_floor_mul_div_atTop b.coe_nonneg).comp tendsto_natCast_atTop_atTop

theorem prefixLength_lt {b : ℝ≥0} (hb : b < 1) {r : ℕ} (hr : 0 < r) :
    prefixLength b r < r := by
  apply (Nat.floor_lt (mul_nonneg b.coe_nonneg (Nat.cast_nonneg r))).mpr
  exact mul_lt_of_lt_one_left (by exact_mod_cast hr) hb

theorem prefixLength_room {a b : ℝ≥0} (hab : a < b) :
    ∀ᶠ r : ℕ in atTop, ⌊(a : ℝ) * r⌋₊ + 1 ≤ prefixLength b r := by
  have hgap : 0 < (b : ℝ) - a := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1 / ((b : ℝ) - a)))] with r hr
  apply Nat.le_floor
  have hf := Nat.floor_le (mul_nonneg a.coe_nonneg (Nat.cast_nonneg r))
  have hh := (div_le_iff₀ hgap).mp hr
  push_cast
  nlinarith

theorem prefixLength_exploration_ratio {μ : PMF ℕ} {A : Set ℕ}
    (hA : μ.toMeasure A ≠ 0) (b : ℝ≥0) :
    Tendsto (fun n => (prefixLength b (explorationIndex μ A n) : ℝ) / n) atTop
      (𝓝 ((b : ℝ) / (μ.toMeasure A).toReal)) := by
  have hr := explorationIndex_atTop hA
  have ht := ((prefixLength_ratio b).comp hr).mul (explorationIndex_ratio hA)
  simp only [mul_one_div] at ht
  apply ht.congr'
  filter_upwards [hr.eventually_ne_atTop 0] with n hn
  have hnR : (explorationIndex μ A n : ℝ) ≠ 0 := by exact_mod_cast hn
  dsimp only [Function.comp_def]
  field_simp

theorem markScale_ratio_exploration {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) {A : Set ℕ} (hA : μ.toMeasure A ≠ 0) :
    Tendsto (fun n => markScale μ A θ n / B (explorationIndex μ A n)) atTop (𝓝 1) := by
  have hattr : IsStableAttracted (stepLaw μ) θ (BGW.Probability.RandomWalk.mean (stepLaw μ)) B := by
    rw [mean_stepLaw h.critical]
    exact stableDomain_isStableAttracted h
  exact (Attraction.Norming.norming_isEquivalent (stepLaw μ) (stepLaw_lt_neg_one μ)
    (integrable_stepLaw h.critical) hattr).comp (explorationIndex_atTop hA)

end TreeClocks

namespace TreeTailPositive

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
open scoped ENNReal Classical

theorem forestHit_iff_ladderTime {ω : ℕ → ℕ} (hω : LadderFinite ω) (j r : ℕ) :
    ω ∈ forestHit j r ↔ DiscreteForest.ladderTime ω j = r := by
  constructor
  · rintro ⟨hhit, hpre⟩
    have hle : DiscreteForest.ladderTime ω j ≤ r := Nat.sInf_le hhit
    by_contra hne
    have ht := hpre (DiscreteForest.ladderTime ω j) (by omega)
    rw [walk_ladderTime hω] at ht
    omega
  · intro he
    refine ⟨?_, fun i hi => ?_⟩
    · rw [← he, walk_ladderTime hω]
    · exact walk_gt_of_lt_ladderTime hω (by omega)

/-- Forest-tail mass is the tail of the corresponding ladder time. -/
theorem forestTail_eq_ladderTime_tail (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    forestTail μ j r = (offspringSeqLaw μ).toMeasure.real {ω | r ≤ DiscreteForest.ladderTime ω j} :=
      by
  have heq : {ω | r ≤ DiscreteForest.ladderTime ω j} =ᵐ[(offspringSeqLaw μ).toMeasure]
      ⋃ k : ℕ, (if r ≤ k then forestHit j k else ∅) := by
    filter_upwards [ae_ladderFinite μ hc hne] with ω hω
    apply propext
    constructor
    · intro hr
      exact mem_iUnion.mpr ⟨DiscreteForest.ladderTime ω j, by
        rw [ite_eq_left hr]
        exact (forestHit_iff_ladderTime hω j _).mpr rfl⟩
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.mp h
      split_ifs at hk with hr
      · rw [(forestHit_iff_ladderTime hω j k).mp hk]
        exact hr
      · exact False.elim hk
  have hdisj : Pairwise (fun k l : ℕ => Disjoint
      (if r ≤ k then forestHit j k else ∅) (if r ≤ l then forestHit j l else ∅)) := by
    intro k l hkl
    split_ifs with hk hl <;> try simp
    apply Set.disjoint_left.mpr
    intro ω hωk hωl
    rcases lt_or_gt_of_ne hkl with h | h
    · have ht := hωl.2 k h
      rw [hωk.1] at ht
      omega
    · have ht := hωk.2 l h
      rw [hωl.1] at ht
      omega
  have hm (k : ℕ) : MeasurableSet (if r ≤ k then forestHit j k else ∅) := by
    split_ifs
    · exact measurableSet_forestHit j k
    · exact MeasurableSet.empty
  rw [measureReal_def, measure_congr heq, measure_iUnion hdisj hm,
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  unfold forestTail forestMass
  apply tsum_congr
  intro k
  by_cases hk : r ≤ k
  · rw [ite_eq_left hk, forestHit_mass μ hj]
    exact Set.indicator_of_mem hk _
  · rw [ite_eq_right hk, measure_empty, ENNReal.toReal_zero]
    exact Set.indicator_of_notMem hk _

/-- Adding pending trees can only increase a total-size tail. -/
theorem forestTail_one_le (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {j : ℕ} (hj : 1 ≤ j) (r : ℕ) : forestTail μ 1 r ≤ forestTail μ j r := by
  rw [forestTail_eq_ladderTime_tail μ hc hne le_rfl,
    forestTail_eq_ladderTime_tail μ hc hne hj]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_ladderFinite μ hc hne] with ω hω
  intro hr
  have hmono : Monotone (DiscreteForest.ladderTime ω) :=
    (strictMono_nat_of_lt_succ (DiscreteForest.ladderTime_lt_succ hω)).monotone
  exact hr.trans (hmono hj)

theorem forestTail_stack_pos (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {j : ℕ} (hj : 1 ≤ j) (r : ℕ) : 0 < forestTail μ j r :=
  (forestTail_pos μ hc hne r).trans_le (forestTail_one_le μ hc hne hj r)

/-- The marked prefix RN identity has positive tail denominators automatically. -/
theorem markedPrefixMass_eq_density_mul (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (a : List ℕ) (n r : ℕ) (hn : ZetaAAdmissible μ A n)
    (har : a.length < r) (hs : IsSurvivingPrefix a) :
    (zetaATreeLaw μ A n).toMeasure.real (prefixCylinder a.length a) =
      markedPrefixDensity μ A n r a *
        (tailTreeLaw μ r).toMeasure.real (prefixCylinder a.length a) :=
  markedPrefixDensity_eq μ hc hne A a n r hn har hs
    (forestTail_stack_pos μ hc hne (prefixStack_pos hs) _)

end TreeTailPositive

namespace TreePrefixMeasure

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning BGW.StableTrees.Attraction
  BGW.StableTrees.LeafConditioning.Coding.Norming
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
  BGW.StableTrees.LeafConditioning.GeneralAFunctional
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeSurvival
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeTailPositive
open scoped ENNReal Topology Classical

local instance : MeasurableSpace (List ℕ) := ⊤
local instance : MeasurableSingletonClass (List ℕ) := ⟨fun _ => trivial⟩

def goodWords (m : ℕ) : Set (List ℕ) := {a | a.length = m ∧ IsSurvivingPrefix a}

noncomputable def wordDensity (μ : PMF ℕ) (A : Set ℕ) (n r m : ℕ) (a : List ℕ) : ℝ≥0∞ :=
  if a ∈ goodWords m then ENNReal.ofReal (markedPrefixDensity μ A n r a) else 0

theorem prefix_atom_eq_cylinder (P : Measure LocallyFinite.Tree)
    (hP : ∀ᵐ T ∂P, FiniteVertices T) (m : ℕ) (a : List ℕ) :
    P (treePrefix m ⁻¹' {a}) = P (prefixCylinder m a) := by
  apply measure_congr
  filter_upwards [hP] with T hT
  exact propext ⟨fun ha => ⟨hT, ha⟩, fun ha => ha.2⟩

theorem ae_tail_finite (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1) (r : ℕ) :
    ∀ᵐ T ∂(tailTreeLaw μ r).toMeasure, FiniteVertices T := by
  rw [tailTreeLaw_toMeasure μ r (bienaymeLaw_sizeGeEvent_ne_zero μ hc hne r)]
  have hmean : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) = 1 := by
    rw [lintegral_countable']
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using
      (show ∑' k : ℕ, (k : ℝ≥0∞) * μ k = 1 from hc)
  have hne' : μ.toMeasure {1} ≠ 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using hne
  exact cond_absolutelyContinuous.ae_le
    (ae_finiteVertices_bienaymeLaw μ.toMeasure hmean.le hne')

/-- The target prefix law restricted to surviving words is the tail prefix law
weighted by the marked RN density. This identity keeps the missing mass visible. -/
theorem surviving_prefix_map_eq_withDensity (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) {n r m : ℕ} (hn : ZetaAAdmissible μ A n) (hmr : m < r) :
    (((zetaATreeLaw μ A n).toMeasure.map (treePrefix m)).restrict (goodWords m)) =
      ((tailTreeLaw μ r).toMeasure.map (treePrefix m)).withDensity (wordDensity μ A n r m) := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.restrict_apply (measurableSet_singleton a),
    withDensity_apply _ (measurableSet_singleton a), lintegral_singleton]
  by_cases hg : a ∈ goodWords m
  · rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hg),
      Measure.map_apply (measurable_treePrefix m) (measurableSet_singleton a),
      Measure.map_apply (measurable_treePrefix m) (measurableSet_singleton a),
      prefix_atom_eq_cylinder _ ((ae_conditioning_event hn).mono fun _ h => h.1),
      prefix_atom_eq_cylinder _ (ae_tail_finite μ hc hne r), wordDensity, ite_eq_left hg]
    have ha : a.length = m ∧ IsSurvivingPrefix a := hg
    have hreal := TreeTailPositive.markedPrefixMass_eq_density_mul μ hc hne A a n r hn
      (by omega) ha.2
    rw [ha.1] at hreal
    have hnn : 0 ≤ markedPrefixDensity μ A n r a := by
      unfold markedPrefixDensity
      apply mul_nonneg
      · exact div_nonneg (forestTail_pos μ hc hne r).le (markedMass_pos hn).le
      · apply div_nonneg
        · unfold prefixRemainingMass
          split_ifs <;> positivity
        · exact (forestTail_stack_pos μ hc hne (prefixStack_pos ha.2) _).le
    have h := congrArg ENNReal.ofReal hreal
    simp only [measureReal_def, ENNReal.ofReal_mul hnn,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
    exact h
  · rw [Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr hg),
      measure_empty, wordDensity, ite_eq_right hg, zero_mul]

theorem good_prefix_of_lt_size (t : PlaneTree) {m : ℕ} (hm : m < t.size) :
    treePrefix m t.toLocallyFinite ∈ goodWords m := by
  rw [treePrefix_toLocallyFinite]
  have hl : (t.degrees.take m).length = m := by simp [List.length_take, hm.le]
  refine ⟨hl, ?_⟩
  intro i hi
  rw [hl] at hi
  change 0 ≤ prefixWalk ((t.degrees.take m).take i)
  rw [prefixWalk_eq_sum_steps, List.take_take, min_eq_left hi]
  have hh := PlaneTree.sum_take_increments_nonneg t (i := i) (by simpa using hi.trans_lt hm)
  simpa only [PlaneTree.increments, ← List.map_take] using hh

/-- The missing mass in the finite prefix density is bounded by the probability
that the conditioned tree has already finished. -/
theorem missing_prefix_mass_le {μ : PMF ℕ} {A : Set ℕ} {n m : ℕ}
    (hn : ZetaAAdmissible μ A n) :
    (zetaATreeLaw μ A n).toMeasure.real (treePrefix m ⁻¹' (goodWords m)ᶜ) ≤
      (zetaATreeLaw μ A n).toMeasure.real {T | treeSize T ≤ m} := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_conditioning_event hn] with T hT
  intro hbad
  obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT.1
  rw [treeSize, ncard_present_toLocallyFinite]
  by_contra h
  exact hbad (good_prefix_of_lt_size t (by omega))

/-- Along admissible counts the missing mass vanishes for every deterministic
prefix clock shorter than the asymptotic total size. -/
theorem missing_prefix_mass_tendsto {μ : PMF ℕ} {θ : ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1) (hDA : ∃ a, StableDomain μ θ a)
    {A : Set ℕ} (hA : μ.toMeasure A ≠ 0) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k))
    {l : ℕ → ℕ} {s : ℝ}
    (hl : Tendsto (fun k => (l k : ℝ) / q k) atTop (𝓝 s))
    (hs : s < 1 / (μ.toMeasure A).toReal) :
    Tendsto (fun k => (zetaATreeLaw μ A (q k)).toMeasure.real
      (treePrefix (l k) ⁻¹' (goodWords (l k))ᶜ)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => measureReal_nonneg) (fun k => missing_prefix_mass_le (hq k))
    (small_size_probability_tendsto hc hne hDA hA hqtop hq hl hs)

end TreePrefixMeasure

namespace TreePrefixSupport

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreePrefixMeasure
open scoped ENNReal Classical

local instance : MeasurableSpace (List ℕ) := ⊤
local instance : MeasurableSingletonClass (List ℕ) := ⟨fun _ => trivial⟩

theorem ae_tail_good_prefix (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {r m : ℕ} (hmr : m < r) :
    ∀ᵐ T ∂(tailTreeLaw μ r).toMeasure, treePrefix m T ∈ goodWords m := by
  have hs : ∀ᵐ T ∂(tailTreeLaw μ r).toMeasure, T ∈ Attraction.sizeGeEvent r := by
    rw [tailTreeLaw_toMeasure μ r (bienaymeLaw_sizeGeEvent_ne_zero μ hc hne r)]
    exact ae_cond_mem (measurableSet_sizeGeEvent r)
  filter_upwards [ae_tail_finite μ hc hne r, hs] with T hT hsT
  obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT
  have hrt : r ≤ t.size := (toLocallyFinite_mem_sizeGe t r).mp hsT
  exact good_prefix_of_lt_size t (hmr.trans_le hrt)

theorem ae_prefix_supported (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1) (m : ℕ) :
    ∀ᵐ T ∂bienaymeLaw μ.toMeasure, ∀ d ∈ treePrefix m T, μ d ≠ 0 := by
  have hdeg : ∀ᵐ d ∂μ.toMeasure, μ d ≠ 0 := by
    apply ae_iff_of_countable.mpr
    intro d hd
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using hd
  have hall : ∀ᵐ ω ∂(offspringSeqLaw μ).toMeasure, ∀ i, μ (ω i) ≠ 0 := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval_infinitePi (μ := fun _ : ℕ => μ.toMeasure)
      i).quasiMeasurePreserving.ae hdeg
  have hmeas : MeasurableSet {T : LocallyFinite.Tree | ∀ d ∈ treePrefix m T, μ d ≠ 0} :=
    (measurable_treePrefix m) (Set.to_countable {a : List ℕ | ∀ d ∈ a, μ d ≠ 0}).measurableSet
  rw [← first_block_law μ hc hne]
  apply (ae_map_iff measurable_blockLF.eval.aemeasurable hmeas).mpr
  filter_upwards [ae_ladderFinite μ hc hne, hall] with ω hω hsupport
  intro d hd
  rw [blockLF, treePrefix_toLocallyFinite, degrees_blockTree hω] at hd
  have hd' := List.mem_of_mem_take hd
  simp only [blockDegrees, DiscreteForest.ladderTime_zero, Nat.sub_zero, zero_add] at hd'
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd'
  exact hsupport i

theorem ae_tail_prefix_supported (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (r m : ℕ) : ∀ᵐ T ∂(tailTreeLaw μ r).toMeasure, ∀ d ∈ treePrefix m T, μ d ≠ 0 := by
  rw [tailTreeLaw_toMeasure μ r (bienaymeLaw_sizeGeEvent_ne_zero μ hc hne r)]
  exact cond_absolutelyContinuous.ae_le (ae_prefix_supported μ hc hne m)

end TreePrefixSupport


end BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux
