/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/

/- Adapted from the private `a2Split*`/`a2Prefix*` helpers in
`BGW/Probability/BridgeConvergence/TiltedA2.lean` and the block machinery in
`BGW/ContinuumTrees/BridgeConvergence/LargeEndpointBridgeAuxSquares.lean`, with `large*`
renamed to `bdSquare*`. -/
module

public import BGW.Probability.BridgeConvergence.TiltedA2
public import BGW.Probability.BridgeConvergence.TiltedA2Aux
public import BGW.Probability.Rounding
public import BGW.Probability.BridgeConvergence.LargeEndpointLLT
public import BGW.ContinuumTrees.BridgeConvergence.CriticalGaussianBoundaryAuxResidual
public import Mathlib.Probability.Moments.Variance
import all BGW.ContinuumTrees.BridgeConvergence.CriticalGaussianBoundaryAuxResidual

/-!
# Raw-square concentration at the critical Gaussian boundary

Two independent half-blocks satisfy Chebyshev bounds. Residual local-limit ratios transfer those
bounds from the tilted walk to the original weighted bridge.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators Asymptotics

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RealWalk BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk

namespace CriticalGaussianBoundary

private noncomputable def a2SplitJoin {k r n : ℕ} (hkr : k + r = n)
    (u : Fin k → ℕ) (v : Fin r → ℕ) : Fin n → ℕ :=
  fun i => Fin.append u v (Fin.cast hkr.symm i)

private def a2SplitLeft {k r n : ℕ} (hkr : k + r = n) (p : Fin n → ℕ) : Fin k → ℕ :=
  fun i => p (Fin.cast hkr (Fin.castAdd r i))

private def a2SplitRight {k r n : ℕ} (hkr : k + r = n) (p : Fin n → ℕ) : Fin r → ℕ :=
  fun j => p (Fin.cast hkr (Fin.natAdd k j))

private theorem a2SplitJoin_split {k r n : ℕ} (hkr : k + r = n) (p : Fin n → ℕ) :
    a2SplitJoin hkr (a2SplitLeft hkr p) (a2SplitRight hkr p) = p := by
  funext i
  let j : Fin (k + r) := Fin.cast hkr.symm i
  have hi : i = Fin.cast hkr j := by simp [j]
  rw [hi]
  induction j using Fin.addCases with
  | left l => simp [a2SplitJoin, a2SplitLeft]
  | right l => simp [a2SplitJoin, a2SplitRight]

private theorem sum_a2SplitJoin {k r n : ℕ} (hkr : k + r = n)
    (u : Fin k → ℕ) (v : Fin r → ℕ) :
    (∑ i, a2SplitJoin hkr u v i) = (∑ i, u i) + ∑ j, v j := by
  change (∑ i : Fin n, Fin.append u v (Fin.cast hkr.symm i)) = _
  calc
    (∑ i : Fin n, Fin.append u v (Fin.cast hkr.symm i)) =
        ∑ j : Fin (k + r), Fin.append u v j :=
      Fintype.sum_equiv (finCongr hkr.symm) _ _ (fun _ => rfl)
    _ = (∑ i, u i) + ∑ j, v j := by simp [Fin.sum_univ_add]

private noncomputable def a2SplitEquiv {k r n : ℕ} (hkr : k + r = n) :
    (Fin n → ℕ) ≃ᵐ (Fin k → ℕ) × (Fin r → ℕ) where
  toFun p := (a2SplitLeft hkr p, a2SplitRight hkr p)
  invFun z := a2SplitJoin hkr z.1 z.2
  left_inv := a2SplitJoin_split hkr
  right_inv z := by
    apply Prod.ext <;> funext i <;>
      simp [a2SplitLeft, a2SplitRight, a2SplitJoin]
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

private theorem map_a2SplitEquiv {k r n : ℕ} (hkr : k + r = n) (ν : PMF ℕ) :
    Measure.map (a2SplitEquiv hkr) (Measure.pi fun _ : Fin n => ν.toMeasure) =
      (Measure.pi fun _ : Fin k => ν.toMeasure).prod
        (Measure.pi fun _ : Fin r => ν.toMeasure) := by
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton z)]
  have hpre : a2SplitEquiv hkr ⁻¹' {z} = {a2SplitJoin hkr z.1 z.2} := by
    ext p
    change a2SplitEquiv hkr p = z ↔ p = a2SplitJoin hkr z.1 z.2
    constructor
    · intro h
      rw [← h]
      exact (a2SplitJoin_split hkr p).symm
    · intro h
      rw [h]
      exact (a2SplitEquiv hkr).apply_symm_apply z
  rw [hpre]
  have hz : ({z} : Set ((Fin k → ℕ) × (Fin r → ℕ))) = {z.1} ×ˢ {z.2} := by
    ext p
    simp
  rw [hz, Measure.prod_prod, Measure.pi_singleton, Measure.pi_singleton]
  calc
    (∏ i : Fin n, ν.toMeasure {Fin.append z.1 z.2 (Fin.cast hkr.symm i)}) =
        ∏ j : Fin (k + r), ν.toMeasure {Fin.append z.1 z.2 j} :=
      Fintype.prod_equiv (finCongr hkr.symm) _ _ (fun _ => rfl)
    _ = _ := by simp [Fin.prod_univ_add]

private theorem sumMeasureZ_eq_map_sum (ν : PMF ℕ) (n : ℕ) :
    sumMeasureZ ν n = Measure.map (fun x : Fin n → ℕ => ∑ i, (x i : ℤ))
      (Measure.pi fun _ : Fin n => ν.toMeasure) := by
  have hpi : Measure.map (fun (x : Fin n → ℕ) (i : Fin n) => (x i : ℤ))
      (Measure.pi fun _ : Fin n => ν.toMeasure) =
      Measure.pi (fun _ : Fin n => Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure) :=
    (measurePreserving_pi (fun _ : Fin n => ν.toMeasure)
      (fun _ : Fin n => Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure)
      (fun _ => ⟨measurable_of_countable _, rfl⟩)).map_eq
  rw [sumMeasureZ, ← BGW.Probability.RandomWalk.map_sum_pi_eq_intWalk, ← hpi,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

private noncomputable abbrev bdSquareProduct (ν : PMF ℕ) (k : ℕ) : Measure (Fin k → ℕ) :=
  Measure.pi fun _ : Fin k => ν.toMeasure

private noncomputable def bdSquareBlockSum {k : ℕ} (f : ℕ → ℝ) (u : Fin k → ℕ) : ℝ :=
  ∑ i, f (u i)

private def bdSquareBlockEndpoint {k : ℕ} (u : Fin k → ℕ) : ℤ :=
  ∑ i, (u i : ℤ)

private theorem bdSquareBlockSum_tail (ν : PMF ℕ) (f : ℕ → ℝ)
    (hf : MemLp f 2 ν.toMeasure) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    bdSquareProduct ν k {u | ε < |bdSquareBlockSum f u - k * (∫ j, f j ∂ν.toMeasure)|} ≤
      ENNReal.ofReal ((k : ℝ) * (∫ j, (f j) ^ 2 ∂ν.toMeasure) / ε ^ 2) := by
  have hcoord (i : Fin k) :
      MemLp (fun u : Fin k → ℕ => f (u i)) 2 (bdSquareProduct ν k) :=
    hf.comp_measurePreserving (measurePreserving_eval _ i)
  have hs : MemLp (bdSquareBlockSum (k := k) f) 2 (bdSquareProduct ν k) :=
    memLp_finsetSum _ (fun _ _ => hcoord _)
  have hmean : (∫ u, bdSquareBlockSum f u ∂bdSquareProduct ν k) =
      k * (∫ j, f j ∂ν.toMeasure) := by
    unfold bdSquareBlockSum
    rw [integral_finsetSum _ (fun i _ => (hcoord i).integrable (by norm_num))]
    have hi (i : Fin k) : (∫ u, f (u i) ∂bdSquareProduct ν k) = ∫ j, f j ∂ν.toMeasure :=
      calc
        _ = ∫ j, f j ∂((bdSquareProduct ν k).map (fun u => u i)) :=
          (integral_map (measurable_of_countable (fun u : Fin k → ℕ => u i)).aemeasurable
            (measurable_of_countable f).aestronglyMeasurable).symm
        _ = _ := by rw [(measurePreserving_eval (fun _ : Fin k => ν.toMeasure) i).map_eq]
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hv : variance (bdSquareBlockSum (k := k) f) (bdSquareProduct ν k) ≤
      k * (∫ j, (f j) ^ 2 ∂ν.toMeasure) := by
    rw [show bdSquareBlockSum (k := k) f = ∑ i : Fin k, fun u : Fin k → ℕ => f (u i) by
      funext u
      simp [bdSquareBlockSum, Finset.sum_apply]]
    rw [variance_sum_pi (X := fun _ : Fin k => f) (fun _ => hf)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (variance_le_expectation_sq hf.aestronglyMeasurable) (Nat.cast_nonneg _)
  have hC := meas_ge_le_variance_div_sq hs hε
  rw [hmean] at hC
  have hsub : {u : Fin k → ℕ | ε < |bdSquareBlockSum f u - k * (∫ j, f j ∂ν.toMeasure)|} ⊆
      {u : Fin k → ℕ | ε ≤ |bdSquareBlockSum f u - k * (∫ j, f j ∂ν.toMeasure)|} :=
    by
      intro u hu
      change ε < _ at hu
      change ε ≤ _
      exact hu.le
  exact (measure_mono hsub).trans
    (hC.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (sq_nonneg _))))

private theorem bdSquareBlockSum_append {k r n : ℕ} (hkr : k + r = n)
    (f : ℕ → ℝ) (p : Fin n → ℕ) :
    bdSquareBlockSum f p =
      bdSquareBlockSum f (a2SplitLeft hkr p) + bdSquareBlockSum f (a2SplitRight hkr p) := by
  unfold bdSquareBlockSum
  calc
    _ = ∑ i : Fin (k + r), f (p (Fin.cast hkr i)) :=
      Fintype.sum_equiv (finCongr hkr.symm) _ _ (by intro i; simp)
    _ = _ := by rw [Fin.sum_univ_add]; rfl

private theorem bdSquareBlockEndpoint_split {k r n : ℕ} (hkr : k + r = n)
    (p : Fin n → ℕ) :
    bdSquareBlockEndpoint p =
      bdSquareBlockEndpoint (a2SplitLeft hkr p) + bdSquareBlockEndpoint (a2SplitRight hkr p) := by
  have hs := sum_a2SplitJoin hkr (a2SplitLeft hkr p) (a2SplitRight hkr p)
  rw [a2SplitJoin_split] at hs
  unfold bdSquareBlockEndpoint
  exact_mod_cast hs

private theorem bdSquareProduct_endpoint (ν : PMF ℕ) (n : ℕ) (z : ℤ) :
    (bdSquareProduct ν n) {p | bdSquareBlockEndpoint p = z} = sumMeasureZ ν n {z} := by
  rw [sumMeasureZ_eq_map_sum, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton z)]
  rfl

private def bdSquareTotalEvent {k r : ℕ} (z : ℤ) : Set ((Fin k → ℕ) × (Fin r → ℕ)) :=
  {p | bdSquareBlockEndpoint p.1 + bdSquareBlockEndpoint p.2 = z}

private theorem bdSquareTotalEvent_preimage {k r n : ℕ} (hkr : k + r = n) (z : ℤ) :
    a2SplitEquiv hkr ⁻¹' (bdSquareTotalEvent (k := k) (r := r) z) =
      {p | bdSquareBlockEndpoint p = z} := by
  ext p
  change bdSquareBlockEndpoint (a2SplitLeft hkr p) + bdSquareBlockEndpoint (a2SplitRight hkr p) = z
    ↔ bdSquareBlockEndpoint p = z
  rw [← bdSquareBlockEndpoint_split]

private theorem bdSquareTotalEvent_mass {k r n : ℕ} (hkr : k + r = n) (ν : PMF ℕ) (z : ℤ) :
    ((bdSquareProduct ν k).prod (bdSquareProduct ν r)) (bdSquareTotalEvent z) =
      sumMeasureZ ν n {z} := by
  rw [← map_a2SplitEquiv hkr ν, Measure.map_apply (a2SplitEquiv hkr).measurable
    (Set.to_countable _).measurableSet, bdSquareTotalEvent_preimage, bdSquareProduct_endpoint]

private theorem bdSquare_conditioned_block_le {k r n : ℕ} (hkr : k + r = n)
    (ν : PMF ℕ) (m : ℕ) (hpos : sumMeasureZ ν n {(m : ℤ)} ≠ 0)
    {C : ℝ} (hC : ∀ z : ℤ,
      (sumMeasureZ ν r {z}).toReal / (sumMeasureZ ν n {(m : ℤ)}).toReal ≤ C)
    (A : Set (Fin k → ℕ)) :
    ((bdSquareProduct ν k).prod (bdSquareProduct ν r))[|bdSquareTotalEvent (m : ℤ)]
      (Prod.fst ⁻¹' A) ≤ ENNReal.ofReal C * bdSquareProduct ν k A := by
  let P := bdSquareProduct ν k
  let Q := bdSquareProduct ν r
  have h0 : (P.prod Q) (bdSquareTotalEvent (m : ℤ)) ≠ 0 := by
    change ((bdSquareProduct ν k).prod (bdSquareProduct ν r)) (bdSquareTotalEvent (m : ℤ)) ≠ 0
    rwa [bdSquareTotalEvent_mass hkr]
  have haux := map_conditioned_sum_withDensity_aux P Q id bdSquareBlockEndpoint
    bdSquareBlockEndpoint measurable_id (measurable_of_countable _) (measurable_of_countable _)
    (m := (m : ℤ)) h0
  have hmT : (Measure.map (fun z : (Fin k → ℕ) × (Fin r → ℕ) =>
      bdSquareBlockEndpoint z.1 + bdSquareBlockEndpoint z.2) (P.prod Q)) {(m : ℤ)} =
        sumMeasureZ ν n {(m : ℤ)} := by
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    exact bdSquareTotalEvent_mass hkr ν _
  have hmQ : Measure.map (bdSquareBlockEndpoint (k := r)) Q = sumMeasureZ ν r :=
    (sumMeasureZ_eq_map_sum ν r).symm
  simp only [id_eq, Measure.map_id, hmQ, hmT] at haux
  have hdom :
      P.withDensity (fun x => ENNReal.ofReal
        ((sumMeasureZ ν r {(m : ℤ) - bdSquareBlockEndpoint x}).toReal /
          (sumMeasureZ ν n {(m : ℤ)}).toReal)) ≤ P.withDensity (fun _ => ENNReal.ofReal C) :=
    withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hC _))
  rw [withDensity_const, ← haux, Measure.le_iff] at hdom
  have hA := (Set.to_countable A).measurableSet
  have hdomA := hdom A hA
  rw [Measure.map_apply measurable_fst hA, Measure.smul_apply, smul_eq_mul] at hdomA
  exact hdomA

private theorem bdSquare_bridge_increment_law (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun j : ℕ => Real.exp (θ * (j : ℝ)) * (μ j).toReal))
    (n m : ℕ) (hm : 0 < WeightedBridge.normalizer (stepWeights μ) n m) :
    let _ : MeasurableSpace (WeightedBridge.Bridge n m) := ⊤
    ((WeightedBridge.law (stepWeights μ) n m hm).toMeasure.map
      (fun p : WeightedBridge.Bridge n m => p.val)) =
      (bdSquareProduct (tiltedStepLaw μ θ hθ) n)[|{p | bdSquareBlockEndpoint p = (m : ℤ)}] := by
  let _ : MeasurableSpace (WeightedBridge.Bridge n m) := ⊤
  change Measure.map (fun p : WeightedBridge.Bridge n m => p.val)
    (WeightedBridge.law (stepWeights μ) n m hm).toMeasure = _
  have hmap := PMF.toMeasure_map (fun p : WeightedBridge.Bridge n m => p.val)
    (WeightedBridge.law (stepWeights μ) n m hm) measurable_from_top
  refine hmap.trans ?_
  rw [WeightedBridge.map_val_law_toMeasure_eq_conditionedIidMeasure_tilt (stepWeights μ)
    (by simp) (Real.exp_pos θ)
    (exponentialWeights_totalMass_ne_zero μ θ hθ)
    (exponentialWeights_totalMass_ne_top μ θ hθ) n m hm]
  change (bdSquareProduct (tiltedStepLaw μ θ hθ) n)[|WeightedBridge.sumEvent n m] = _
  congr 1
  ext p
  change (∑ i, p i) = m ↔ (∑ i, (p i : ℤ)) = (m : ℤ)
  exact_mod_cast Iff.rfl

private theorem bdSquare_bridge_sq_tail_le (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun j : ℕ => Real.exp (θ * (j : ℝ)) * (μ j).toReal))
    {k r n : ℕ} (hkr : k + r = n) (m : ℕ)
    (hm : 0 < WeightedBridge.normalizer (stepWeights μ) n m)
    (f : ℕ → ℝ) (ν : PMF ℕ) (hν : ν = tiltedStepLaw μ θ hθ)
    (hf : MemLp f 2 ν.toMeasure)
    (hden : sumMeasureZ ν n {(m : ℤ)} ≠ 0)
    {C : ℝ} (hCk : ∀ z : ℤ,
      (sumMeasureZ ν k {z}).toReal / (sumMeasureZ ν n {(m : ℤ)}).toReal ≤ C)
    (hCr : ∀ z : ℤ,
      (sumMeasureZ ν r {z}).toReal / (sumMeasureZ ν n {(m : ℤ)}).toReal ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : MeasurableSpace (WeightedBridge.Bridge n m) := ⊤
    (WeightedBridge.law (stepWeights μ) n m hm).toMeasure
      {p | 2 * ε < |bdSquareBlockSum f p.val - n * (∫ j, f j ∂ν.toMeasure)|} ≤
      2 * ENNReal.ofReal C *
        ENNReal.ofReal ((n : ℝ) * (∫ j, (f j) ^ 2 ∂ν.toMeasure) / ε ^ 2) := by
  let _ : MeasurableSpace (WeightedBridge.Bridge n m) := ⊤
  let P := bdSquareProduct ν k
  let Q := bdSquareProduct ν r
  let M := (P.prod Q)[|bdSquareTotalEvent (m : ℤ)]
  let e := a2SplitEquiv hkr
  let W := (WeightedBridge.law (stepWeights μ) n m hm).toMeasure
  let mean := ∫ j, f j ∂ν.toMeasure
  let A : Set (Fin k → ℕ) := {p | ε < |bdSquareBlockSum f p - k * mean|}
  let D : Set (Fin r → ℕ) := {p | ε < |bdSquareBlockSum f p - r * mean|}
  have hval : W.map (fun p : WeightedBridge.Bridge n m => p.val) =
      (bdSquareProduct ν n)[|{p | bdSquareBlockEndpoint p = (m : ℤ)}] := by
    rw [hν]
    exact bdSquare_bridge_increment_law μ θ hθ n m hm
  have hmap : W.map (fun p : WeightedBridge.Bridge n m => e p.val) = M := by
    let val : WeightedBridge.Bridge n m → Fin n → ℕ := fun p => p.val
    change W.map (e ∘ val) = M
    rw [← Measure.map_map e.measurable (measurable_from_top : Measurable val)]
    change (W.map (fun p : WeightedBridge.Bridge n m => p.val)).map e = M
    rw [hval, map_cond_measurableEquiv_aux e _ _ (Set.to_countable _).measurableSet]
    dsimp only [e, M, P, Q]
    rw [map_a2SplitEquiv]
    congr 1
    rw [← bdSquareTotalEvent_preimage hkr (m : ℤ), Set.image_preimage_eq _ e.surjective]
  have hA := bdSquare_conditioned_block_le hkr ν m hden hCr A
  let swap : ((Fin k → ℕ) × (Fin r → ℕ)) ≃ᵐ _ := MeasurableEquiv.prodComm
  have hswap : M.map swap = (Q.prod P)[|bdSquareTotalEvent (m : ℤ)] := by
    dsimp only [M]
    rw [map_cond_measurableEquiv_aux swap _ _ (Set.to_countable _).measurableSet]
    change (Measure.map Prod.swap (P.prod Q))[|swap '' bdSquareTotalEvent (m : ℤ)] = _
    rw [Measure.prod_swap]
    congr 1
    ext p
    rw [swap.image_eq_preimage_symm]
    change bdSquareBlockEndpoint p.2 + bdSquareBlockEndpoint p.1 = _ ↔ _
    simp [bdSquareTotalEvent, add_comm]
  have hD := bdSquare_conditioned_block_le (Nat.add_comm r k |>.trans hkr) ν m hden hCk D
  rw [← hswap, Measure.map_apply swap.measurable
    (measurable_fst (Set.to_countable D).measurableSet)] at hD
  have hsub :
      {p : WeightedBridge.Bridge n m | 2 * ε < |bdSquareBlockSum f p.val - n * mean|} ⊆
        (fun p => e p.val) ⁻¹' (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' D) := by
    intro p hp
    change 2 * ε < |bdSquareBlockSum f p.val - n * mean| at hp
    have hcast : (n : ℝ) = (k : ℝ) + (r : ℝ) := by exact_mod_cast hkr.symm
    rw [bdSquareBlockSum_append hkr, hcast, add_mul, add_sub_add_comm] at hp
    by_contra hn
    change ¬(ε < |bdSquareBlockSum f (a2SplitLeft hkr p.val) - k * mean| ∨
      ε < |bdSquareBlockSum f (a2SplitRight hkr p.val) - r * mean|) at hn
    push Not at hn
    have htri := abs_add_le (bdSquareBlockSum f (a2SplitLeft hkr p.val) - k * mean)
      (bdSquareBlockSum f (a2SplitRight hkr p.val) - r * mean)
    linarith
  have hm₄ : 0 ≤ ∫ j, f j ^ 2 ∂ν.toMeasure := integral_nonneg fun _ => sq_nonneg _
  have hb (l : ℕ) (hl : l ≤ n) :
      bdSquareProduct ν l {u | ε < |bdSquareBlockSum f u - l * mean|} ≤
        ENNReal.ofReal ((n : ℝ) * (∫ j, f j ^ 2 ∂ν.toMeasure) / ε ^ 2) :=
    (bdSquareBlockSum_tail ν f hf l hε).trans
      (ENNReal.ofReal_le_ofReal (by gcongr))
  calc
    _ ≤ W ((fun p => e p.val) ⁻¹' (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' D)) :=
      measure_mono hsub
    _ = M (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' D) := by
      rw [← hmap]
      exact (Measure.map_apply measurable_from_top (Set.to_countable _).measurableSet).symm
    _ ≤ M (Prod.fst ⁻¹' A) + M (Prod.snd ⁻¹' D) := measure_union_le _ _
    _ ≤ ENNReal.ofReal C * bdSquareProduct ν k A + ENNReal.ofReal C * bdSquareProduct ν r D :=
      add_le_add hA hD
    _ ≤ _ := by
      rw [two_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hb k (by omega)) (by positivity))
        (mul_le_mul_of_nonneg_left (hb r (by omega)) (by positivity))

/-- Concentration of a scaled raw-square sum under the original bridge. -/
private theorem bd_bridge_square_concentration
    (μ : PMF ℕ) (α : ℝ) (L : ℝ → ℝ) (b lam : ℕ → ℝ) (x : ℕ → ℕ)
    (hθ : ∀ n, Summable (fun j : ℕ => Real.exp (Real.log (b n) * (j : ℝ)) * (μ j).toReal))
    (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L) (hα : 1 < α)
    (hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hlr : Tendsto (fun n => lam n / norming (stepIntegerMeasure μ) α n) atTop atBot)
    (hln : Tendsto (fun n => lam n / (n : ℝ)) atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < 1)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : ∀ᶠ n in atTop,
      (x n : ℝ) = (n : ℝ) * mean (stepIntegerMeasure μ) + lam n)
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (x n))
    (hB : ∀ᶠ n in atTop, 0 < Real.sqrt ((α - 1) * |lam n| / (1 - b n)))
    (hBtop : Tendsto (fun n => Real.sqrt ((α - 1) * |lam n| / (1 - b n))) atTop atTop)
    (hden : Tendsto (fun n => Real.sqrt ((α - 1) * |lam n| / (1 - b n)) *
      (sumMeasureZ (movingStepLaw μ (fun n => Real.log (b n)) hθ n) n
        {(x n : ℤ)}).toReal) atTop (𝓝 (normalDensity 1 0)))
    {c : ℝ}
    (hf : ∀ᶠ n in atTop, MemLp (fun j : ℕ => (1 - b n) / |lam n| * (j : ℝ) ^ 2)
      2 (movingStepLaw μ (fun n => Real.log (b n)) hθ n).toMeasure)
    (hmean : Tendsto (fun n : ℕ => (n : ℝ) * ∫ j, (1 - b n) / |lam n| * (j : ℝ) ^ 2
      ∂(movingStepLaw μ (fun n => Real.log (b n)) hθ n).toMeasure) atTop (𝓝 c))
    (hfourth : Tendsto (fun n : ℕ => (n : ℝ) * ∫ j,
      ((1 - b n) / |lam n| * (j : ℝ) ^ 2) ^ 2
      ∂(movingStepLaw μ (fun n => Real.log (b n)) hθ n).toMeasure) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
      (WeightedBridge.law (stepWeights μ) n (x n) (hpos n)).toMeasure.real
        {p | ε < dist (bdSquareBlockSum (fun j : ℕ => (1 - b n) / |lam n| * (j : ℝ) ^ 2)
          p.val) c}) atTop (𝓝 0) := by
  intro ε hε
  let ν := movingStepLaw μ (fun n => Real.log (b n)) hθ
  let B := fun n => Real.sqrt ((α - 1) * |lam n| / (1 - b n))
  let f := fun (n j : ℕ) => (1 - b n) / |lam n| * (j : ℝ) ^ 2
  let k : ℕ → ℕ := fun n => ⌊(1 / 2 : ℝ) * n⌋₊
  let r : ℕ → ℕ := fun n => n - k n
  have ha : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 := ⟨by norm_num, by norm_num⟩
  have hk_le (n : ℕ) : k n ≤ n := by
    apply Nat.floor_le_of_le
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hkr (n : ℕ) : k n + r n = n := Nat.add_sub_of_le (hk_le n)
  have hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)) := by
    have h := bd_tendsto_remaining_div ha
    rw [show 1 - ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num [NNReal.coe_div]] at h
    exact h
  have hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub hr
    norm_num at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have he : (k n : ℝ) + (r n : ℝ) = n := by exact_mod_cast hkr n
    field_simp
    linarith
  let D := normalDensity 1 0 / 2
  have hD : 0 < D := half_pos (normalDensity_pos one_pos 0)
  have hδ : ∀ᶠ n in atTop, D < B n * (sumMeasureZ (ν n) n {(x n : ℤ)}).toReal :=
    hden.eventually_const_lt (half_lt_self (normalDensity_pos one_pos 0))
  have hres (l : ℕ → ℕ) (hl : Tendsto (fun n => (l n : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ))) :
      ∃ A : ℝ, ∀ᶠ n in atTop, ∀ z : ℤ, B n * (sumMeasureZ (ν n) (l n) {z}).toReal ≤ A := by
    have hz : Tendsto (fun n =>
        ((round ((l n : ℝ) * stepMean (ν n)) : ℝ) - (l n : ℝ) * stepMean (ν n)) / B n)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      apply squeeze_zero' (g := fun n => (1 / 2 : ℝ) / B n)
        (Eventually.of_forall fun n => abs_nonneg _)
      · filter_upwards [hBtop.eventually_gt_atTop 0] with n hBn
        have hBn' : 0 < B n := hBn
        rw [abs_div, abs_of_pos hBn']
        have hrnd := abs_sub_round ((l n : ℝ) * stepMean (ν n))
        rw [abs_sub_comm] at hrnd
        exact div_le_div_of_nonneg_right hrnd hBn.le
      · exact hBtop.const_div_atTop (1 / 2 : ℝ)
    have hr' := bd_residual_tendsto_and_bound (k := l)
      (z := fun n => round ((l n : ℝ) * stepMean (ν n))) (w := 0)
      μ α L b lam x hθ hgf hα hspan hlr hln hb hmatch hx (by norm_num) hl hz
    exact hr'.2
  obtain ⟨Ak, hkA⟩ := hres k hk
  obtain ⟨Ar, hrA⟩ := hres r hr
  let A := max Ak 0 + max Ar 0 + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let C := A / D
  have hlim : Tendsto (fun n : ℕ => 2 * C *
      ((n : ℝ) * (∫ j, (f n j) ^ 2 ∂(ν n).toMeasure) / (ε / 3) ^ 2)) atTop (𝓝 0) := by
    have hq : 0 < ε / 3 := by positivity
    have h := (hfourth.div_const ((ε / 3) ^ 2)).const_mul (2 * C)
    simpa only [zero_div, mul_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [hB, hδ, hkA, hrA, hf,
    (Metric.tendsto_nhds.mp hmean (ε / 3) (by positivity))] with n hBn hdn hkN hrN hfn hmn
  have hne : sumMeasureZ (ν n) n {(x n : ℤ)} ≠ 0 := by
    intro h
    simp [h] at hdn
    exact (not_lt_of_ge hD.le) hdn
  have hAkA : Ak ≤ A := by
    dsimp [A]
    have h0 := le_max_right Ak 0
    have h1 := le_max_left Ak 0
    have h2 := le_max_right Ar 0
    linarith
  have hArA : Ar ≤ A := by
    dsimp [A]
    have h0 := le_max_right Ak 0
    have h1 := le_max_left Ar 0
    have h2 := le_max_right Ar 0
    linarith
  have hAk' : ∀ z : ℤ, B n * (sumMeasureZ (ν n) (k n) {z}).toReal ≤ A := by
    intro z
    exact (hkN z).trans hAkA
  have hAr' : ∀ z : ℤ, B n * (sumMeasureZ (ν n) (r n) {z}).toReal ≤ A := by
    intro z
    exact (hrN z).trans hArA
  have hC : 0 ≤ C := div_nonneg hA.le hD.le
  have hnorm (l : ℕ) (hl : ∀ z : ℤ, B n * (sumMeasureZ (ν n) l {z}).toReal ≤ A) :
      ∀ z : ℤ, (sumMeasureZ (ν n) l {z}).toReal /
        (sumMeasureZ (ν n) n {(x n : ℤ)}).toReal ≤ C := by
    intro z
    rw [← mul_div_mul_left _ _ hBn.ne']
    exact div_le_div₀ hA.le (hl z) hD hdn.le
  have htail := bdSquare_bridge_sq_tail_le μ (Real.log (b n)) (hθ n) (hkr n) (x n)
    (hpos n) (f n) (ν n) rfl hfn hne (hnorm _ hAk') (hnorm _ hAr') (by positivity : 0 < ε / 3)
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  let W := (WeightedBridge.law (stepWeights μ) n (x n) (hpos n)).toMeasure
  have hsub : {p : WeightedBridge.Bridge n (x n) |
      ε < dist (bdSquareBlockSum (f n) p.val) c} ⊆
      {p | 2 * (ε / 3) < |bdSquareBlockSum (f n) p.val -
        n * (∫ j, f n j ∂(ν n).toMeasure)|} := by
    intro p hp
    let u : Fin n → ℕ := p.val
    change ε < dist (bdSquareBlockSum (f n) u) c at hp
    rw [Real.dist_eq] at hp
    have ht := abs_add_le (bdSquareBlockSum (f n) u - n * (∫ j, f n j ∂(ν n).toMeasure))
      (n * (∫ j, f n j ∂(ν n).toMeasure) - c)
    rw [sub_add_sub_cancel] at ht
    rw [Real.dist_eq] at hmn
    change 2 * (ε / 3) < |bdSquareBlockSum (f n) u - n * (∫ j, f n j ∂(ν n).toMeasure)|
    change ε < |bdSquareBlockSum (f n) u - c| at hp
    linarith
  have hle := (measure_mono (μ := W) hsub).trans htail
  have hfin : 2 * ENNReal.ofReal C * ENNReal.ofReal
      ((n : ℝ) * (∫ j, (f n j) ^ 2 ∂(ν n).toMeasure) / (ε / 3) ^ 2) ≠ ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hvarnonneg : 0 ≤ (n : ℝ) * (∫ j, (f n j) ^ 2 ∂(ν n).toMeasure) / (ε / 3) ^ 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
      (sq_nonneg _)
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal hvarnonneg] at hreal
  change (W {p | ε < dist (bdSquareBlockSum (f n) p.val) c}).toReal ≤ _
  exact hreal

end CriticalGaussianBoundary
end BGW.Probability.BridgeConvergence
