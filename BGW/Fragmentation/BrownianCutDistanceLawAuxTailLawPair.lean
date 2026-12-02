/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxInput

/-!
# The scalar Cayley limit with sampling with replacement
-/

@[expose] public section

namespace BGW.Fragmentation.BrownianCutDistanceLaw

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open scoped ENNReal NNReal BigOperators BGW.Combinatorics.CayleyPairDistance

noncomputable section

private def uniformVertex (n : ℕ) : Measure (Fin n) :=
  Measure.uniformOfFinset Finset.univ

private theorem isProbabilityMeasure_uniformVertex {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (uniformVertex n) := by
  constructor
  unfold uniformVertex
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top _)

private theorem map_pair_pi {A I : Type*} [MeasurableSpace A] [Fintype I] (μ : Measure A)
    [IsProbabilityMeasure μ] {a b : I} (hab : a ≠ b) :
    (Measure.pi (fun _ : I => μ)).map (fun z => (z a, z b)) = μ.prod μ := by
  have h : iIndepFun (fun (i : I) (z : I → A) => z i) (Measure.pi (fun _ : I => μ)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  rw [(h.indepFun hab).map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
    (measurable_pi_apply b).aemeasurable,
    (measurePreserving_eval (fun _ : I => μ) a).map_eq,
    (measurePreserving_eval (fun _ : I => μ) b).map_eq]

private theorem map_cayleyIID_pair {n m : ℕ} (hn : 0 < n) {a b : Fin m} (hab : a ≠ b) :
    (cayleyMarkedInputMeasure n m).map (fun z => (z.1, z.2.1 a, z.2.1 b)) =
      (uniformCayleyLaw n).prod ((uniformVertex n).prod (uniformVertex n)) := by
  let U := uniformVertex n
  let := isProbabilityMeasure_uniformVertex hn
  have hr : 0 < 1 / Real.sqrt (n : ℝ) := by positivity
  let := isProbabilityMeasure_cayleyClockSourceLaw n hr
  let f := fun z : Fin m → Fin n => (z a, z b)
  have hf : Measurable f := measurable_of_countable _
  change ((uniformCayleyLaw n).prod
      ((Measure.pi (fun _ : Fin m => U)).prod (cayleyClockSourceLaw n (1 / Real.sqrt n)))).map
      (Prod.map id (f ∘ Prod.fst)) = _
  rw [← Measure.map_prod_map _ _ measurable_id (hf.comp measurable_fst), Measure.map_id,
    ← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
    map_pair_pi U hab]

private theorem distinct_pair_law {n : ℕ} {a b : Fin (n + 2)}
    (hab : a ≠ b) :
    scaledCayleyPairDistanceLaw (n + 2) a b =
      scaledCayleyPairDistanceLaw (n + 2) 0 1 := by
  simp only [scaledCayleyPairDistanceLaw_eq_map,
    cayleyPairDistanceLaw_eq_sum (by omega : 2 ≤ n + 2) a b hab,
    cayleyPairDistanceLaw_eq_sum (by omega : 2 ≤ n + 2) 0 1 (by simp)]

private theorem cayleyIID_survival (n m : ℕ) {a b : Fin m} (hab : a ≠ b)
    (x : ℝ) (hx : 0 ≤ x) :
    (((cayleyMarkedInputLaw (by omega : 0 < n + 2) m).map
      (fun z => cayleyIIDInputMatrix z a b)).toMeasure).real (Ioi x) =
      (1 - 1 / (n + 2 : ℝ)) * (scaledCayleyPairDistanceLaw (n + 2) 0 1).real (Ioi x) := by
  classical
  let N := n + 2
  let U := uniformVertex N
  let μ := uniformCayleyLaw N
  let d := fun z : LabelledTree N × (Fin N × Fin N) =>
    scaledCayleyDistance z.1 z.2.1 z.2.2
  let F := fun z : CayleyMarkedInput N m => (z.1, z.2.1 a, z.2.1 b)
  have hF : Measurable F := measurable_fst.prodMk
    (((measurable_pi_apply a).prodMk (measurable_pi_apply b)).comp measurable_snd.fst)
  let := isProbabilityMeasure_uniformCayleyLaw (by omega : 1 ≤ N)
  let := isProbabilityMeasure_uniformVertex (by omega : 0 < N)
  have hpair (i j : Fin N) (hij : i ≠ j) :
      scaledCayleyPairDistanceLaw N i j = scaledCayleyPairDistanceLaw N 0 1 := by
    exact distinct_pair_law (n := n) hij
  let q := scaledCayleyPairDistanceLaw N 0 1 (Ioi x)
  have hmass (i j : Fin N) :
      μ ((fun T => scaledCayleyDistance T i j) ⁻¹' Ioi x) = if i = j then 0 else q := by
    by_cases h : i = j
    · subst j
      simp [scaledCayleyDistance, preimage, not_lt.mpr hx]
    · rw [ite_eq_right h, ← Measure.map_apply (measurable_of_countable _) measurableSet_Ioi,
        show μ.map (fun T => scaledCayleyDistance T i j) =
          scaledCayleyPairDistanceLaw N i j from rfl, hpair i j h]
  change ((cayleyMarkedInputMeasure N m).map (d ∘ F)).real _ = _
  rw [measureReal_def, ← Measure.map_map (measurable_of_countable d) hF,
    map_cayleyIID_pair (by omega : 0 < N) hab, Measure.map_apply (measurable_of_countable d)
    measurableSet_Ioi, Measure.prod_apply_symm ((measurable_of_countable d) measurableSet_Ioi),
    lintegral_fintype, Fintype.sum_prod_type]
  have hw (i j : Fin N) : (U.prod U) {(i, j)} = (N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹ := by
    rw [← singleton_prod_singleton, Measure.prod_prod]
    simp [U, uniformVertex, Measure.uniformOfFinset_apply_singleton]
  change (∑ i : Fin N, ∑ j : Fin N,
    μ ((fun T => scaledCayleyDistance T i j) ⁻¹' Ioi x) * (U.prod U) {(i, j)}).toReal = _
  simp only [hmass, hw]
  have hsum (i : Fin N) :
      (∑ j : Fin N, (if i = j then 0 else q) * ((N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹)) =
        ((N - 1 : ℕ) : ℝ≥0∞) * (q * ((N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [ite_true, zero_mul, add_zero]
    rw [Finset.sum_congr rfl (fun j hj => by
      rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]), Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hN : 1 ≤ N := by omega
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNcast : (N : ℝ) = (n : ℝ) + 2 := by simp [N]
  rw [Nat.cast_sub hN, Nat.cast_one, ← hNcast]
  change (N : ℝ) * (((N : ℝ) - 1) * (q.toReal * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹))) =
    (1 - 1 / (N : ℝ)) * q.toReal
  field_simp

/-- Every distinct pair of iid Cayley input slots has the Rayleigh survival limit. -/
theorem tendsto_cayleyIID_pair_survival (m : ℕ) {a b : Fin m} (hab : a ≠ b)
    (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (((cayleyMarkedInputLaw (by omega : 0 < n + 2) m).map
      (fun z => cayleyIIDInputMatrix z a b)).toMeasure).real (Ioi x))
      atTop (𝓝 (Real.exp (-x ^ 2 / 2))) := by
  have hN : Tendsto (fun n : ℕ => (n + 2 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R := ℝ))
  have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hN
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (hone.sub hzero).mul (tendsto_cayleyPairDistance_rayleigh x hx)
  have hl : Tendsto (fun n : ℕ => (1 - 1 / (n + 2 : ℝ)) *
      (scaledCayleyPairDistanceLaw (n + 2) 0 1 {y | x < y}).toReal) atTop
      (𝓝 (Real.exp (-x ^ 2 / 2))) := by simpa only [sub_zero, one_mul] using h
  refine hl.congr fun n => ?_
  have hI : {y : ℝ | x < y} = Ioi x := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
  rw [cayleyIID_survival n m hab x hx, measureReal_def, hI]

end

end BGW.Fragmentation.BrownianCutDistanceLaw
