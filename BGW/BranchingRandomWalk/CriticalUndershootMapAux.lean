/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.KilledRenewal
import BGW.Probability.ExponentialResidual

/-!
# Auxiliary first-descent decomposition

Finite position prefixes are separated from the next increment for a walk with a
double-exponential step law. The resulting restricted undershoot laws are scalar multiples of
one exponential law.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The event that the first strict-negative entrance occurs at time `n + 1`. -/
public def criticalAuxEntrance (x : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {ξ | firstNegative (walkPositions x ξ) = ((n + 1 : ℕ) : ℕ∞)}

/-- The event that the walk stays nonnegative through time `n`. -/
private def criticalAuxSurvival (x : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {ξ | ∀ k ≤ n, 0 ≤ walkPositions x ξ k}

/-- The finite vector of walk positions through time `n`. -/
private def criticalAuxPositionPrefix (x : ℝ) (n : ℕ) (ξ : ℕ → ℝ) :
    Fin (n + 1) → ℝ :=
  fun k => walkPositions x ξ k

/-- The first-negative hitting time is measurable in the increment sequence. -/
private theorem measurable_criticalAuxFirstNegative (x : ℝ) :
    Measurable (fun ξ : ℕ → ℝ => firstNegative (walkPositions x ξ)) := by
  let f : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    Filtration.const ℕ inferInstance le_rfl
  have hτ : IsStoppingTime f (fun ξ : ℕ → ℝ => firstNegative (walkPositions x ξ)) := by
    apply MeasureTheory.Adapted.isStoppingTime_hittingAfter
      (s := Set.Iio (0 : ℝ)) (hu := fun n => measurable_walkPositions x n)
    exact measurableSet_Iio
  apply ENat.measurable_iff.mpr
  intro n
  exact hτ.measurableSet_eq n

/-- Entrance events are measurable. -/
public theorem measurableSet_criticalAuxEntrance (x : ℝ) (n : ℕ) :
    MeasurableSet (criticalAuxEntrance x n) :=
  measurable_criticalAuxFirstNegative x (measurableSet_singleton _)

/-- Finite survival events are measurable. -/
private theorem measurableSet_criticalAuxSurvival (x : ℝ) (n : ℕ) :
    MeasurableSet (criticalAuxSurvival x n) := by
  have hm : MeasurableSet (⋂ (k : ℕ), ⋂ (_ : k ≤ n),
      {ξ : ℕ → ℝ | 0 ≤ walkPositions x ξ k}) :=
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (measurable_walkPositions x k)
  convert hm using 1
  ext ξ
  simp [criticalAuxSurvival]

/-- The finite position vector is measurable. -/
private theorem measurable_criticalAuxPositionPrefix (x : ℝ) (n : ℕ) :
    Measurable (criticalAuxPositionPrefix x n) := by
  apply Measurable.of_eval
  intro k
  exact measurable_walkPositions x k

private theorem firstNegative_eq_natCast_aux (S : ℕ → ℝ) (n : ℕ) :
    firstNegative S = (n : ℕ∞) ↔ S n < 0 ∧ ∀ k < n, 0 ≤ S k := by
  change MeasureTheory.hittingAfter (fun k (_ : Unit) => S k) (Set.Iio 0) 0 () = _ ↔ _
  constructor
  · intro h
    have hle := (MeasureTheory.hittingAfter_le_iff (u := fun k (_ : Unit) => S k)
      (s := Set.Iio (0 : ℝ)) (n := 0) (i := n) (ω := ())).mp h.le
    obtain ⟨j, ⟨_, hjn⟩, hj⟩ := hle
    have hjn' : j = n := by
      by_contra hne
      have hprior : 0 ≤ S j := by
        by_contra! hbad
        have hlej := MeasureTheory.hittingAfter_le_of_mem
          (u := fun k (_ : Unit) => S k) (s := Set.Iio (0 : ℝ)) (n := 0) (i := j)
          (ω := ()) (Nat.zero_le j) hbad
        rw [h] at hlej
        have hlej_nat : n ≤ j := WithTop.coe_le_coe.mp hlej
        exact (not_le_of_gt (by omega : j < n)) hlej_nat
      exact (not_lt_of_ge hprior) (by simpa using hj)
    subst j
    refine ⟨hj, fun k hk => ?_⟩
    by_contra! hbad
    have hlek := MeasureTheory.hittingAfter_le_of_mem
      (u := fun k (_ : Unit) => S k) (s := Set.Iio (0 : ℝ)) (n := 0) (i := k)
      (ω := ()) (Nat.zero_le k) hbad
    rw [h] at hlek
    have hlek_nat : n ≤ k := WithTop.coe_le_coe.mp hlek
    exact (not_le_of_gt hk) hlek_nat
  · rintro ⟨hn, hprior⟩
    apply le_antisymm
    · exact MeasureTheory.hittingAfter_le_of_mem
        (u := fun k (_ : Unit) => S k) (s := Set.Iio (0 : ℝ)) (n := 0) (i := n)
        (ω := ()) (Nat.zero_le n) hn
    · by_contra! hlt
      have hlt' : MeasureTheory.hittingAfter (fun k (_ : Unit) => S k) (Set.Iio 0) 0 () <
          (n : WithTop ℕ) := lt_of_not_ge hlt
      obtain ⟨j, ⟨_, hjn⟩, hj⟩ :=
        (MeasureTheory.hittingAfter_lt_iff (u := fun k (_ : Unit) => S k)
          (s := Set.Iio (0 : ℝ)) (n := 0) (i := n) (ω := ())).mp hlt'
      have hjn' : j < n := by exact_mod_cast hjn
      exact (not_lt_of_ge (hprior j hjn')) (by simpa using hj)

/-- Membership in the entrance event is the specified first-negative entrance time. -/
public theorem mem_criticalAuxEntrance_iff_firstNegative (x : ℝ) (n : ℕ) (ξ : ℕ → ℝ) :
    ξ ∈ criticalAuxEntrance x n ↔
      firstNegative (walkPositions x ξ) = ((n + 1 : ℕ) : ℕ∞) := Iff.rfl

/-- A first entrance at `n + 1` is a nonnegative prefix followed by a negative position. -/
public theorem mem_criticalAuxEntrance_iff (x : ℝ) (n : ℕ) (ξ : ℕ → ℝ) :
    ξ ∈ criticalAuxEntrance x n ↔ (∀ k ≤ n, 0 ≤ walkPositions x ξ k) ∧
      walkPositions x ξ (n + 1) < 0 := by
  rw [criticalAuxEntrance]
  change firstNegative (walkPositions x ξ) = ((n + 1 : ℕ) : ℕ∞) ↔ _
  rw [firstNegative_eq_natCast_aux]
  constructor
  · rintro ⟨hneg, hprior⟩
    exact ⟨fun k hk => hprior k (by omega), by simpa using hneg⟩
  · rintro ⟨hprior, hneg⟩
    exact ⟨by simpa using hneg, fun k hk => hprior k (by omega)⟩

private theorem measurable_finPartialSum {n : ℕ} (k : Fin (n + 1)) :
    Measurable (fun v : Fin n → ℝ => Fin.partialSum v k) := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [show (fun v : Fin n → ℝ => Fin.partialSum v k.succ) =
      (fun v => Fin.partialSum v k.castSucc) + (fun v => v k) by
        funext v
        exact Fin.partialSum_succ v k]
    exact ih.add (measurable_pi_apply k)

private theorem positionPrefix_comp (x : ℝ) (n : ℕ) (ξ : ℕ → ℝ) :
    (fun k : Fin (n + 1) => x + Fin.partialSum
      (BGW.Probability.RealWalk.prefixVec n ξ) k) = criticalAuxPositionPrefix x n ξ := by
  funext k
  simp only [criticalAuxPositionPrefix]
  induction k using Fin.induction with
  | zero => simp [walkPositions,
      BGW.Probability.RealWalk.partialSum]
  | succ k ih =>
    rw [Fin.partialSum_succ]
    simp only [Fin.val_succ]
    change x + (Fin.partialSum (BGW.Probability.RealWalk.prefixVec n ξ) k.castSucc +
      ξ k.val) = walkPositions x ξ (k.val + 1)
    rw [walkPositions_succ]
    rw [← add_assoc, ih, Fin.val_castSucc]

private theorem indep_positionPrefix_next (ν : ProbabilityMeasure ℝ) (x : ℝ) (n : ℕ) :
    IndepFun (criticalAuxPositionPrefix x n) (fun ξ : ℕ → ℝ => ξ n)
      (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)) := by
  have h := (BGW.Probability.RealWalk.indepFun_prefix_suffix ν n 1).comp
    (φ := fun v => fun k : Fin (n + 1) => x + Fin.partialSum v k)
    (ψ := fun w : Fin 1 → ℝ => w 0)
    (Measurable.of_eval fun k => measurable_const.add (measurable_finPartialSum k))
    (measurable_pi_apply (0 : Fin 1) : Measurable (fun w : Fin 1 → ℝ => w 0))
  have hfirst : (fun ξ => fun k : Fin (n + 1) => x +
      Fin.partialSum (BGW.Probability.RealWalk.prefixVec n ξ) k) =
    criticalAuxPositionPrefix x n := by
    funext ξ
    exact positionPrefix_comp x n ξ
  have hsecond : (fun ξ : ℕ → ℝ =>
      BGW.Probability.RealWalk.blockVec n 1 ξ 0) = fun ξ => ξ n := by
    funext ξ
    simp [BGW.Probability.RealWalk.blockVec]
  simpa only [Function.comp_def, hfirst, hsecond] using h

private theorem lintegral_neg_eq_self_aux (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (-x) ∂volume) = ∫⁻ x, f x ∂volume := by
  nth_rewrite 2 [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  rw [lintegral_map hf (by fun_prop)]

private theorem doubleExp_neg_law_aux (c a : ℝ) (hc : 0 ≤ c) (ha : 0 < a) :
    ((volume.withDensity fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|))).restrict
      (Set.Iio 0)).map Neg.neg = ENNReal.ofReal (c / a) • expMeasure a := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg measurable_neg, restrict_withDensity measurableSet_Iio,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (show Measurable (fun t : ℝ => g (-t)) from by fun_prop),
    lintegral_smul_measure]
  rw [← lintegral_indicator (measurableSet_Iio : MeasurableSet (Set.Iio (0 : ℝ)))]
  have hF : Measurable ((Set.Iio (0 : ℝ)).indicator
      ((fun t : ℝ => ENNReal.ofReal (c * Real.exp (-a * |t|))) *
        fun t : ℝ => g (-t))) := by
    exact (((by fun_prop : Measurable (fun t : ℝ => c * Real.exp (-a * |t|))).ennreal_ofReal.mul
      (hg.comp measurable_neg)).indicator measurableSet_Iio)
  rw [← lintegral_neg_eq_self_aux _ hF]
  conv_rhs => rw [show expMeasure a =
    volume.withDensity (exponentialPDF a) from rfl]
  rw [lintegral_withDensity_eq_lintegral_mul volume
    (BGW.Probability.measurable_exponentialPDF a) hg]
  rw [smul_eq_mul, ← lintegral_const_mul _
    ((BGW.Probability.measurable_exponentialPDF a).mul hg)]
  apply lintegral_congr_ae
  filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬u ≠ 0} = 0)] with u hu0
  by_cases hu : 0 < u
  · have hneg : -u < 0 := neg_lt_zero.mpr hu
    simp only [Set.indicator, hneg, ↓reduceIte, Set.mem_Iio, neg_neg, abs_neg,
      abs_of_pos hu, exponentialPDF_of_nonneg hu.le, Pi.mul_apply]
    have hreal : c / a * (a * Real.exp (-a * u)) = c * Real.exp (-a * u) := by
      field_simp [ha.ne']
    rw [← hreal, ENNReal.ofReal_mul (div_nonneg hc ha.le),
      show -(a * u) = -a * u by ring, ENNReal.ofReal_mul ha.le, mul_assoc]
  · have hpos : 0 ≤ -u := by linarith
    simp only [Set.indicator, Set.mem_Iio, show ¬(-u < 0) from by linarith, ↓reduceIte,
      Pi.mul_apply, exponentialPDF_of_neg
        (lt_of_le_of_ne (le_of_not_gt hu) hu0), zero_mul, mul_zero]

private theorem doubleExp_residual_law_aux (c a z : ℝ) (hc : 0 ≤ c) (ha : 0 < a)
    (hz : 0 ≤ z) :
    ((volume.withDensity fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|))).restrict
      (Set.Iio (-z))).map (fun t => -t - z) =
        ENNReal.ofReal ((c / a) * Real.exp (-(a * z))) •
          expMeasure a := by
  let q : ℝ≥0∞ := ENNReal.ofReal (c / a)
  have hbase := doubleExp_neg_law_aux c a hc ha
  have hrestrict :
      ((volume.withDensity fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|))).restrict
        (Set.Iio (-z))).map Neg.neg =
          q • (expMeasure a).restrict (Set.Ioi z) := by
    calc
      _ = (((volume.withDensity fun u : ℝ => ENNReal.ofReal
          (c * Real.exp (-a * |u|))).restrict (Set.Iio 0)).map Neg.neg).restrict
          (Set.Ioi z) := by
        apply Measure.ext
        intro A hA
        calc
          _ = (volume.withDensity fun u : ℝ => ENNReal.ofReal
              (c * Real.exp (-a * |u|))) (Neg.neg ⁻¹' A ∩ Set.Iio (-z)) := by
            rw [Measure.map_apply measurable_neg hA,
              Measure.restrict_apply (measurable_neg hA)]
          _ = (volume.withDensity fun u : ℝ => ENNReal.ofReal
              (c * Real.exp (-a * |u|)))
              (Neg.neg ⁻¹' (A ∩ Set.Ioi z) ∩ Set.Iio 0) := by
            congr 1
            ext t
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
            constructor
            · rintro ⟨htA, ht⟩
              exact ⟨⟨htA, by linarith⟩, by linarith⟩
            · rintro ⟨⟨htA, ht⟩, ht0⟩
              exact ⟨htA, by linarith⟩
          _ = _ := by
            rw [Measure.restrict_apply hA,
              Measure.map_apply measurable_neg (hA.inter measurableSet_Ioi),
              Measure.restrict_apply (measurable_neg (hA.inter measurableSet_Ioi))]
      _ = q • (expMeasure a).restrict (Set.Ioi z) := by
        rw [hbase, Measure.restrict_smul]
  calc
    _ = (((volume.withDensity fun u : ℝ => ENNReal.ofReal
        (c * Real.exp (-a * |u|))).restrict (Set.Iio (-z))).map Neg.neg).map
        (fun u => u - z) := by
      rw [Measure.map_map (by fun_prop) measurable_neg]
      rfl
    _ = (q • (expMeasure a).restrict (Set.Ioi z)).map
        (fun u => u - z) := by rw [hrestrict]
    _ = q • ((expMeasure a).restrict (Set.Ioi z)).map
        (fun u => u - z) := by rw [Measure.map_smul _ (by fun_prop)]
    _ = q • (ENNReal.ofReal (Real.exp (-(a * z))) • expMeasure a) := by
      rw [BGW.Probability.exponential_residual_law ha hz]
    _ = _ := by
      dsimp [q]
      rw [smul_smul, ← ENNReal.ofReal_mul (div_nonneg hc ha.le)]

/-- Exponential residual mass after a descent from height `z`. -/
private def criticalAuxWeight (c a z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((c / a) * Real.exp (-(a * z)))

/-- Total exponential residual weight carried by a surviving finite prefix. -/
public def criticalAuxMass (ν : ProbabilityMeasure ℝ) (c a x : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ z, criticalAuxWeight c a (z (Fin.last n))
    ∂((BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)).restrict
      (criticalAuxSurvival x n)).map (criticalAuxPositionPrefix x n)

private theorem map_pair_restrict_survival (ν : ProbabilityMeasure ℝ) (x : ℝ) (n : ℕ) :
    ((BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)).restrict
        (criticalAuxSurvival x n)).map
      (fun ξ => (criticalAuxPositionPrefix x n ξ, ξ n)) =
        (((BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)).restrict
          (criticalAuxSurvival x n)).map (criticalAuxPositionPrefix x n)).prod
            (ν : Measure ℝ) := by
  let P : Measure (ℕ → ℝ) := BGW.Probability.RealWalk.iidLaw ν
  let X : (ℕ → ℝ) → (Fin (n + 1) → ℝ) := criticalAuxPositionPrefix x n
  let B : Set (Fin (n + 1) → ℝ) := {v | ∀ k, 0 ≤ v k}
  have hX : Measurable X := measurable_criticalAuxPositionPrefix x n
  have hU : Measurable (fun ξ : ℕ → ℝ => ξ n) := measurable_pi_apply n
  have hB : MeasurableSet B := by
    have heq : B = ⋂ k : Fin (n + 1), {v | 0 ≤ v k} := by
      ext v
      simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun k =>
      measurableSet_le measurable_const (measurable_pi_apply k)
  have hpre : (fun ξ => (X ξ, ξ n)) ⁻¹' (B ×ˢ Set.univ) =
      criticalAuxSurvival x n := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    change (∀ k : Fin (n + 1), 0 ≤ walkPositions x ξ k) ↔ _
    constructor
    · intro h k hk
      exact h ⟨k, by omega⟩
    · intro h k
      exact h k (Nat.le_of_lt_succ k.isLt)
  have hpreX : X ⁻¹' B = criticalAuxSurvival x n := by
    ext ξ
    change (∀ k : Fin (n + 1), 0 ≤ walkPositions x ξ k) ↔ _
    constructor
    · intro h k hk
      exact h ⟨k, by omega⟩
    · intro h k
      exact h k (Nat.le_of_lt_succ k.isLt)
  have hind := indep_positionPrefix_next ν x n
  have hjoint := hind.map_prod_eq_prod_map_map hX.aemeasurable hU.aemeasurable
  change P.map (fun ξ => (X ξ, ξ n)) =
    (P.map X).prod (P.map fun ξ : ℕ → ℝ => ξ n) at hjoint
  have hmapU : P.map (fun ξ : ℕ → ℝ => ξ n) = (ν : Measure ℝ) := by
    dsimp [P]
    exact BGW.Probability.RealWalk.map_coord ν n
  let _ : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  change (P.restrict (criticalAuxSurvival x n)).map (fun ξ => (X ξ, ξ n)) = _
  calc
    _ = (P.map (fun ξ => (X ξ, ξ n))).restrict (B ×ˢ Set.univ) := by
      rw [Measure.restrict_map (hX.prodMk hU) (hB.prod MeasurableSet.univ), hpre]
    _ = ((P.map X).prod (P.map fun ξ : ℕ → ℝ => ξ n)).restrict
        (B ×ˢ Set.univ) := by rw [hjoint]
    _ = ((P.map X).restrict B).prod (ν : Measure ℝ) := by
      rw [Measure.restrict_prod_eq_prod_univ, hmapU]
    _ = _ := by rw [Measure.restrict_map hX hB, hpreX]

private theorem map_restrict_entrance (ν : ProbabilityMeasure ℝ) (c a x : ℝ)
    (hc : 0 ≤ c) (ha : 0 < a)
    (hν : (ν : Measure ℝ) = volume.withDensity
      (fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|)))) (n : ℕ) :
    ((BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)).restrict
        (criticalAuxEntrance x n)).map
      (fun ξ => -walkPositions x ξ (n + 1)) =
        criticalAuxMass ν c a x n • expMeasure a := by
  let P : Measure (ℕ → ℝ) := BGW.Probability.RealWalk.iidLaw ν
  let A : Set (ℕ → ℝ) := criticalAuxSurvival x n
  let E : Set (ℕ → ℝ) := criticalAuxEntrance x n
  let X : (ℕ → ℝ) → (Fin (n + 1) → ℝ) := criticalAuxPositionPrefix x n
  let μ : Measure (Fin (n + 1) → ℝ) := (P.restrict A).map X
  have hA : MeasurableSet A := measurableSet_criticalAuxSurvival x n
  have hE : MeasurableSet E := measurableSet_criticalAuxEntrance x n
  have hX : Measurable X := measurable_criticalAuxPositionPrefix x n
  have hFwalk : Measurable (fun ξ : ℕ → ℝ => -walkPositions x ξ (n + 1)) :=
    (measurable_walkPositions x (n + 1)).neg
  apply Measure.ext_of_lintegral
  intro g hg
  let H : ((Fin (n + 1) → ℝ) × ℝ) → ℝ≥0∞ := fun p =>
    if p.1 (Fin.last n) + p.2 < 0 then g (-(p.1 (Fin.last n) + p.2)) else 0
  have hH : Measurable H := by
    apply Measurable.ite
    · exact measurableSet_lt
        ((measurable_pi_apply (Fin.last n)).comp measurable_fst |>.add measurable_snd)
        measurable_const
    · exact hg.comp (((measurable_pi_apply (Fin.last n)).comp measurable_fst).add
        measurable_snd).neg
    · exact measurable_const
  have hinner (z : Fin (n + 1) → ℝ) (hz : 0 ≤ z (Fin.last n)) :
      (∫⁻ u, H (z, u) ∂(ν : Measure ℝ)) =
        criticalAuxWeight c a (z (Fin.last n)) * ∫⁻ y, g y ∂expMeasure a := by
    calc
      _ = ∫⁻ u in Set.Iio (-z (Fin.last n)),
          g (-u - z (Fin.last n)) ∂(ν : Measure ℝ) := by
        rw [← lintegral_indicator measurableSet_Iio]
        apply lintegral_congr
        intro u
        by_cases hu : z (Fin.last n) + u < 0
        · have hu' : u < -z (Fin.last n) := by linarith
          simp only [H, hu, Set.indicator, Set.mem_Iio, hu', ↓reduceIte]
          congr 1
          ring
        · have hu' : ¬u < -z (Fin.last n) := by linarith
          simp [H, hu, hu']
      _ = ∫⁻ y, g y ∂(((ν : Measure ℝ).restrict
          (Set.Iio (-z (Fin.last n)))).map (fun u => -u - z (Fin.last n))) :=
        (lintegral_map hg (by fun_prop)).symm
      _ = _ := by
        rw [hν, doubleExp_residual_law_aux c a (z (Fin.last n)) hc ha hz,
          lintegral_smul_measure, smul_eq_mul, criticalAuxWeight]
  have hnonneg : ∀ᵐ z ∂μ, 0 ≤ z (Fin.last n) := by
    dsimp [μ]
    rw [ae_map_iff hX.aemeasurable
      (measurableSet_le measurable_const (measurable_pi_apply (Fin.last n)))]
    filter_upwards [ae_restrict_mem hA] with ξ hξ
    exact hξ n le_rfl
  have hweighted : Measurable (fun z : Fin (n + 1) → ℝ =>
      criticalAuxWeight c a (z (Fin.last n))) := by
    unfold criticalAuxWeight
    fun_prop
  change (∫⁻ y, g y ∂(P.restrict E).map (fun ξ => -walkPositions x ξ (n + 1))) = _
  rw [lintegral_map hg hFwalk]
  calc
    _ = ∫⁻ ξ in A, H (X ξ, ξ n) ∂P := by
      rw [← lintegral_indicator hE, ← lintegral_indicator hA]
      apply lintegral_congr
      intro ξ
      by_cases hξA : ξ ∈ A
      · by_cases hneg : walkPositions x ξ (n + 1) < 0
        · have hξE : ξ ∈ E := (mem_criticalAuxEntrance_iff x n ξ).mpr ⟨hξA, hneg⟩
          simp only [Set.indicator_of_mem hξE, Set.indicator_of_mem hξA]
          rw [walkPositions_succ] at hneg ⊢
          simp only [H, X, criticalAuxPositionPrefix, Fin.last, hneg, ↓reduceIte]
        · have hξE : ξ ∉ E := by
            intro h
            exact hneg ((mem_criticalAuxEntrance_iff x n ξ).mp h).2
          have hneg' : ¬walkPositions x ξ n + ξ n < 0 := by
            rwa [← walkPositions_succ]
          simp [hξE, hξA, H, X, criticalAuxPositionPrefix, hneg']
      · have hξE : ξ ∉ E := by
            intro h
            exact hξA ((mem_criticalAuxEntrance_iff x n ξ).mp h).1
        simp [hξE, hξA]
    _ = ∫⁻ p, H p ∂(P.restrict A).map (fun ξ => (X ξ, ξ n)) := by
      rw [lintegral_map hH (hX.prodMk (measurable_pi_apply n))]
    _ = ∫⁻ p, H p ∂μ.prod (ν : Measure ℝ) := by
      rw [map_pair_restrict_survival]
    _ = ∫⁻ z, ∫⁻ u, H (z, u) ∂(ν : Measure ℝ) ∂μ :=
      lintegral_prod H hH.aemeasurable
    _ = ∫⁻ z, criticalAuxWeight c a (z (Fin.last n)) *
        (∫⁻ y, g y ∂expMeasure a) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hnonneg] with z hz
      exact hinner z hz
    _ = criticalAuxMass ν c a x n * ∫⁻ y, g y ∂expMeasure a := by
      rw [lintegral_mul_const _ hweighted]
      dsimp [criticalAuxMass, μ, P, A, X]
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

private theorem indep_positionNext_shift (ν : ProbabilityMeasure ℝ) (x : ℝ) (n : ℕ) :
    IndepFun (fun ξ => (criticalAuxPositionPrefix x n ξ, ξ n))
      (BGW.Probability.RealWalk.shift (n + 1))
      (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)) := by
  have h := (BGW.Probability.RealWalk.indepFun_prefix_shift ν (n + 1)).comp
    (φ := fun v : Fin (n + 1) → ℝ =>
      ((fun k : Fin (n + 1) => x + Fin.partialSum
        (fun i : Fin n => v i.castSucc) k), v (Fin.last n)))
    (ψ := fun w => w)
    (by
      apply Measurable.prodMk
      · exact Measurable.of_eval fun k => measurable_const.add
          ((measurable_finPartialSum k).comp (Measurable.of_eval fun i =>
            measurable_pi_apply i.castSucc))
      · exact (measurable_pi_apply (Fin.last n) :
          Measurable (fun v : Fin (n + 1) → ℝ => v (Fin.last n))))
    measurable_id
  have heq : (fun ξ => ((fun k : Fin (n + 1) => x + Fin.partialSum
      (fun i : Fin n => BGW.Probability.RealWalk.prefixVec (n + 1) ξ i.castSucc) k),
      BGW.Probability.RealWalk.prefixVec (n + 1) ξ (Fin.last n))) =
      (fun ξ => (criticalAuxPositionPrefix x n ξ, ξ n)) := by
    funext ξ
    apply Prod.ext
    · funext k
      change x + Fin.partialSum (fun i : Fin n =>
        BGW.Probability.RealWalk.prefixVec (n + 1) ξ i.castSucc) k = _
      have hvec : (fun i : Fin n =>
          BGW.Probability.RealWalk.prefixVec (n + 1) ξ i.castSucc) =
          BGW.Probability.RealWalk.prefixVec n ξ := rfl
      rw [hvec]
      exact congrFun (positionPrefix_comp x n ξ) k
    · rfl
  simpa only [Function.comp_def, id_eq, heq] using h

private theorem map_triple_restrict_survival (ν : ProbabilityMeasure ℝ) (x : ℝ) (n : ℕ) :
    ((BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)).restrict
        (criticalAuxSurvival x n)).map
      (fun ξ => ((criticalAuxPositionPrefix x n ξ, ξ n),
        BGW.Probability.RealWalk.shift (n + 1) ξ)) =
      ((((BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)).restrict
        (criticalAuxSurvival x n)).map (criticalAuxPositionPrefix x n)).prod
          (ν : Measure ℝ)).prod
        (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)) := by
  let P : Measure (ℕ → ℝ) := BGW.Probability.RealWalk.iidLaw ν
  let X : (ℕ → ℝ) → (Fin (n + 1) → ℝ) := criticalAuxPositionPrefix x n
  let W : (ℕ → ℝ) → ((Fin (n + 1) → ℝ) × ℝ) := fun ξ => (X ξ, ξ n)
  let T : (ℕ → ℝ) → (ℕ → ℝ) := BGW.Probability.RealWalk.shift (n + 1)
  let B : Set (Fin (n + 1) → ℝ) := {v | ∀ k, 0 ≤ v k}
  have hX : Measurable X := measurable_criticalAuxPositionPrefix x n
  have hU : Measurable (fun ξ : ℕ → ℝ => ξ n) := measurable_pi_apply n
  have hW : Measurable W := hX.prodMk hU
  have hT : Measurable T := BGW.Probability.RealWalk.measurable_shift (n + 1)
  have hB : MeasurableSet B := by
    have heq : B = ⋂ k : Fin (n + 1), {v | 0 ≤ v k} := by
      ext v
      simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun k =>
      measurableSet_le measurable_const (measurable_pi_apply k)
  have hpre : (fun ξ => (W ξ, T ξ)) ⁻¹' ((B ×ˢ Set.univ) ×ˢ Set.univ) =
      criticalAuxSurvival x n := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    change (∀ k : Fin (n + 1), 0 ≤ walkPositions x ξ k) ↔ _
    constructor
    · intro h k hk
      exact h ⟨k, by omega⟩
    · intro h k
      exact h k (Nat.le_of_lt_succ k.isLt)
  have hpreW : W ⁻¹' (B ×ˢ Set.univ) = criticalAuxSurvival x n := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    change (∀ k : Fin (n + 1), 0 ≤ walkPositions x ξ k) ↔ _
    constructor
    · intro h k hk
      exact h ⟨k, by omega⟩
    · intro h k
      exact h k (Nat.le_of_lt_succ k.isLt)
  have hind := indep_positionNext_shift ν x n
  have hjoint := hind.map_prod_eq_prod_map_map hW.aemeasurable hT.aemeasurable
  change P.map (fun ξ => (W ξ, T ξ)) = (P.map W).prod (P.map T) at hjoint
  have hmapT : P.map T = P := by
    dsimp [P, T]
    exact BGW.Probability.RealWalk.iidLaw_map_shift ν (n + 1)
  have hmapW : P.map W = (P.map X).prod (ν : Measure ℝ) := by
    have h := (indep_positionPrefix_next ν x n).map_prod_eq_prod_map_map
      hX.aemeasurable hU.aemeasurable
    change P.map W = (P.map X).prod (P.map fun ξ : ℕ → ℝ => ξ n) at h
    rw [h]
    congr 1
    dsimp [P]
    exact BGW.Probability.RealWalk.map_coord ν n
  let _ : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  change (P.restrict (criticalAuxSurvival x n)).map (fun ξ => (W ξ, T ξ)) = _
  calc
    _ = (P.map (fun ξ => (W ξ, T ξ))).restrict ((B ×ˢ Set.univ) ×ˢ Set.univ) := by
      rw [Measure.restrict_map (hW.prodMk hT)
        ((hB.prod MeasurableSet.univ).prod MeasurableSet.univ), hpre]
    _ = ((P.map W).prod P).restrict ((B ×ˢ Set.univ) ×ˢ Set.univ) := by
      rw [hjoint, hmapT]
    _ = ((P.map W).restrict (B ×ˢ Set.univ)).prod P := by
      rw [Measure.restrict_prod_eq_prod_univ]
    _ = (((P.map X).prod (ν : Measure ℝ)).restrict
        (B ×ˢ Set.univ)).prod P := by rw [hmapW]
    _ = (((P.map X).restrict B).prod (ν : Measure ℝ)).prod P := by
      rw [← Measure.restrict_prod_eq_prod_univ]
    _ = _ := by
      rw [Measure.restrict_map hX hB]
      have hpreX : X ⁻¹' B = criticalAuxSurvival x n := by
        ext ξ
        change (∀ k : Fin (n + 1), 0 ≤ walkPositions x ξ k) ↔ _
        constructor
        · intro h k hk
          exact h ⟨k, by omega⟩
        · intro h k
          exact h k (Nat.le_of_lt_succ k.isLt)
      rw [hpreX]

/-- Restricted to entrance at `n + 1`, the undershoot and the restarted walk have product law
`criticalAuxMass ν c a x n • (expMeasure a).prod (BGW.Probability.RealWalk.iidLaw ν)`. -/
public theorem map_restrict_entrance_shift (ν : ProbabilityMeasure ℝ) (c a x : ℝ)
    (hc : 0 ≤ c) (ha : 0 < a)
    (hν : (ν : Measure ℝ) = volume.withDensity
      (fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|)))) (n : ℕ) :
    ((BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)).restrict
        (criticalAuxEntrance x n)).map
      (fun ξ => (-walkPositions x ξ (n + 1), BGW.Probability.RealWalk.shift (n + 1) ξ)) =
        criticalAuxMass ν c a x n • (expMeasure a).prod
          (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)) := by
  let P : Measure (ℕ → ℝ) := BGW.Probability.RealWalk.iidLaw ν
  let A : Set (ℕ → ℝ) := criticalAuxSurvival x n
  let E : Set (ℕ → ℝ) := criticalAuxEntrance x n
  let X : (ℕ → ℝ) → (Fin (n + 1) → ℝ) := criticalAuxPositionPrefix x n
  let T : (ℕ → ℝ) → (ℕ → ℝ) := BGW.Probability.RealWalk.shift (n + 1)
  let μ : Measure (Fin (n + 1) → ℝ) := (P.restrict A).map X
  let _ : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  have hA : MeasurableSet A := measurableSet_criticalAuxSurvival x n
  have hE : MeasurableSet E := measurableSet_criticalAuxEntrance x n
  have hX : Measurable X := measurable_criticalAuxPositionPrefix x n
  have hT : Measurable T := BGW.Probability.RealWalk.measurable_shift (n + 1)
  have hout : Measurable (fun ξ : ℕ → ℝ =>
      (-walkPositions x ξ (n + 1), T ξ)) :=
    (measurable_walkPositions x (n + 1)).neg.prodMk hT
  apply Measure.ext_of_lintegral
  intro g hg
  let H : (((Fin (n + 1) → ℝ) × ℝ) × (ℕ → ℝ)) → ℝ≥0∞ := fun p =>
    if p.1.1 (Fin.last n) + p.1.2 < 0 then
      g (-(p.1.1 (Fin.last n) + p.1.2), p.2) else 0
  have hH : Measurable H := by
    apply Measurable.ite
    · exact measurableSet_lt
        (((measurable_pi_apply (Fin.last n)).comp
          (measurable_fst.comp measurable_fst)).add (measurable_snd.comp measurable_fst))
        measurable_const
    · exact hg.comp ((((measurable_pi_apply (Fin.last n)).comp
        (measurable_fst.comp measurable_fst)).add
          (measurable_snd.comp measurable_fst)).neg.prodMk measurable_snd)
    · exact measurable_const
  have hinner (z : Fin (n + 1) → ℝ) (t : ℕ → ℝ) (hz : 0 ≤ z (Fin.last n)) :
      (∫⁻ u, H ((z, u), t) ∂(ν : Measure ℝ)) =
        criticalAuxWeight c a (z (Fin.last n)) * ∫⁻ y, g (y, t) ∂expMeasure a := by
    calc
      _ = ∫⁻ u in Set.Iio (-z (Fin.last n)),
          g (-u - z (Fin.last n), t) ∂(ν : Measure ℝ) := by
        rw [← lintegral_indicator measurableSet_Iio]
        apply lintegral_congr
        intro u
        by_cases hu : z (Fin.last n) + u < 0
        · have hu' : u < -z (Fin.last n) := by linarith
          simp only [H, hu, Set.indicator, Set.mem_Iio, hu', ↓reduceIte]
          congr 2
          ring
        · have hu' : ¬u < -z (Fin.last n) := by linarith
          simp [H, hu, hu']
      _ = ∫⁻ y, g (y, t) ∂(((ν : Measure ℝ).restrict
          (Set.Iio (-z (Fin.last n)))).map (fun u => -u - z (Fin.last n))) :=
        (lintegral_map (hg.comp (measurable_id.prodMk measurable_const)) (by fun_prop)).symm
      _ = _ := by
        rw [hν, doubleExp_residual_law_aux c a (z (Fin.last n)) hc ha hz,
          lintegral_smul_measure, smul_eq_mul, criticalAuxWeight]
  have hnonneg : ∀ᵐ z ∂μ, 0 ≤ z (Fin.last n) := by
    dsimp [μ]
    rw [ae_map_iff hX.aemeasurable
      (measurableSet_le measurable_const (measurable_pi_apply (Fin.last n)))]
    filter_upwards [ae_restrict_mem hA] with ξ hξ
    exact hξ n le_rfl
  have hweighted : Measurable (fun z : Fin (n + 1) → ℝ =>
      criticalAuxWeight c a (z (Fin.last n))) := by
    unfold criticalAuxWeight
    fun_prop
  have hG : Measurable (fun t : ℕ → ℝ => ∫⁻ y, g (y, t) ∂expMeasure a) := by
    exact hg.lintegral_prod_left'
  change (∫⁻ y, g y ∂(P.restrict E).map
    (fun ξ => (-walkPositions x ξ (n + 1), T ξ))) = _
  rw [lintegral_map hg hout]
  calc
    _ = ∫⁻ ξ in A, H ((X ξ, ξ n), T ξ) ∂P := by
      rw [← lintegral_indicator hE, ← lintegral_indicator hA]
      apply lintegral_congr
      intro ξ
      by_cases hξA : ξ ∈ A
      · by_cases hneg : walkPositions x ξ (n + 1) < 0
        · have hξE : ξ ∈ E := (mem_criticalAuxEntrance_iff x n ξ).mpr ⟨hξA, hneg⟩
          simp only [Set.indicator_of_mem hξE, Set.indicator_of_mem hξA]
          rw [walkPositions_succ] at hneg ⊢
          simp only [H, X, criticalAuxPositionPrefix, Fin.last, hneg, ↓reduceIte]
        · have hξE : ξ ∉ E := by
            intro h
            exact hneg ((mem_criticalAuxEntrance_iff x n ξ).mp h).2
          have hneg' : ¬walkPositions x ξ n + ξ n < 0 := by
            rwa [← walkPositions_succ]
          simp [hξE, hξA, H, X, criticalAuxPositionPrefix, hneg']
      · have hξE : ξ ∉ E := by
            intro h
            exact hξA ((mem_criticalAuxEntrance_iff x n ξ).mp h).1
        simp [hξE, hξA]
    _ = ∫⁻ p, H p ∂(P.restrict A).map (fun ξ => ((X ξ, ξ n), T ξ)) := by
      rw [lintegral_map hH ((hX.prodMk (measurable_pi_apply n)).prodMk hT)]
    _ = ∫⁻ p, H p ∂(μ.prod (ν : Measure ℝ)).prod P := by
      rw [map_triple_restrict_survival]
    _ = ∫⁻ zu, ∫⁻ t, H (zu, t) ∂P ∂μ.prod (ν : Measure ℝ) :=
      lintegral_prod H hH.aemeasurable
    _ = ∫⁻ t, ∫⁻ zu, H (zu, t) ∂μ.prod (ν : Measure ℝ) ∂P := by
      apply lintegral_lintegral_swap
      exact hH.aemeasurable
    _ = ∫⁻ t, ∫⁻ z, ∫⁻ u, H ((z, u), t) ∂(ν : Measure ℝ) ∂μ ∂P := by
      apply lintegral_congr
      intro t
      exact lintegral_prod _ (hH.comp (measurable_prodMk_right)).aemeasurable
    _ = ∫⁻ t, ∫⁻ z, criticalAuxWeight c a (z (Fin.last n)) *
        (∫⁻ y, g (y, t) ∂expMeasure a) ∂μ ∂P := by
      apply lintegral_congr
      intro t
      apply lintegral_congr_ae
      filter_upwards [hnonneg] with z hz
      exact hinner z t hz
    _ = ∫⁻ t, criticalAuxMass ν c a x n * (∫⁻ y, g (y, t) ∂expMeasure a) ∂P := by
      apply lintegral_congr
      intro t
      rw [lintegral_mul_const _ hweighted]
      dsimp [criticalAuxMass, μ, P, A, X]
    _ = criticalAuxMass ν c a x n * ∫⁻ t, ∫⁻ y, g (y, t) ∂expMeasure a ∂P := by
      rw [lintegral_const_mul _ hG]
    _ = _ := by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_prod_symm _ hg.aemeasurable]

private theorem pairwise_disjoint_criticalAuxEntrance (x : ℝ) :
    Pairwise (Function.onFun Disjoint (criticalAuxEntrance x)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro ξ hi hj
  apply hij
  change firstNegative (walkPositions x ξ) = ((i + 1 : ℕ) : ℕ∞) at hi
  change firstNegative (walkPositions x ξ) = ((j + 1 : ℕ) : ℕ∞) at hj
  rw [hi] at hj
  have hn : i + 1 = j + 1 := by exact_mod_cast hj
  omega

/-- Almost every path with finite strict entrance belongs to exactly one of the countable
entrance-time events. -/
private theorem ae_mem_iUnion_criticalAuxEntrance (ν : ProbabilityMeasure ℝ)
    {x : ℝ} (hx : 0 ≤ x)
    (hfin : ∀ᵐ ξ ∂(BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)),
      firstNegative (walkPositions x ξ) ≠ ⊤) :
    ∀ᵐ ξ ∂(BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)),
      ξ ∈ ⋃ n, criticalAuxEntrance x n := by
  filter_upwards [hfin] with ξ hξ
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hξ
  have hm0 : m ≠ 0 := by
    intro hm0
    subst m
    have heq : firstNegative (walkPositions x ξ) = ((0 : ℕ) : ℕ∞) := by
      simpa using hm.symm
    have hneg := (firstNegative_eq_natCast_aux (walkPositions x ξ) 0).mp heq
    have h0 := hneg.1
    simp only [walkPositions_zero] at h0
    linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  subst m
  apply Set.mem_iUnion.mpr
  exact ⟨n, hm.symm⟩

private theorem restrict_iUnion_criticalAuxEntrance (ν : ProbabilityMeasure ℝ)
    {x : ℝ} (hx : 0 ≤ x)
    (hfin : ∀ᵐ ξ ∂(BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)),
      firstNegative (walkPositions x ξ) ≠ ⊤) :
    (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)).restrict
      (⋃ n, criticalAuxEntrance x n) =
        (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)) := by
  exact Measure.restrict_eq_self_of_ae_mem (ae_mem_iUnion_criticalAuxEntrance ν hx hfin)

private theorem map_firstNegativeUndershoot_eq_sum_aux (ν : ProbabilityMeasure ℝ) {x : ℝ}
    (hx : 0 ≤ x)
    (hfin : ∀ᵐ ξ ∂(BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)),
      firstNegative (walkPositions x ξ) ≠ ⊤)
    (hmeas : Measurable (fun ξ => (if firstNegative (walkPositions x ξ) = ⊤ then 0
        else -(walkPositions x ξ) (firstNegative (walkPositions x ξ)).toNat))) :
    (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)).map
        (fun ξ => (if firstNegative (walkPositions x ξ) = ⊤ then 0
        else -(walkPositions x ξ) (firstNegative (walkPositions x ξ)).toNat)) =
      Measure.sum fun n => ((BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)).restrict
        (criticalAuxEntrance x n)).map (fun ξ => -walkPositions x ξ (n + 1)) := by
  have hrestrict := restrict_iUnion_criticalAuxEntrance ν hx hfin
  calc
    _ = ((BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)).restrict
        (⋃ n, criticalAuxEntrance x n)).map
        (fun ξ => (if firstNegative (walkPositions x ξ) = ⊤ then 0
        else -(walkPositions x ξ) (firstNegative (walkPositions x ξ)).toNat)) := by rw [hrestrict]
    _ = (Measure.sum fun n => (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)).restrict
        (criticalAuxEntrance x n)).map
        (fun ξ => (if firstNegative (walkPositions x ξ) = ⊤ then 0
        else -(walkPositions x ξ) (firstNegative (walkPositions x ξ)).toNat)) := by
      rw [Measure.restrict_iUnion (pairwise_disjoint_criticalAuxEntrance x)
        (measurableSet_criticalAuxEntrance x)]
    _ = Measure.sum fun n => ((BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)).restrict
        (criticalAuxEntrance x n)).map
        (fun ξ => (if firstNegative (walkPositions x ξ) = ⊤ then 0
        else -(walkPositions x ξ) (firstNegative (walkPositions x ξ)).toNat)) :=
      Measure.map_sum hmeas.aemeasurable
    _ = _ := by
      congr 1
      funext n
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem (measurableSet_criticalAuxEntrance x n)] with ξ hξ
      change firstNegative (walkPositions x ξ) = ((n + 1 : ℕ) : ℕ∞) at hξ
      simp only [hξ, ENat.toNat_natCast]
      simp [walkPositions_succ]

/-- The residual masses over all entrance times sum to one. -/
public theorem tsum_criticalAuxMass (ν : ProbabilityMeasure ℝ) (c a x : ℝ)
    (hc : 0 ≤ c) (ha : 0 < a)
    (hν : (ν : Measure ℝ) = volume.withDensity
      (fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|)))) (hx : 0 ≤ x)
    (hfin : ∀ᵐ ξ ∂(BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)),
      firstNegative (walkPositions x ξ) ≠ ⊤) :
    ∑' n, criticalAuxMass ν c a x n = 1 := by
  let P : Measure (ℕ → ℝ) := BGW.Probability.RealWalk.iidLaw ν
  let _ : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  have hmass (n : ℕ) : criticalAuxMass ν c a x n = P (criticalAuxEntrance x n) := by
    have h := congrArg (fun m : Measure ℝ => m Set.univ)
      (map_restrict_entrance ν c a x hc ha hν n).symm
    have hmeas : Measurable (fun ξ : ℕ → ℝ => -walkPositions x ξ (n + 1)) :=
      (measurable_walkPositions x (n + 1)).neg
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one,
      Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h
    exact h
  have hsum : (Measure.sum fun n => P.restrict (criticalAuxEntrance x n)) = P := by
    calc
      _ = P.restrict (⋃ n, criticalAuxEntrance x n) :=
        (Measure.restrict_iUnion (pairwise_disjoint_criticalAuxEntrance x)
          (measurableSet_criticalAuxEntrance x)).symm
      _ = P := restrict_iUnion_criticalAuxEntrance ν hx hfin
  have hev := congrArg (fun m : Measure (ℕ → ℝ) => m Set.univ) hsum
  rw [Measure.sum_apply _ MeasurableSet.univ] at hev
  simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, measure_univ] at hev
  calc
    _ = ∑' n, P (criticalAuxEntrance x n) := tsum_congr hmass
    _ = 1 := hev

/-- A first strict descent under a double-exponential law has an exponential undershoot law.
The hypotheses include almost-sure entrance and measurability of the strict undershoot. -/
public theorem map_firstNegativeUndershoot_doubleExp_aux (ν : ProbabilityMeasure ℝ) (c a x : ℝ)
    (hc : 0 ≤ c) (ha : 0 < a)
    (hν : (ν : Measure ℝ) = volume.withDensity
      (fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|)))) (hx : 0 ≤ x)
    (hfin : ∀ᵐ ξ ∂(BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)),
      firstNegative (walkPositions x ξ) ≠ ⊤)
    (hmeas : Measurable (fun ξ => (if firstNegative (walkPositions x ξ) = ⊤ then 0
        else -(walkPositions x ξ) (firstNegative (walkPositions x ξ)).toNat))) :
    (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)).map
      (fun ξ => (if firstNegative (walkPositions x ξ) = ⊤ then 0
        else -(walkPositions x ξ) (firstNegative (walkPositions x ξ)).toNat)) = expMeasure a := by
  rw [map_firstNegativeUndershoot_eq_sum_aux ν hx hfin hmeas]
  apply Measure.ext
  intro A hA
  rw [Measure.sum_apply _ hA]
  simp_rw [map_restrict_entrance ν c a x hc ha hν, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.tsum_mul_right, tsum_criticalAuxMass ν c a x hc ha hν hx hfin, one_mul]

end BGW.BranchingRandomWalk
