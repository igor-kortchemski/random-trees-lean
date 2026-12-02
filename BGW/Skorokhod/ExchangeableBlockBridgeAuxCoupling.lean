/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.ExchangeableBlockBridgeAuxMaximal
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.UniformOn
import BGW.Probability.OneLargeJump.ArmendarizLoulakis
import BGW.Probability.SkorokhodRepresentationLift
import Mathlib.MeasureTheory.Function.Floor

/-!
# A marked block in a uniformly permuted row

The surviving coordinates are centered on their own mean. A uniform permutation carries
the distinguished coordinate to a uniform cell. Lifting Lebesgue measure through its cell
index retains the permutation law and gives an exactly uniform time inside that cell.
The rounding convention is the one in `RandomJumpBridgeAuxTime`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators

namespace BGW.Skorokhod.ExchangeableBlockBridge

/-- Rounding a unit uniform selects a discrete rank, with its last fiber convention at one:
`gridIndex n hn 1 = 0`. -/
def gridIndex (n : ℕ) (hn : 0 < n) (u : unitInterval) : Fin n :=
  if h : ⌊(n : ℝ) * (u : ℝ)⌋₊ < n then ⟨_, h⟩ else ⟨0, hn⟩

/-- Away from the right endpoint, rounding is exactly the natural floor. -/
theorem gridIndex_val {n : ℕ} (hn : 0 < n) {u : unitInterval} (hu : (u : ℝ) < 1) :
    (gridIndex n hn u).val = ⌊(n : ℝ) * (u : ℝ)⌋₊ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : (n : ℝ) * (u : ℝ) < n := by nlinarith [u.2.1]
  have h : ⌊(n : ℝ) * (u : ℝ)⌋₊ < n :=
    (Nat.floor_lt (mul_nonneg hnR.le u.2.1)).2 hlt
  simp [gridIndex, h]

/-- The rounded rank is measurable. -/
theorem measurable_gridIndex (n : ℕ) (hn : 0 < n) : Measurable (gridIndex n hn) := by
  let g (k : ℕ) : Fin n := if h : k < n then ⟨k, h⟩ else ⟨0, hn⟩
  exact (Measurable.of_discrete (f := g)).comp
    ((measurable_const.mul measurable_subtype_coe).nat_floor)

/-- Rounding pushes Lebesgue measure to the uniform law on `Fin n`. -/
private theorem map_gridIndex (n : ℕ) (hn : 0 < n) :
    Measure.map (gridIndex n hn) volume = uniformOn Set.univ := by
  apply Measure.ext_of_singleton
  intro i
  rw [Measure.map_apply (measurable_gridIndex n hn) (measurableSet_singleton _)]
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  let a : unitInterval := ⟨(i.val : ℝ) / n, div_nonneg (by positivity) hnR.le,
    (div_le_iff₀ hnR).2 (by linarith)⟩
  let b : unitInterval := ⟨((i.val : ℝ) + 1) / n, by positivity,
    (div_le_iff₀ hnR).2 (by simpa using hi)⟩
  have ha : ∀ᵐ u : unitInterval ∂volume, (u : ℝ) < 1 := by
    have hne : ∀ᵐ u : unitInterval ∂volume, u ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne] with u hu
    exact lt_of_le_of_ne u.2.2 (fun he => hu (Subtype.ext he))
  have he : (gridIndex n hn ⁻¹' {i}) =ᵐ[(volume : Measure unitInterval)] Set.Ico a b := by
    filter_upwards [ha] with u hu
    apply propext
    change gridIndex n hn u = i ↔ (a : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) < (b : ℝ)
    rw [← Fin.val_eq_val, gridIndex_val hn hu, Nat.floor_eq_iff (mul_nonneg hnR.le u.2.1)]
    dsimp [a, b]
    rw [div_le_iff₀ hnR, lt_div_iff₀ hnR, mul_comm (u : ℝ)]
  rw [measure_congr he, unitInterval.volume_Ico]
  change ENNReal.ofReal (((i.val : ℝ) + 1) / n - (i.val : ℝ) / n) = _
  rw [← sub_div, add_sub_cancel_left, ENNReal.ofReal_div_of_pos hnR]
  simp

/-- Residual coordinates after marking a block. The vacant coordinate carries zero. -/
def survivorRow {n : ℕ} (x : Fin n → ℝ) (I : Fin n) (i : Fin n) : ℝ :=
  if i = I then 0 else x i - (∑ j ∈ Finset.univ.erase I, x j) / (n - 1 : ℕ)

/-- Centering on the mean of the surviving coordinates bounds their maximal shuffled prefix
by the squared mass left after deletion. The estimate includes all splitting positions. -/
theorem survivor_crossing_count {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (I : Fin n)
    {r : ℝ} (hr : 0 < r) :
    r ^ 2 * ((badPrefixes (survivorRow x I) r n).card : ℝ) ≤
      4 * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ i ∈ Finset.univ.erase I, x i ^ 2 := by
  classical
  let s := Finset.univ.erase I
  let c := (∑ i ∈ s, x i) / (n - 1 : ℕ)
  have hc : (s.card : ℝ) * c = ∑ i ∈ s, x i := by
    have hcard : s.card = n - 1 := by simp [s]
    rw [hcard]
    dsimp only [c]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _
      (by exact_mod_cast (by omega : n - 1 ≠ 0))]
  have hs (i : Fin n) (hi : i ∈ s) : survivorRow x I i = x i - c :=
    ite_eq_right (Finset.mem_erase.mp hi).1
  have hz : ∑ i, survivorRow x I i = 0 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ I)]
    change (∑ i ∈ s, survivorRow x I i) + survivorRow x I I = 0
    rw [Finset.sum_congr rfl hs, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc]
    simp [survivorRow]
  have hsq : ∑ i, survivorRow x I i ^ 2 ≤ ∑ i ∈ s, x i ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ I)]
    change (∑ i ∈ s, survivorRow x I i ^ 2) + survivorRow x I I ^ 2 ≤ _
    rw [show survivorRow x I I = 0 by simp [survivorRow]]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have expand (i : Fin n) (hi : i ∈ s) :
        survivorRow x I i ^ 2 = x i ^ 2 - (2 * c) * x i + c ^ 2 := by rw [hs i hi]; ring
    rw [Finset.sum_congr rfl expand]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hc,
      Finset.sum_const, nsmul_eq_mul]
    linarith only [mul_nonneg (Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card) (sq_nonneg c)]
  have hrev := badPrefixes_card_le_twice_half (survivorRow x I) hz r
  have h' : ((badPrefixes (survivorRow x I) r n).card : ℝ) ≤
      2 * ((badPrefixes (survivorRow x I) r (n / 2)).card : ℝ) := by exact_mod_cast hrev
  have hhalf := shuffledPrefix_firstHalf_bound (survivorRow x I) hz hr
  have h₁ := mul_le_mul_of_nonneg_left h' (sq_nonneg r)
  have h₂ := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) by positivity)
  linarith only [h₁, hhalf, h₂]

/-- Finite permutations are sampled with the discrete measurable structure. -/
private local instance permSpace (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

private local instance permDiscrete (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) :=
  ⟨fun _ => trivial⟩

private theorem map_mark_position {n : ℕ} (I : Fin n) :
    (uniformOn univ : Measure (Equiv.Perm (Fin n))).map (fun π => π.symm I) =
      uniformOn univ := by
  classical
  let f (π : Equiv.Perm (Fin n)) := π.symm I
  let F (i : Fin n) := Finset.univ.filter fun π => f π = i
  apply Measure.ext_of_singleton
  intro i
  have he (j : Fin n) : (F j).card = (F i).card := by
    let e : Equiv.Perm (Equiv.Perm (Fin n)) :=
      { toFun := fun π => (Equiv.swap i j).trans π
        invFun := fun π => (Equiv.swap i j).trans π
        left_inv := by intro π; ext k; simp
        right_inv := by intro π; ext k; simp }
    apply Finset.card_bijective e e.bijective
    intro π
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    change f π = j ↔ Equiv.swap i j (f π) = i
    rw [← (Equiv.swap i j).eq_symm_apply]
    simp only [Equiv.symm_swap, Equiv.swap_apply_left]
  have hc : Fintype.card (Equiv.Perm (Fin n)) = n * (F i).card := by
    rw [Fintype.card, Finset.card_eq_sum_card_fiberwise (f := f)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.sum_congr rfl (fun j _ => he j)]
    simp
  have hpre : f ⁻¹' {i} = (F i : Set (Equiv.Perm (Fin n))) := by ext π; simp [F]
  change (uniformOn univ : Measure (Equiv.Perm (Fin n))).map f {i} = _
  rw [Measure.map_apply (Measurable.of_discrete (f := f)) (measurableSet_singleton _),
    hpre, uniformOn_univ, uniformOn_univ, Measure.count_apply_finset, Measure.count_singleton,
    Fintype.card_fin, ENNReal.div_eq_div_iff (by exact_mod_cast (Nat.zero_lt_of_lt I.isLt).ne')
      (by finiteness) (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)]
  exact_mod_cast (by simpa [mul_comm] using hc.symm)

/-- Couple a shuffled row to a fresh sample of the original path law. The time coordinate
is uniform on the marked cell, and its unconditional law is Lebesgue measure. -/
theorem exists_marked_shuffle {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {n : ℕ} (hn : 0 < n) (μ : ProbabilityMeasure Ω) (x : Ω → Fin n → ℝ)
    (hx : Measurable x) (I : Ω → Fin n) (hI : Measurable I)
    (hex : ∀ π : Equiv.Perm (Fin n),
      (μ : Measure Ω).map (fun b i => x b (π i)) = (μ : Measure Ω).map x) :
    letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    ∃ ξ : ProbabilityMeasure (((Ω × Equiv.Perm (Fin n)) × unitInterval) × Ω),
      ξ.toMeasure.map (fun z => z.1.1) = (μ : Measure Ω).prod (uniformOn univ) ∧
      ξ.toMeasure.map (fun z => z.1.2) = volume ∧
      ξ.toMeasure.map Prod.snd = (μ : Measure Ω) ∧
      ∀ᵐ z ∂ξ.toMeasure, gridIndex n hn z.1.2 = z.1.1.2.symm (I z.1.1.1) ∧
        ∀ i, x z.2 i = x z.1.1.1 (z.1.1.2 i) := by
  let P := Equiv.Perm (Fin n)
  let U : Measure P := uniformOn univ
  let ρ : ProbabilityMeasure (Ω × P) := ⟨(μ : Measure Ω).prod U, inferInstance⟩
  let J (z : Ω × P) := z.2.symm (I z.1)
  have hJ : Measurable J := measurable_from_prod_countable_left fun π =>
    (Measurable.of_discrete (f := π.symm)).comp hI
  have hpos : (ρ : Measure _).map J = uniformOn univ := by
    ext s hs
    rw [Measure.map_apply hJ hs]
    change ((μ : Measure Ω).prod U) _ = _
    rw [Measure.prod_apply (hJ hs)]
    calc
      _ = ∫⁻ _b, uniformOn univ s ∂(μ : Measure Ω) := by
        apply lintegral_congr
        intro b
        change U ((fun π : P => π.symm (I b)) ⁻¹' s) = _
        rw [← Measure.map_apply (Measurable.of_discrete (f := fun π : P => π.symm (I b))) hs]
        exact congrArg (fun M : Measure (Fin n) => M s) (map_mark_position (I b))
      _ = _ := by simp
  let L : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
  obtain ⟨η, hη, ht, hcell⟩ := BGW.Probability.exists_lift_of_map_eq ρ L hJ
    (measurable_gridIndex n hn) (hpos.trans (map_gridIndex n hn).symm)
  let Y (z : Ω × P) (i : Fin n) := x z.1 (z.2 i)
  have hY : Measurable Y := measurable_from_prod_countable_left fun π =>
    Measurable.of_eval fun i => (measurable_pi_apply (π i)).comp hx
  have hrow : (ρ : Measure _).map Y = (μ : Measure Ω).map x := by
    ext s hs
    rw [Measure.map_apply hY hs]
    change ((μ : Measure Ω).prod U) _ = _
    rw [Measure.prod_apply_symm (hY hs)]
    calc
      _ = ∫⁻ _π, (μ : Measure Ω).map x s ∂U := by
        apply lintegral_congr
        intro π
        change (μ : Measure Ω) ((fun b i => x b (π i)) ⁻¹' s) = _
        have hm : Measurable (fun b i => x b (π i)) :=
          Measurable.of_eval fun i => (measurable_pi_apply (π i)).comp hx
        rw [← Measure.map_apply hm hs, hex]
      _ = _ := by simp [U]
  have hlaw : (η : Measure ((Ω × P) × unitInterval)).map (Y ∘ Prod.fst) =
      (μ : Measure Ω).map x := by
    rw [← Measure.map_map hY measurable_fst, hη, hrow]
  obtain ⟨ξ, hξ, hpath, heq⟩ := BGW.Probability.exists_lift_of_map_eq η μ
    (hY.comp measurable_fst) hx hlaw
  refine ⟨ξ, ?_, ?_, hpath, ?_⟩
  · change ξ.toMeasure.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst, hξ, hη]
    rfl
  · change ξ.toMeasure.map (Prod.snd ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_snd measurable_fst, hξ, ht]
    rfl
  · rw [← hξ] at hcell
    filter_upwards [ae_of_ae_map (μ := ξ.toMeasure) measurable_fst.aemeasurable hcell,
      heq] with z hz h
    exact ⟨hz, congrFun h⟩

open BGW.Probability.OneLargeJump.ArmendarizLoulakis in
/-- A measurable choice of a maximal absolute coordinate, made before shuffling. -/
theorem exists_mark {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (x : Ω → Fin n → ℝ) (hx : Measurable x) :
    ∃ I : Ω → Fin n, Measurable I ∧ ∀ b i, |x b i| ≤ |x b (I b)| := by
  cases n with
  | zero => omega
  | succ m =>
    let y (b : Ω) (i : Fin (m + 1)) := |x b i|
    refine ⟨fun b => firstMaxIndex (y b), al_firstMaxIndex_measurable.comp
      (Measurable.of_eval fun i =>
        continuous_abs.measurable.comp ((measurable_pi_apply i).comp hx)), ?_⟩
    intro b i
    have hm : firstMaxIndex (y b) ∈ Finset.univ.filter
        (fun j => ∀ l, y b l ≤ y b j) := Finset.min'_mem _ _
    exact (Finset.mem_filter.mp hm).2 i

/-- Joint event that a survivor prefix reaches the threshold. -/
def crossingEvent {Ω : Type*} {n : ℕ} (x : Ω → Fin n → ℝ) (I : Ω → Fin n) (r : ℝ) :
    Set (Ω × Equiv.Perm (Fin n)) :=
  {z | z.2 ∈ badPrefixes (survivorRow (x z.1) (I z.1)) r n}

/-- The finite union over all splitting positions is measurable. -/
theorem measurableSet_crossingEvent {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (x : Ω → Fin n → ℝ) (hx : Measurable x) (I : Ω → Fin n) (hI : Measurable I) (r : ℝ) :
    letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    MeasurableSet (crossingEvent x I r) := by
  classical
  apply Measurable.setOf
  apply measurable_from_prod_countable_left
  intro π
  change Measurable fun b => π ∈ badPrefixes (survivorRow (x b) (I b)) r n
  apply (measurable_from_prod_countable_left (f := fun z : Ω × Fin n =>
    π ∈ badPrefixes (survivorRow (x z.1) z.2) r n) ?_).comp (measurable_id.prodMk hI)
  intro t
  let A (j : Fin (n + 1)) (b : Ω) := shuffledPrefix (survivorRow (x b) t) π j
  have hm (j : Fin (n + 1)) : Measurable (A j) := by
    apply Finset.measurable_fun_sum
    intro i _
    by_cases hi : π i = t
    · simp [survivorRow, hi]
    · simp only [survivorRow, hi, ite_false]
      exact ((measurable_pi_apply _).comp hx).sub
        ((Finset.measurable_fun_sum _ fun l _ => (measurable_pi_apply l).comp hx).div_const _)
  apply measurableSet_setOfPred.mp
  rw [show {b | π ∈ badPrefixes (survivorRow (x b) t) r n} =
      ⋃ j : Fin (n + 1), {b | r ≤ |A j b|} by
    ext b
    simp only [badPrefixes, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, mem_iUnion]
    exact exists_congr fun j => and_iff_right (by omega : j.val ≤ n)]
  exact MeasurableSet.iUnion fun j =>
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hm j))

/-- Integrating the permutation count bounds the crossing probability even when the
residual squared mass is controlled only in probability. -/
theorem measure_crossingEvent_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 2 ≤ n)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → Fin n → ℝ) (hx : Measurable x)
    (I : Ω → Fin n) (hI : Measurable I) (hmax : ∀ b i, |x b i| ≤ |x b (I b)|)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    (μ.prod (uniformOn univ)).real (crossingEvent x I r) ≤
      μ.real {b | ∃ i, (∀ l, |x b l| ≤ |x b i|) ∧ c ≤ ∑ l ∈ Finset.univ.erase i, x b l ^ 2} +
        4 * c / r ^ 2 := by
  classical
  let R (b : Ω) := ∑ l ∈ Finset.univ.erase (I b), x b l ^ 2
  let E := {b | c ≤ R b}
  let A := crossingEvent x I r
  let U : Measure (Equiv.Perm (Fin n)) := uniformOn univ
  have hR : Measurable R := (measurable_from_prod_countable_left (f := fun z : Ω × Fin n =>
    ∑ l ∈ Finset.univ.erase z.2, x z.1 l ^ 2) (fun i =>
      Finset.measurable_fun_sum (Finset.univ.erase i) fun j _ =>
        ((measurable_pi_apply j).comp hx).pow_const 2)).comp (measurable_id.prodMk hI)
  have hE : MeasurableSet E := measurableSet_le measurable_const hR
  have hA : MeasurableSet A := measurableSet_crossingEvent x hx I hI r
  have hpoint (b : Ω) : U.real (Prod.mk b ⁻¹' A) ≤ E.indicator 1 b + 4 * c / r ^ 2 := by
    by_cases hb : b ∈ E
    · rw [indicator_of_mem hb, Pi.one_apply]
      exact measureReal_le_one.trans (le_add_of_nonneg_right (by positivity))
    rw [indicator_of_notMem hb, zero_add]
    have hmass : R b < c := lt_of_not_ge hb
    let F := badPrefixes (survivorRow (x b) (I b)) r n
    have hf : Prod.mk b ⁻¹' A = (F : Set (Equiv.Perm (Fin n))) := rfl
    rw [hf, measureReal_def, show U = uniformOn univ from rfl, uniformOn_univ,
      Measure.count_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
    have h := survivor_crossing_count hn (x b) (I b) hr
    have hN : 0 < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by positivity
    apply (div_le_div_iff₀ hN (sq_pos_of_pos hr)).mpr
    change r ^ 2 * (F.card : ℝ) ≤ 4 * _ * R b at h
    linarith only [h, mul_lt_mul_of_pos_left hmass hN]
  have hprod : (μ.prod U).real A = ∫ b, U.real (Prod.mk b ⁻¹' A) ∂μ := by
    rw [measureReal_def, Measure.prod_apply hA,
      ← integral_toReal (measurable_measure_prodMk_left hA).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top _ _)]
    rfl
  have hsub : E ⊆ {b | ∃ i, (∀ l, |x b l| ≤ |x b i|) ∧
      c ≤ ∑ l ∈ Finset.univ.erase i, x b l ^ 2} := fun b hb => ⟨I b, hmax b, hb⟩
  calc
    _ = _ := hprod
    _ ≤ ∫ b, E.indicator (1 : Ω → ℝ) b + 4 * c / r ^ 2 ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
        (((integrable_const (1 : ℝ)).indicator hE).add (integrable_const _)) (ae_of_all _ hpoint)
    _ = μ.real E + 4 * c / r ^ 2 := by
      have hi : Integrable (E.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hE
      rw [integral_add hi (integrable_const (4 * c / r ^ 2)),
        integral_indicator_one hE, integral_const]
      simp
    _ ≤ _ := add_le_add (measureReal_mono (μ := μ) hsub) le_rfl

end BGW.Skorokhod.ExchangeableBlockBridge
