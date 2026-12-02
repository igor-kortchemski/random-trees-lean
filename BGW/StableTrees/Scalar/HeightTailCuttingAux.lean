/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Scalar.WalkMinimumTail
public import BGW.StableTrees.Scalar.ForestBounds

/-!
# Auxiliary half-walk estimates for height-tail cutting

Product-fiber bounds for the two halves of the scalar walk, and the resulting local lower
-deviation estimate.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace BGW.StableTrees.Scalar.HeightTailAux

open BGW BGW.PlaneTree BGW.StableTrees BGW.StableTrees.Scalar
open BGW.Analysis.RegularVariation

private theorem measureReal_prod_le_left {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A : Set α) (E : Set (α × β)) (hA : MeasurableSet A)
    (hE : MeasurableSet E) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ x, Q (Prod.mk x ⁻¹' E) ≤ A.indicator (fun _ => ENNReal.ofReal B) x) :
    (P.prod Q).real E ≤ B * P.real A := by
  rw [measureReal_def, Measure.prod_apply hE]
  change (∫⁻ x, Q (Prod.mk x ⁻¹' E) ∂P).toReal ≤ B * (P A).toReal
  rw [← ENNReal.toReal_ofReal (mul_nonneg hB ENNReal.toReal_nonneg)]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  calc
    (∫⁻ x, Q (Prod.mk x ⁻¹' E) ∂P) ≤
        ∫⁻ x, A.indicator (fun _ => ENNReal.ofReal B) x ∂P := lintegral_mono hf
    _ = P A * ENNReal.ofReal B := by
      rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ]
      exact mul_comm _ _
    _ = ENNReal.ofReal (B * (P A).toReal) := by
      rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_toReal (measure_ne_top P A)]
      exact mul_comm _ _

private theorem measureReal_prod_le_right {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A : Set β) (E : Set (α × β)) (hA : MeasurableSet A)
    (hE : MeasurableSet E) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ y, P ((fun x => (x, y)) ⁻¹' E) ≤ A.indicator (fun _ => ENNReal.ofReal B) y) :
    (P.prod Q).real E ≤ B * Q.real A := by
  rw [measureReal_def, Measure.prod_apply_symm hE]
  change (∫⁻ y, P ((fun x => (x, y)) ⁻¹' E) ∂Q).toReal ≤ B * (Q A).toReal
  rw [← ENNReal.toReal_ofReal (mul_nonneg hB ENNReal.toReal_nonneg)]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  calc
    (∫⁻ y, P ((fun x => (x, y)) ⁻¹' E) ∂Q) ≤
        ∫⁻ y, A.indicator (fun _ => ENNReal.ofReal B) y ∂Q := lintegral_mono hf
    _ = Q A * ENNReal.ofReal B := by
      rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ]
      exact mul_comm _ _
    _ = ENNReal.ofReal (B * (Q A).toReal) := by
      rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_toReal (measure_ne_top Q A)]
      exact mul_comm _ _

private def splitVec (p k : ℕ) (ω : Fin (p + k) → ℤ) :
    (Fin p → ℤ) × (Fin k → ℤ) :=
  ((fun i => ω (Fin.castAdd k i)), (fun j => ω (Fin.natAdd p j)))

private def badHalf (y : ℕ) (L : List ℤ) : Prop :=
  ∃ j ≤ L.length, (((L.take j).sum : ℤ) : ℝ) ≤ -(y : ℝ) / 2

private def firstCutEvent (y : ℕ) {p k : ℕ} : Set ((Fin p → ℤ) × (Fin k → ℤ)) :=
  {z | badHalf y (List.ofFn z.1) ∧ (∑ i, z.1 i) + (∑ j, z.2 j) = -(y : ℤ)}

private def secondCutEvent (y : ℕ) {p k : ℕ} : Set ((Fin p → ℤ) × (Fin k → ℤ)) :=
  {z | badHalf y (List.ofFn z.2) ∧ (∑ i, z.1 i) + (∑ j, z.2 j) = -(y : ℤ)}

private theorem split_measure (μ : PMF ℕ) (p k : ℕ)
    (R : Set ((Fin p → ℤ) × (Fin k → ℤ))) :
    walkVecLaw μ (p + k) (splitVec p k ⁻¹' R) =
      ((walkVecLaw μ p).prod (walkVecLaw μ k)) R := by
  symm
  rw [← walkVecLaw_map_split, Measure.map_apply (measurable_of_countable _)
    (Set.to_countable _).measurableSet]
  rfl

private theorem firstCut_split (μ : PMF ℕ) (p k : ℕ) (y : ℕ) :
    walkVecLaw μ (p + k) {ω | badHalf y ((List.ofFn ω).take p) ∧
      (∑ i, ω i) = -(y : ℤ)} =
        ((walkVecLaw μ p).prod (walkVecLaw μ k)) (firstCutEvent y) := by
  rw [show {ω : Fin (p + k) → ℤ | badHalf y ((List.ofFn ω).take p) ∧
      (∑ i, ω i) = -(y : ℤ)} = splitVec p k ⁻¹' firstCutEvent y by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, firstCutEvent, splitVec,
      List.ofFn_add, List.take_left' List.length_ofFn, Fin.sum_univ_add,
      Fin.castAdd, Fin.castLE]]
  exact split_measure μ p k (firstCutEvent y)

private theorem secondCut_split (μ : PMF ℕ) (p k : ℕ) (y : ℕ) :
    walkVecLaw μ (p + k) {ω | badHalf y ((List.ofFn ω).drop p) ∧
      (∑ i, ω i) = -(y : ℤ)} =
        ((walkVecLaw μ p).prod (walkVecLaw μ k)) (secondCutEvent y) := by
  rw [show {ω : Fin (p + k) → ℤ | badHalf y ((List.ofFn ω).drop p) ∧
      (∑ i, ω i) = -(y : ℤ)} = splitVec p k ⁻¹' secondCutEvent y by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, secondCutEvent, splitVec,
      List.ofFn_add, List.drop_left' List.length_ofFn, Fin.sum_univ_add,
      Fin.castAdd, Fin.castLE]]
  exact split_measure μ p k (secondCutEvent y)

private theorem firstCut_le (μ : PMF ℕ) (p k : ℕ) (y : ℕ) :
    (walkVecLaw μ (p + k)).real {ω | badHalf y ((List.ofFn ω).take p) ∧
      (∑ i, ω i) = -(y : ℤ)} ≤
        supWalk μ k * (walkVecLaw μ p).real {a | badHalf y (List.ofFn a)} := by
  classical
  rw [measureReal_def, measureReal_def, firstCut_split]
  exact measureReal_prod_le_left _ _ _ _ (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet _ (supWalk_nonneg μ k) (fun a => by
      by_cases ha : badHalf y (List.ofFn a)
      · change _ ≤ if badHalf y (List.ofFn a) then ENNReal.ofReal (supWalk μ k) else 0
        rw [ite_eq_left ha]
        have hfiber : Prod.mk a ⁻¹' firstCutEvent (p := p) (k := k) y =
            {b | (∑ j, b j) = -(y : ℤ) - ∑ i, a i} := by
          ext b
          simp only [Set.mem_preimage, firstCutEvent, Set.mem_ofPred_eq, ha, true_and]
          omega
        rw [hfiber, show {b : Fin k → ℤ | (∑ j, b j) = -(y : ℤ) - ∑ i, a i} =
          {b | (∑ j, b j) ∈ {-(y : ℤ) - ∑ i, a i}} from by
            ext b
            constructor
            · intro hb
              simp only [Set.mem_ofPred_eq] at hb ⊢
              exact Set.mem_singleton_iff.mpr hb
            · intro hb
              simp only [Set.mem_ofPred_eq] at hb ⊢
              exact Set.mem_singleton_iff.mp hb]
        apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
        simpa only [walkProb_coe_nat, measureReal_def, walkLaw_apply,
          ENNReal.toReal_ofReal (supWalk_nonneg μ k)] using
            walkProb_le_supWalk μ k (-(y : ℤ) - ∑ i, a i)
      · simp [Set.indicator, firstCutEvent, ha])

private theorem secondCut_le (μ : PMF ℕ) (p k : ℕ) (y : ℕ) :
    (walkVecLaw μ (p + k)).real {ω | badHalf y ((List.ofFn ω).drop p) ∧
      (∑ i, ω i) = -(y : ℤ)} ≤
        supWalk μ p * (walkVecLaw μ k).real {b | badHalf y (List.ofFn b)} := by
  classical
  rw [measureReal_def, measureReal_def, secondCut_split]
  exact measureReal_prod_le_right _ _ _ _ (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet _ (supWalk_nonneg μ p) (fun b => by
      by_cases hb : badHalf y (List.ofFn b)
      · change _ ≤ if badHalf y (List.ofFn b) then ENNReal.ofReal (supWalk μ p) else 0
        rw [ite_eq_left hb]
        have hfiber : (fun a => (a, b)) ⁻¹' secondCutEvent (p := p) (k := k) y =
            {a | (∑ i, a i) = -(y : ℤ) - ∑ j, b j} := by
          ext a
          simp only [Set.mem_preimage, secondCutEvent, Set.mem_ofPred_eq, hb, true_and]
          omega
        rw [hfiber, show {a : Fin p → ℤ | (∑ i, a i) = -(y : ℤ) - ∑ j, b j} =
          {a | (∑ i, a i) ∈ {-(y : ℤ) - ∑ j, b j}} from by
            ext a
            constructor
            · intro ha
              simp only [Set.mem_ofPred_eq] at ha ⊢
              exact Set.mem_singleton_iff.mpr ha
            · intro ha
              simp only [Set.mem_ofPred_eq] at ha ⊢
              exact Set.mem_singleton_iff.mp ha]
        apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
        simpa only [walkProb_coe_nat, measureReal_def, walkLaw_apply,
          ENNReal.toReal_ofReal (supWalk_nonneg μ p)] using
            walkProb_le_supWalk μ p (-(y : ℤ) - ∑ j, b j)
      · simp [Set.indicator, secondCutEvent, hb])

private theorem exists_supWalk_le_three {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) :
    ∃ S : ℝ, 0 < S ∧ ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → n ≤ 3 * m →
      supWalk μ m ≤ S / a n := by
  obtain ⟨S₀, hS₀, hsup⟩ := exists_supWalk_le h
  have hρ : 0 ≤ 1 / α := (one_div_pos.2 (by linarith [h.alpha_mem.1])).le
  obtain ⟨K, hK, hcomp⟩ := (regularlyVaryingSeq h).exists_le_mul_of_le_mul h.monotone
    h.pos hρ 3
  let S := max 1 S₀ * K
  refine ⟨S, by dsimp [S]; positivity, fun n m hn hm hnm => ciSup_le fun z => ?_⟩
  have ham : 0 < a m := h.pos m hm
  have han : 0 < a n := h.pos n hn
  have hmn : a n ≤ K * a m := hcomp m n hm (by exact_mod_cast hnm)
  calc
    walkProb μ m z ≤ supWalk μ m := walkProb_le_supWalk μ m z
    _ ≤ S₀ / a m := hsup m hm
    _ ≤ max 1 S₀ / a m := by gcongr; exact le_max_right _ _
    _ = S / (K * a m) := by dsimp [S]; field_simp
    _ ≤ S / a n := by gcongr

/-- The local lower-deviation estimate obtained from two independent half-walks. -/
private theorem exists_walkProb_neg_le_exp_aux {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ q y : ℕ, 1 ≤ q →
      walkProb μ q (-(y : ℤ)) ≤ C / a q * Real.exp (-c * y / a q) := by
  have hα : 1 < α := h.alpha_mem.1
  have hδα : (1 : ℝ) < α / (α - 1) := by
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < α - 1)]
    linarith [h.alpha_mem.2]
  obtain ⟨D, d, hD, hd, htail⟩ := exists_walkMinimum_tail_bounds h zero_lt_one hδα
  obtain ⟨S, hS, hsup⟩ := exists_supWalk_le_three h
  let c := d / 2
  let C := D * (a 1 + 2 * S)
  have ha1 : 0 < a 1 := h.pos 1 le_rfl
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, c, hC, hc, fun q y hq => ?_⟩
  have haq : 0 < a q := h.pos q hq
  have tail (n : ℕ) (hn : 1 ≤ n) (hnq : n ≤ q) :
      (walkVecLaw μ n).real {ω | badHalf y (List.ofFn ω)} ≤
        D * Real.exp (-c * y / a q) := by
    have han : 0 < a n := h.pos n hn
    have hle : a n ≤ a q := h.monotone hnq
    have ht := htail n ((y : ℝ) / (2 * a n)) hn (by positivity)
    have hvalue : (y : ℝ) / (2 * a n) * a n = (y : ℝ) / 2 := by field_simp
    have hevent : {ω : Fin n → ℤ | ∃ k ≤ n,
        ((((List.ofFn ω).take k).sum : ℤ) : ℝ) ≤
          -((y : ℝ) / (2 * a n) * a n)} = {ω | badHalf y (List.ofFn ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, List.length_ofFn, badHalf, hvalue, neg_div]
    rw [hevent] at ht
    simp only [Real.rpow_one] at ht
    refine ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD.le)
    have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    dsimp [c]
    have hfrac : (y : ℝ) / (2 * a q) ≤ (y : ℝ) / (2 * a n) := by
      gcongr
    rw [show -d * ((y : ℝ) / (2 * a n)) = -d / 2 * y / a n by field_simp [han.ne']]
    have hmul : (-d) * ((y : ℝ) / (2 * a n)) ≤ (-d) * ((y : ℝ) / (2 * a q)) :=
      mul_le_mul_of_nonpos_left hfrac (by linarith)
    calc
      -d / 2 * y / a n = -d * ((y : ℝ) / (2 * a n)) := by field_simp [han.ne']
      _ ≤ -d * ((y : ℝ) / (2 * a q)) := hmul
      _ = -d / 2 * y / a q := by field_simp [haq.ne']
      _ = -(d / 2) * y / a q := by rw [neg_div]
  by_cases hq1 : q = 1
  · subst q
    have hstart : walkProb μ ((1 : ℕ) : ℤ) (-(y : ℤ)) =
        (walkVecLaw μ 1).real {ω : Fin 1 → ℤ | (∑ i, ω i) = -(y : ℤ)} := by
      rw [walkProb_coe_nat, measureReal_def, walkLaw_apply]
      rfl
    rw [hstart]
    have hsub : {ω : Fin 1 → ℤ | (∑ i, ω i) = -(y : ℤ)} ⊆
        {ω | badHalf y (List.ofFn ω)} := by
      intro ω hω
      refine ⟨1, le_rfl, ?_⟩
      have heq : (((List.ofFn ω).take 1).sum : ℤ) = -(y : ℤ) := by
        simpa using hω
      rw [heq]
      push_cast
      linarith [show (0 : ℝ) ≤ (y : ℝ) from Nat.cast_nonneg y]
    calc
      (walkVecLaw μ 1).real {ω | (∑ i, ω i) = -(y : ℤ)} ≤
          (walkVecLaw μ 1).real {ω | badHalf y (List.ofFn ω)} := measureReal_mono hsub
      _ ≤ D * Real.exp (-c * y / a 1) := tail 1 le_rfl le_rfl
      _ ≤ C / a 1 * Real.exp (-c * y / a 1) := by
        gcongr
        dsimp [C]
        field_simp [ha1.ne']
        nlinarith
  · have hq2 : 2 ≤ q := by omega
    let p := q / 2
    let k := q - p
    have hp : 1 ≤ p := by dsimp [p]; omega
    have hk : 1 ≤ k := by dsimp [k, p]; omega
    have hp3 : q ≤ 3 * p := by dsimp [p]; omega
    have hk3 : q ≤ 3 * k := by dsimp [k, p]; omega
    have hpq : p + k = q := by dsimp [k]; omega
    have hsub : {ω : Fin (p + k) → ℤ | (∑ i, ω i) ∈ ({-(y : ℤ)} : Set ℤ)} ⊆
        {ω | badHalf y ((List.ofFn ω).take p) ∧ (∑ i, ω i) = -(y : ℤ)} ∪
        {ω | badHalf y ((List.ofFn ω).drop p) ∧ (∑ i, ω i) = -(y : ℤ)} := by
      intro ω hω
      by_cases hfirst : badHalf y ((List.ofFn ω).take p)
      · exact Or.inl ⟨hfirst, hω⟩
      · refine Or.inr ⟨?_, hω⟩
        by_contra hsecond
        simp only [badHalf, not_exists, not_and, not_le] at hfirst hsecond
        have hlength : (List.ofFn ω).length = p + k := List.length_ofFn
        have hpre : -(y : ℝ) / 2 <
            (((((List.ofFn ω).take p).sum : ℤ) : ℝ)) := by
          have hlen : ((List.ofFn ω).take p).length = p := by simp [hlength]
          have hr := hfirst p (by simp [hlength])
          have htake : ((List.ofFn ω).take p).take p = (List.ofFn ω).take p :=
            List.take_of_length_le (by simp [hlength])
          rw [htake] at hr
          exact hr
        have hsuf : -(y : ℝ) / 2 <
            (((((List.ofFn ω).drop p).sum : ℤ) : ℝ)) := by
          have hlen : ((List.ofFn ω).drop p).length = k := by
            simp [hpq, k]
          have hr := hsecond k (by simp [hpq, k])
          have htake : ((List.ofFn ω).drop p).take k = (List.ofFn ω).drop p :=
            List.take_of_length_le (by omega)
          rw [htake] at hr
          exact hr
        have hdecomp : ((List.ofFn ω).take p).sum + ((List.ofFn ω).drop p).sum =
            (List.ofFn ω).sum := by
          rw [← List.sum_append, List.take_append_drop]
        simp at hω
        have hω' : (List.ofFn ω).sum = -(y : ℤ) := by
          simpa only [List.sum_ofFn] using hω
        have hend : (((List.ofFn ω).sum : ℤ) : ℝ) = -(y : ℝ) := by
          exact_mod_cast hω'
        rw [← hdecomp] at hend
        push_cast at hend hpre hsuf
        linarith
    have hmain : walkProb μ ((p + k : ℕ) : ℤ) (-(y : ℤ)) ≤
        C / a q * Real.exp (-c * y / a q) := by
      calc
        walkProb μ ((p + k : ℕ) : ℤ) (-(y : ℤ)) =
            (walkVecLaw μ (p + k)).real {ω | (∑ i, ω i) ∈ {-(y : ℤ)}} := by
          rw [walkProb_coe_nat, measureReal_def, measureReal_def, walkLaw_apply]
        _ ≤ (walkVecLaw μ (p + k)).real
            ({ω | badHalf y ((List.ofFn ω).take p) ∧ (∑ i, ω i) = -(y : ℤ)} ∪
             {ω | badHalf y ((List.ofFn ω).drop p) ∧ (∑ i, ω i) = -(y : ℤ)}) := by
          exact measureReal_mono hsub
        _ ≤ (walkVecLaw μ (p + k)).real
            {ω | badHalf y ((List.ofFn ω).take p) ∧ (∑ i, ω i) = -(y : ℤ)} +
            (walkVecLaw μ (p + k)).real
            {ω | badHalf y ((List.ofFn ω).drop p) ∧ (∑ i, ω i) = -(y : ℤ)} :=
          measureReal_union_le _ _
        _ ≤ supWalk μ k * (walkVecLaw μ p).real {ω | badHalf y (List.ofFn ω)} +
            supWalk μ p * (walkVecLaw μ k).real {ω | badHalf y (List.ofFn ω)} :=
          add_le_add (firstCut_le μ p k y) (secondCut_le μ p k y)
        _ ≤ (S / a q) * (D * Real.exp (-c * y / a q)) +
            (S / a q) * (D * Real.exp (-c * y / a q)) := by
          have hp0 := supWalk_nonneg μ p
          have hk0 := supWalk_nonneg μ k
          have hpS := hsup q p hq hp hp3
          have hkS := hsup q k hq hk hk3
          have hpT := tail p hp (by omega)
          have hkT := tail k hk (by omega)
          gcongr
        _ ≤ C / a q * Real.exp (-c * y / a q) := by
          have hexp : 0 ≤ Real.exp (-c * y / a q) := (Real.exp_pos _).le
          have haq : 0 < a q := h.pos q hq
          rw [← add_mul]
          have hcoef : S / a q * D + S / a q * D ≤ C / a q := by
            calc
              S / a q * D + S / a q * D = (S * D + S * D) / a q := by ring
              _ ≤ C / a q := by
                gcongr
                dsimp [C]
                nlinarith [mul_pos hD ha1]
          calc
            (S / a q + S / a q) * (D * Real.exp (-c * y / a q)) =
                (S / a q * D + S / a q * D) * Real.exp (-c * y / a q) := by ring
            _ ≤ C / a q * Real.exp (-c * y / a q) :=
              mul_le_mul_of_nonneg_right hcoef hexp
    simpa only [hpq] using hmain


/-- A power times a negative exponential is uniformly bounded on `1 ≤ x`. -/
private theorem exists_rpow_mul_exp_neg_bound (r c : ℝ) (hr : 0 ≤ r) (hc : 0 < c) :
    ∃ E : ℝ, 0 < E ∧ ∀ x : ℝ, 1 ≤ x → x ^ r * Real.exp (-c * x) ≤ E := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r c hc).eventually
      (Iio_mem_nhds zero_lt_one))
  let E := max 1 ((max 1 N) ^ r)
  have hE : 0 < E := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨E, hE, fun x hx => ?_⟩
  rcases le_total N x with hNx | hxN
  · exact (hN x hNx).le.trans (le_max_left _ _)
  · have hx0 : 0 ≤ x := zero_le_one.trans hx
    have hxM : x ≤ max 1 N := hxN.trans (le_max_right _ _)
    have hp := Real.rpow_le_rpow hx0 hxM hr
    have he : Real.exp (-c * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le hx0])
    calc
      x ^ r * Real.exp (-c * x) ≤ (max 1 N) ^ r * 1 :=
        mul_le_mul hp he (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)
      _ ≤ E := by simpa only [mul_one, E] using le_max_right (1 : ℝ) ((max 1 N) ^ r)

/-- Forest masses are bounded by a multiple of the reciprocal generalized inverse. -/
private theorem exists_forestWeight_le_inverseNorming_aux {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (B : ℝ → ℕ)
    (hpos : ∀ x : ℝ, 1 ≤ B x)
    (hcross : ∀ x : ℝ, x ≤ a (B x))
    (hmin : ∀ {x : ℝ} {q : ℕ}, 1 ≤ q → x ≤ a q → B x ≤ q)
    (hzero : B 0 = 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ℓ q : ℕ,
      forestWeight μ ℓ q ≤ ENNReal.ofReal (C / (B (ℓ : ℝ) : ℝ)) := by
  obtain ⟨D, d, hD, hd, hW⟩ := exists_walkProb_neg_le_exp_aux h
  have hα : 0 < α := lt_trans zero_lt_one h.alpha_mem.1
  have hρ : 0 ≤ 1 / α := (one_div_pos.2 (by linarith [h.alpha_mem.1])).le
  have hδ : 0 < 1 / (2 * α) := by
    have : 0 < α := lt_trans zero_lt_one h.alpha_mem.1
    positivity
  obtain ⟨K, hK, hpot⟩ := (regularlyVaryingSeq h).exists_potter_global h.monotone h.pos hρ hδ
  let p := (1 / α - 1 / (2 * α))⁻¹
  have hbase : 0 < 1 / α - 1 / (2 * α) := by
    have hα : 0 < α := lt_trans zero_lt_one h.alpha_mem.1
    have : 1 / (2 * α) < 1 / α := one_div_lt_one_div_of_lt hα (by nlinarith)
    linarith
  have hp : 0 < p := by dsimp [p]; positivity
  obtain ⟨E, hE, hexp⟩ := exists_rpow_mul_exp_neg_bound (1 + p) d (by positivity) hd
  let C := 1 + D + 2 * D * K ^ p * E
  have hKE : 0 ≤ K ^ p * E := mul_nonneg (Real.rpow_nonneg hK.le _) hE.le
  have hC : 1 ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, hC, fun ℓ q => ?_⟩
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · norm_num only [Nat.cast_zero]
    rw [hzero, forestWeight_zero_left]
    split_ifs with hq
    · subst q
      norm_num only [Nat.cast_one, div_one]
      simpa using ENNReal.ofReal_le_ofReal hC
    · simp
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [forestWeight_eq_zero_of_lt _ (by omega)]
    simp
  have haq : 0 < a q := h.pos q hq
  let b := B (ℓ : ℝ)
  have hb : 1 ≤ b := hpos (ℓ : ℝ)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  let x := (ℓ : ℝ) / a q
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hreal : (forestWeight μ ℓ q).toReal ≤ D * x / q * Real.exp (-d * x) := by
    rw [forestWeight_toReal_eq μ hℓ hq]
    calc
      (ℓ : ℝ) / q * walkProb μ q (-(ℓ : ℤ)) ≤
          (ℓ : ℝ) / q * (D / a q * Real.exp (-d * ℓ / a q)) := by
        gcongr
        exact hW q ℓ hq
      _ = D * x / q * Real.exp (-d * x) := by
        dsimp [x]
        field_simp
  by_cases hx : x ≤ 1
  · have hℓa : (ℓ : ℝ) ≤ a q := (div_le_one haq).mp hx
    have hbq : b ≤ q := hmin hq hℓa
    have he : Real.exp (-d * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hd.le hx0.le])
    have hmain : (forestWeight μ ℓ q).toReal ≤ D / b := by
      calc
        (forestWeight μ ℓ q).toReal ≤ D * x / q * Real.exp (-d * x) := hreal
        _ ≤ D * x / q * 1 := mul_le_mul_of_nonneg_left he (by positivity)
        _ = D * x / q := mul_one _
        _ ≤ D * 1 / q := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx hD.le) (by positivity)
        _ = D / q := by rw [mul_one]
        _ ≤ D / b := div_le_div_of_nonneg_left hD.le hbR (by exact_mod_cast hbq)
    apply (ENNReal.toReal_le_toReal (forestWeight_ne_top _ _ _)
      ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ C / (b : ℝ))]
    exact hmain.trans (div_le_div_of_nonneg_right (by
      dsimp [C]
      nlinarith) hbR.le)
  · have hx1 : 1 < x := lt_of_not_ge hx
    have hq_lt : q < b := by
      by_contra hnot
      have hbq : b ≤ q := by omega
      have hab := hcross (ℓ : ℝ)
      have habq : a b ≤ a q := h.monotone hbq
      have hℓq : (ℓ : ℝ) ≤ a q := hab.trans habq
      have : x ≤ 1 := (div_le_one haq).mpr hℓq
      exact (not_le_of_gt hx1) this
    have hb2 : 2 ≤ b := by omega
    let y := b - 1
    have hy : 1 ≤ y := by dsimp [y]; omega
    have hqy : q ≤ y := by dsimp [y]; omega
    have hay : a y < ℓ := by
      apply lt_of_not_ge
      intro hle
      have := hmin hy hle
      dsimp [b, y] at this
      omega
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hax : x * a q = (ℓ : ℝ) := by dsimp [x]; field_simp
    have hlow := (hpot q y hq hqy).2
    let R := (y : ℝ) / q
    have hRpow : R ^ (1 / α - 1 / (2 * α)) ≤ K * x := by
      have hstep : R ^ (1 / α - 1 / (2 * α)) * a q ≤ K * x * a q := by
        calc
          R ^ (1 / α - 1 / (2 * α)) * a q ≤ K * a y := hlow
          _ ≤ K * (x * a q) := by
            apply mul_le_mul_of_nonneg_left _ hK.le
            rw [hax]
            exact hay.le
          _ = K * x * a q := by ring
      calc
        R ^ (1 / α - 1 / (2 * α)) = R ^ (1 / α - 1 / (2 * α)) * a q / a q := by
          field_simp
        _ ≤ K * x * a q / a q := div_le_div_of_nonneg_right hstep haq.le
        _ = K * x := by field_simp
    have hR : R ≤ (K * x) ^ p := by
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hRpow hp.le
      rw [← Real.rpow_mul (by positivity : 0 ≤ R)] at hh
      have hdp : (1 / α - 1 / (2 * α)) * p = 1 := by
        dsimp [p]
        field_simp [hα.ne', hbase.ne']
      rw [hdp, Real.rpow_one] at hh
      exact hh
    have hbq : (b : ℝ) / q ≤ 2 * (K * x) ^ p := by
      rw [div_le_iff₀ hqR]
      calc
        (b : ℝ) ≤ 2 * y := by exact_mod_cast (show b ≤ 2 * y by dsimp [y]; omega)
        _ = (2 * R) * q := by dsimp [R]; field_simp
        _ ≤ (2 * (K * x) ^ p) * q := by gcongr
    have hmain : (forestWeight μ ℓ q).toReal ≤
        (2 * D * K ^ p * E) / b := by
      apply (le_div_iff₀ hbR).2
      calc
        (forestWeight μ ℓ q).toReal * b ≤
            (D * x / q * Real.exp (-d * x)) * b :=
          mul_le_mul_of_nonneg_right hreal hbR.le
        _ = D * (x * ((b : ℝ) / q)) * Real.exp (-d * x) := by field_simp
        _ ≤ D * (x * (2 * (K * x) ^ p)) * Real.exp (-d * x) := by
          gcongr
        _ = 2 * D * K ^ p * (x ^ (1 + p) * Real.exp (-d * x)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          have hxpow : x ^ (1 + p) = x * x ^ p := by
            rw [Real.rpow_add hx0, Real.rpow_one]
          calc
            D * (x * (2 * (K ^ p * x ^ p))) * Real.exp (-d * x) =
                2 * D * K ^ p * ((x * x ^ p) * Real.exp (-d * x)) := by ring
            _ = 2 * D * K ^ p * (x ^ (1 + p) * Real.exp (-d * x)) := by
              rw [← hxpow]
        _ ≤ 2 * D * K ^ p * E :=
          mul_le_mul_of_nonneg_left (hexp x hx1.le) (by positivity)
    apply (ENNReal.toReal_le_toReal (forestWeight_ne_top _ _ _)
      ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ C / (b : ℝ))]
    exact hmain.trans (div_le_div_of_nonneg_right (by
      dsimp [C]
      nlinarith) hbR.le)

end BGW.StableTrees.Scalar.HeightTailAux
