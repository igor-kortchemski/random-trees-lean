/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.TwoCoordinateBridge

/-!
Narrow concrete checks for the finite two-coordinate weighted-bridge interface.
-/

@[expose] public section

open scoped ENNReal NNReal

/--
error: failed to synthesize
  Fintype (BGW.Multitype.TwoType.TwoCoordinateBridge 2 2 1)
-/
#guard_msgs (error, substring := true) in
#synth Fintype (BGW.Multitype.TwoType.TwoCoordinateBridge 2 2 1)

open scoped BGW.Multitype.TwoType

namespace BGW.Multitype.TwoType


noncomputable example : Fintype (TwoCoordinateBridge 2 2 1) := inferInstance

private theorem normalizer_one (v : ℕ → ℝ≥0) (j : ℕ) :
    BGW.Probability.WeightedBridge.normalizer v 1 j = v j := by
  let p : BGW.Probability.WeightedBridge.Bridge 1 j := ⟨![j], by simp⟩
  have : Unique (BGW.Probability.WeightedBridge.Bridge 1 j) :=
    { default := p
      uniq := fun q => by
        apply Subtype.ext
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        simpa [p] using q.property }
  have hdefault : (default : BGW.Probability.WeightedBridge.Bridge 1 j) = p :=
    Subsingleton.elim _ _
  rw [BGW.Probability.WeightedBridge.normalizer, Fintype.sum_unique, hdefault]
  simp [BGW.Probability.WeightedBridge.weight, p]

private theorem normalizer_two_zero (v : ℕ → ℝ≥0) :
    BGW.Probability.WeightedBridge.normalizer v 2 0 = v 0 * v 0 := by
  let p : BGW.Probability.WeightedBridge.Bridge 2 0 := ⟨![0, 0], by decide⟩
  have : Unique (BGW.Probability.WeightedBridge.Bridge 2 0) :=
    { default := p
      uniq := fun q => by
        apply Subtype.ext
        funext i
        have hi := BGW.Probability.WeightedBridge.step_le q i
        fin_cases i <;> simpa [p] using Nat.eq_zero_of_le_zero hi }
  have hdefault : (default : BGW.Probability.WeightedBridge.Bridge 2 0) = p :=
    Subsingleton.elim _ _
  rw [BGW.Probability.WeightedBridge.normalizer, Fintype.sum_unique, hdefault]
  simp [BGW.Probability.WeightedBridge.weight, p, Fin.prod_univ_succ]

private theorem normalizer_two_one (v : ℕ → ℝ≥0) :
    BGW.Probability.WeightedBridge.normalizer v 2 1 = v 0 * v 1 + v 1 * v 0 := by
  classical
  let p : BGW.Probability.WeightedBridge.Bridge 2 1 := ⟨![0, 1], by decide⟩
  let q : BGW.Probability.WeightedBridge.Bridge 2 1 := ⟨![1, 0], by decide⟩
  have huniv : (Finset.univ : Finset (BGW.Probability.WeightedBridge.Bridge 2 1)) =
      {p, q} := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hr : (r.val 0 = 0 ∧ r.val 1 = 1) ∨ (r.val 0 = 1 ∧ r.val 1 = 0) := by
      have h := r.property
      simp [Fin.sum_univ_succ] at h
      omega
    rcases hr with hr | hr
    · left
      apply Subtype.ext
      funext i
      fin_cases i
      · simpa [p] using hr.1
      · simpa [p] using hr.2
    · right
      apply Subtype.ext
      funext i
      fin_cases i
      · simpa [q] using hr.1
      · simpa [q] using hr.2
  have hpq : p ≠ q := by
    intro h
    have hi := congrArg (fun x : BGW.Probability.WeightedBridge.Bridge 2 1 => x.val 0) h
    simp [p, q] at hi
  rw [BGW.Probability.WeightedBridge.normalizer, huniv,
    Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]
  simp [BGW.Probability.WeightedBridge.weight, p, q, Fin.prod_univ_succ]

private theorem normalizer_two_two (v : ℕ → ℝ≥0) :
    BGW.Probability.WeightedBridge.normalizer v 2 2 =
      v 0 * v 2 + v 1 * v 1 + v 2 * v 0 := by
  classical
  let p : BGW.Probability.WeightedBridge.Bridge 2 2 := ⟨![0, 2], by decide⟩
  let q : BGW.Probability.WeightedBridge.Bridge 2 2 := ⟨![1, 1], by decide⟩
  let r : BGW.Probability.WeightedBridge.Bridge 2 2 := ⟨![2, 0], by decide⟩
  have huniv : (Finset.univ : Finset (BGW.Probability.WeightedBridge.Bridge 2 2)) =
      {p, q, r} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hs : (s.val 0 = 0 ∧ s.val 1 = 2) ∨ (s.val 0 = 1 ∧ s.val 1 = 1) ∨
        (s.val 0 = 2 ∧ s.val 1 = 0) := by
      have h := s.property
      simp [Fin.sum_univ_succ] at h
      omega
    rcases hs with hs | hs | hs
    · left
      apply Subtype.ext
      funext i
      fin_cases i
      · simpa [p] using hs.1
      · simpa [p] using hs.2
    · right; left
      apply Subtype.ext
      funext i
      fin_cases i
      · simpa [q] using hs.1
      · simpa [q] using hs.2
    · right; right
      apply Subtype.ext
      funext i
      fin_cases i
      · simpa [r] using hs.1
      · simpa [r] using hs.2
  have hpq : p ≠ q := by
    intro h
    have hi := congrArg (fun x : BGW.Probability.WeightedBridge.Bridge 2 2 => x.val 0) h
    simp [p, q] at hi
  have hpr : p ≠ r := by
    intro h
    have hi := congrArg (fun x : BGW.Probability.WeightedBridge.Bridge 2 2 => x.val 0) h
    simp [p, r] at hi
  have hqr : q ≠ r := by
    intro h
    have hi := congrArg (fun x : BGW.Probability.WeightedBridge.Bridge 2 2 => x.val 0) h
    simp [q, r] at hi
  rw [BGW.Probability.WeightedBridge.normalizer, huniv,
    Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_insert (by simp [hqr]),
    Finset.sum_singleton]
  simp [BGW.Probability.WeightedBridge.weight, p, q, r, Fin.prod_univ_succ]
  ac_rfl

private def wConcrete : VertexType → ℕ → ℝ≥0
  | .even, 0 => 1
  | .even, 1 => 2
  | .even, 2 => 3
  | .even, _ + 3 => 0
  | .odd, 0 => 1
  | .odd, 1 => 2
  | .odd, _ + 2 => 0

private def p1 : TwoCoordinateBridge 2 2 1 := ⟨![(0, 0), (2, 1)], by decide⟩
private def p2 : TwoCoordinateBridge 2 2 1 := ⟨![(0, 1), (2, 0)], by decide⟩
private def p3 : TwoCoordinateBridge 2 2 1 := ⟨![(1, 0), (1, 1)], by decide⟩
private def p4 : TwoCoordinateBridge 2 2 1 := ⟨![(1, 1), (1, 0)], by decide⟩
private def p5 : TwoCoordinateBridge 2 2 1 := ⟨![(2, 0), (0, 1)], by decide⟩
private def p6 : TwoCoordinateBridge 2 2 1 := ⟨![(2, 1), (0, 0)], by decide⟩

example : twoCoordinateWeight wConcrete p1 = 12 := by
  simp [twoCoordinateWeight, twoCoordinateStepWeight, p1, wConcrete, normalizer_two_one,
    Fin.prod_univ_succ]
  norm_num

example : twoCoordinateWeight wConcrete p2 = 0 := by
  simp [twoCoordinateWeight, twoCoordinateStepWeight, p2, wConcrete,
    BGW.Probability.WeightedBridge.normalizer_empty_of_ne_zero, Fin.prod_univ_succ]

example : twoCoordinateWeight wConcrete p3 = 8 := by
  simp [twoCoordinateWeight, twoCoordinateStepWeight, p3, wConcrete, normalizer_one,
    Fin.prod_univ_succ]
  norm_num

example : twoCoordinateWeight wConcrete p4 = 8 := by
  simp [twoCoordinateWeight, twoCoordinateStepWeight, p4, wConcrete, normalizer_one,
    Fin.prod_univ_succ]
  norm_num

example : twoCoordinateWeight wConcrete p5 = 0 := by
  simp [twoCoordinateWeight, twoCoordinateStepWeight, p5, wConcrete, normalizer_two_zero,
    BGW.Probability.WeightedBridge.normalizer_empty_of_ne_zero, Fin.prod_univ_succ]

example : twoCoordinateWeight wConcrete p6 = 12 := by
  simp [twoCoordinateWeight, twoCoordinateStepWeight, p6, wConcrete,
    BGW.Probability.WeightedBridge.normalizer_empty, normalizer_two_one,
    Fin.prod_univ_succ]
  norm_num

example (w : VertexType → ℕ → ℝ≥0) :
    twoCoordinateNormalizer w 2 2 1 =
      (2 * w .even 0 * w .even 2 + w .even 1 ^ 2) * (2 * w .odd 0 * w .odd 1) := by
  rw [twoCoordinateNormalizer_eq_mul, normalizer_two_two, normalizer_two_one]
  ring

private theorem normalizerConcrete221 : twoCoordinateNormalizer wConcrete 2 2 1 = 40 := by
  rw [twoCoordinateNormalizer_eq_mul, normalizer_two_two, normalizer_two_one]
  norm_num [wConcrete]

example : BGW.Probability.WeightedBridge.normalizer (wConcrete .even) 2 2 = 10 := by
  rw [normalizer_two_two]
  norm_num [wConcrete]

example : BGW.Probability.WeightedBridge.normalizer (wConcrete .odd) 2 1 = 4 := by
  rw [normalizer_two_one]
  norm_num [wConcrete]

/-- Decidable equality for the explicit six-path enumeration. -/
noncomputable local instance : DecidableEq (TwoCoordinateBridge 2 2 1) := Classical.decEq _

private theorem hunivConcrete :
    (Finset.univ : Finset (TwoCoordinateBridge 2 2 1)) = {p1, p2, p3, p4, p5, p6} := by
  classical
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have ha := p.property.1
  have hb := p.property.2
  simp [Fin.sum_univ_succ] at ha hb
  have hc : ((p.val 0).1 = 0 ∧ (p.val 0).2 = 0 ∧
      (p.val 1).1 = 2 ∧ (p.val 1).2 = 1) ∨
      ((p.val 0).1 = 0 ∧ (p.val 0).2 = 1 ∧
        (p.val 1).1 = 2 ∧ (p.val 1).2 = 0) ∨
      ((p.val 0).1 = 1 ∧ (p.val 0).2 = 0 ∧
        (p.val 1).1 = 1 ∧ (p.val 1).2 = 1) ∨
      ((p.val 0).1 = 1 ∧ (p.val 0).2 = 1 ∧
        (p.val 1).1 = 1 ∧ (p.val 1).2 = 0) ∨
      ((p.val 0).1 = 2 ∧ (p.val 0).2 = 0 ∧
        (p.val 1).1 = 0 ∧ (p.val 1).2 = 1) ∨
      ((p.val 0).1 = 2 ∧ (p.val 0).2 = 1 ∧
        (p.val 1).1 = 0 ∧ (p.val 1).2 = 0) := by
    omega
  rcases hc with hc | hc | hc | hc | hc | hc
  · left
    apply Subtype.ext
    funext i
    fin_cases i <;> apply Prod.ext <;>
      simp [p1, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  · right; left
    apply Subtype.ext
    funext i
    fin_cases i <;> apply Prod.ext <;>
      simp [p2, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  · right; right; left
    apply Subtype.ext
    funext i
    fin_cases i <;> apply Prod.ext <;>
      simp [p3, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  · right; right; right; left
    apply Subtype.ext
    funext i
    fin_cases i <;> apply Prod.ext <;>
      simp [p4, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  · right; right; right; right; left
    apply Subtype.ext
    funext i
    fin_cases i <;> apply Prod.ext <;>
      simp [p5, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  · right; right; right; right; right
    apply Subtype.ext
    funext i
    fin_cases i <;> apply Prod.ext <;>
      simp [p6, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]

example : p3 ≠ p6 := by
  intro h
  have hi := congrArg (fun p : TwoCoordinateBridge 2 2 1 => (p.val 0).1) h
  norm_num [p3, p6] at hi

example (w : VertexType → ℕ → ℝ≥0) (he1 : 0 < w .even 1)
    (ho0 : 0 < w .odd 0) (ho1 : 0 < w .odd 1) : 0 < twoCoordinateWeight w p3 := by
  simp [twoCoordinateWeight, twoCoordinateStepWeight, p3, normalizer_one,
    Fin.prod_univ_succ]
  exact ⟨⟨he1, ho0⟩, he1, ho1⟩

example (w : VertexType → ℕ → ℝ≥0) (he2 : 0 < w .even 2) (he0 : 0 < w .even 0)
    (ho0 : 0 < w .odd 0) (ho1 : 0 < w .odd 1) : 0 < twoCoordinateWeight w p6 := by
  simp [twoCoordinateWeight, twoCoordinateStepWeight, p6,
    BGW.Probability.WeightedBridge.normalizer_empty, normalizer_two_one,
    Fin.prod_univ_succ]
  exact ⟨⟨he2, Or.inl ⟨ho0, ho1⟩⟩, he0⟩

example (w : VertexType → ℕ → ℝ≥0) (n a b : ℕ)
    (h : 0 < twoCoordinateNormalizer w n a b) (p : TwoCoordinateBridge n a b) :
    twoCoordinateLaw w n a b h p =
      (twoCoordinateWeight w p : ℝ≥0∞) /
        ∑ q : TwoCoordinateBridge n a b, (twoCoordinateWeight w q : ℝ≥0∞) := by
  unfold twoCoordinateLaw BGW.Probability.weightedFinitePMFNNReal
  rw [BGW.Probability.weightedFinitePMF_apply]

example (w : VertexType → ℕ → ℝ≥0) (n a b : ℕ)
    (h : 0 < twoCoordinateNormalizer w n a b) (p : TwoCoordinateBridge n a b) :
    twoCoordinateLaw w n a b h p =
      (twoCoordinateWeight w p : ℝ≥0∞) /
        ∑ q : TwoCoordinateBridge n a b, (twoCoordinateWeight w q : ℝ≥0∞) := by
  simp only [twoCoordinateLaw_apply, twoCoordinateNormalizer, ENNReal.ofNNReal_finsetSum]

private def cSmall : VertexType → ℝ≥0
  | .even => 2
  | .odd => 1

private def dZeroEven : VertexType → ℝ≥0
  | .even => 0
  | .odd => 1

private def qSmall : TwoCoordinateBridge 1 0 0 := ⟨![(0, 0)], by decide⟩

private theorem normalizerConcrete100 : twoCoordinateNormalizer wConcrete 1 0 0 = 1 := by
  rw [twoCoordinateNormalizer_eq_mul, normalizer_one,
    BGW.Probability.WeightedBridge.normalizer_empty]
  norm_num [wConcrete]

example : twoCoordinateStepWeight (twoTypeTilt wConcrete cSmall (d := fun _ => 1)) (0, 0) =
    2 * twoCoordinateStepWeight wConcrete (0, 0) := by
  rw [twoCoordinateStepWeight_tilt]
  norm_num [cSmall]

example : twoCoordinateWeight (twoTypeTilt wConcrete cSmall (d := fun _ => 1)) qSmall =
    2 * twoCoordinateWeight wConcrete qSmall := by
  rw [twoCoordinateWeight_tilt]
  norm_num [cSmall]

example : twoCoordinateNormalizer (twoTypeTilt wConcrete cSmall (d := fun _ => 1)) 1 0 0 =
    2 * twoCoordinateNormalizer wConcrete 1 0 0 := by
  rw [twoCoordinateNormalizer_tilt]
  norm_num [cSmall]

example : twoCoordinateStepWeight (twoTypeTilt wConcrete cSmall dZeroEven) (0, 0) =
    2 * twoCoordinateStepWeight wConcrete (0, 0) := by
  rw [twoCoordinateStepWeight_tilt]
  norm_num [cSmall, dZeroEven]

example : twoCoordinateWeight (twoTypeTilt wConcrete cSmall dZeroEven) qSmall =
    2 * twoCoordinateWeight wConcrete qSmall := by
  rw [twoCoordinateWeight_tilt]
  norm_num [cSmall, dZeroEven]

example : twoCoordinateNormalizer (twoTypeTilt wConcrete cSmall dZeroEven) 1 0 0 =
    2 * twoCoordinateNormalizer wConcrete 1 0 0 := by
  rw [twoCoordinateNormalizer_tilt]
  norm_num [cSmall, dZeroEven]

example : twoCoordinateLaw (twoTypeTilt wConcrete cSmall dZeroEven) 1 0 0
      (by
        rw [twoCoordinateNormalizer_tilt, normalizerConcrete100]
        norm_num [cSmall, dZeroEven]) qSmall =
    twoCoordinateLaw wConcrete 1 0 0 (by rw [normalizerConcrete100]; norm_num) qSmall := by
  have h : 0 < twoCoordinateNormalizer wConcrete 1 0 0 := by
    rw [normalizerConcrete100]
    norm_num
  have h' : 0 < twoCoordinateNormalizer (twoTypeTilt wConcrete cSmall dZeroEven) 1 0 0 := by
    rw [twoCoordinateNormalizer_tilt, normalizerConcrete100]
    norm_num [cSmall, dZeroEven]
  exact congrArg (fun μ => μ qSmall) (twoCoordinateLaw_tilt wConcrete cSmall dZeroEven 1 0 0 h h')

private def cNonunit : VertexType → ℝ≥0
  | .even => 2
  | .odd => 3

private def dNonunit : VertexType → ℝ≥0
  | .even => 5
  | .odd => 7

example : twoCoordinateWeight (twoTypeTilt wConcrete cNonunit dNonunit) p3 =
    6300 * twoCoordinateWeight wConcrete p3 := by
  rw [twoCoordinateWeight_tilt]
  norm_num [cNonunit, dNonunit]

example : twoCoordinateLaw (twoTypeTilt wConcrete cNonunit dNonunit) 2 2 1
      (by
        rw [twoCoordinateNormalizer_tilt, normalizerConcrete221]
        norm_num [cNonunit, dNonunit]) p3 =
    twoCoordinateLaw wConcrete 2 2 1 (by rw [normalizerConcrete221]; norm_num) p3 := by
  have h : 0 < twoCoordinateNormalizer wConcrete 2 2 1 := by
    rw [normalizerConcrete221]
    norm_num
  have h' : 0 < twoCoordinateNormalizer (twoTypeTilt wConcrete cNonunit dNonunit) 2 2 1 := by
    rw [twoCoordinateNormalizer_tilt, normalizerConcrete221]
    norm_num [cNonunit, dNonunit]
  exact congrArg (fun μ => μ p3)
    (twoCoordinateLaw_tilt wConcrete cNonunit dNonunit 2 2 1 h h')

noncomputable example (n K : ℕ) (hK : 1 ≤ K) (hKn : K < n)
    (w : VertexType → ℕ → ℝ≥0)
    (hb : 0 < twoCoordinateNormalizer w (n - K) (K + 1) (n - K - 1))
    (ht : 0 < rootCountNormalizer (Function.update w .even (degreeShift (w .even)))
      w .even (n - K) (K + 1)) :
    Subtype (fun (_ : PMF (TwoCoordinateBridge (n - K) (K + 1) (n - K - 1)) ×
        PMF (CountCell .even (n - K) (K + 1))) =>
      2 ≤ K + 1 ∧ n - K - 1 + 1 = n - K) :=
  ⟨⟨twoCoordinateLaw w _ _ _ hb, rootCountPMF
    (Function.update w .even (degreeShift (w .even))) w .even _ _ ht⟩, by omega⟩

private def twoCoordinateBridgeFixture : TwoCoordinateBridge 1 2 0 := ⟨![(2, 0)], by decide⟩

example (w : VertexType → ℕ → ℝ≥0) (h : 0 < twoCoordinateNormalizer w 1 2 0) :
    twoCoordinateLaw w 1 2 0 h twoCoordinateBridgeFixture = 1 := by
  have : Unique (TwoCoordinateBridge 1 2 0) :=
    { default := twoCoordinateBridgeFixture
      uniq := fun q => by
        apply Subtype.ext
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        apply Prod.ext
        · simpa [twoCoordinateBridgeFixture] using q.property.1
        · simpa [twoCoordinateBridgeFixture] using q.property.2 }
  have hdefault : (default : TwoCoordinateBridge 1 2 0) = twoCoordinateBridgeFixture := Subsingleton.elim _ _
  have hn : twoCoordinateNormalizer w 1 2 0 = twoCoordinateWeight w twoCoordinateBridgeFixture := by
    rw [twoCoordinateNormalizer, Fintype.sum_unique, hdefault]
  have hw : twoCoordinateWeight w twoCoordinateBridgeFixture ≠ 0 := by
    rw [← hn]
    exact ne_of_gt h
  rw [twoCoordinateLaw_apply, hn]
  exact ENNReal.div_self (by exact_mod_cast hw) ENNReal.coe_ne_top

example (w : VertexType → ℕ → ℝ≥0) : ¬ 0 < twoCoordinateNormalizer w 0 1 0 := by
  rw [twoCoordinateNormalizer_empty_of_ne_zero w (Or.inl (by decide))]
  norm_num

example (w : VertexType → ℕ → ℝ≥0) : ¬ 0 < twoCoordinateNormalizer w 1 0 1 := by
  rw [twoCoordinateNormalizer_eq_mul,
    BGW.Probability.WeightedBridge.normalizer_empty_of_ne_zero _ (by decide)]
  simp

example : twoCoordinateNormalizer wConcrete 0 0 0 = 1 := by simp

example : twoCoordinateLaw wConcrete 0 0 0 (by simp) =
    PMF.pure (⟨Fin.elim0, by simp⟩ : TwoCoordinateBridge 0 0 0) := by
  exact twoCoordinateLaw_empty wConcrete

private def wRoot : VertexType → ℕ → ℝ≥0
  | .even, 0 => 1
  | .even, 1 => 2
  | .even, 2 => 0
  | .even, _ + 3 => 0
  | .odd, 0 => 1
  | .odd, 1 => 2
  | .odd, _ + 2 => 0

private def treeRoot : CountCell .even 1 2 :=
  ⟨⟨.node [.leaf, .leaf], .even⟩, rfl, by simp [count], by simp [count]⟩

private theorem treeRoot_unique (t : CountCell .even 1 2) : t = treeRoot := by
  obtain ⟨⟨tree, rt⟩, hr, ha, hb⟩ := t
  change rt = .even at hr
  subst rt
  cases tree with
  | node ts =>
    change (parityDegrees (.node ts)).1.length = 1 at ha
    change (parityDegrees (.node ts)).2.length = 2 at hb
    have hs := parityDegrees_sums (.node ts)
    rw [parityDegrees_node] at ha hb hs
    change ((ts.map fun t => (parityDegrees t).1).flatten).length = 2 at hb
    have htail : ((ts.map fun t => (parityDegrees t).2).flatten).length = 0 := by
      simp only [List.length_cons] at ha
      omega
    have htail_sum : ((ts.map fun t => (parityDegrees t).2).flatten).sum = 0 := by
      rw [List.length_eq_zero_iff.mp htail]
      rfl
    have hs1 := hs.1
    have hs2 := hs.2
    change ((ts.map fun t => (parityDegrees t).1).flatten).sum + 1 =
      (ts.length :: (ts.map fun t => (parityDegrees t).2).flatten).length at hs2
    rw [List.sum_cons, htail_sum, hb] at hs1
    have hts : ts.length = 2 := by omega
    have hodd : ((ts.map fun t => (parityDegrees t).1).flatten).sum = 0 := by
      rw [List.length_cons, htail] at hs2
      omega
    cases ts with
    | nil => simp at hts
    | cons t0 ts =>
      cases ts with
      | nil => simp at hts
      | cons t1 ts =>
        cases ts with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
            List.append_nil] at hb hodd
          rw [parityDegrees_fst_eq_cons t0, parityDegrees_fst_eq_cons t1] at hb hodd
          simp only [List.length_append, List.length_cons, List.sum_append,
            List.sum_cons] at hb hodd
          have hd0 : t0.rootDegree = 0 := by omega
          have hd1 : t1.rootDegree = 0 := by omega
          have hc0 : t0.children = [] := by
            apply List.length_eq_zero_iff.mp
            simpa [BGW.PlaneTree.rootDegree] using hd0
          have hc1 : t1.children = [] := by
            apply List.length_eq_zero_iff.mp
            simpa [BGW.PlaneTree.rootDegree] using hd1
          have ht0 : t0 = .leaf := by
            rw [← BGW.PlaneTree.node_children t0, hc0]
            rfl
          have ht1 : t1 = .leaf := by
            rw [← BGW.PlaneTree.node_children t1, hc1]
            rfl
          subst t0
          subst t1
          apply Subtype.ext
          rfl
        | cons t2 ts => simp at hts

private theorem rootWeightConcrete :
    rootTwoTypeWeight (Function.update wRoot .even (degreeShift (wRoot .even)))
      wRoot treeRoot.1 = wRoot .even 1 * wRoot .odd 0 ^ 2 := by
  unfold treeRoot
  rw [rootTwoTypeWeight_mk_even]
  simp [parityDegrees_node, wRoot]

private theorem rootNormalizerConcrete :
    rootCountNormalizer (Function.update wRoot .even (degreeShift (wRoot .even)))
      wRoot .even 1 2 = wRoot .even 1 * wRoot .odd 0 ^ 2 := by
  have : Unique (CountCell .even 1 2) :=
    { default := treeRoot
      uniq := treeRoot_unique }
  have hdefault : (default : CountCell .even 1 2) = treeRoot := Subsingleton.elim _ _
  rw [rootCountNormalizer, Fintype.sum_unique, hdefault, rootWeightConcrete]

example : twoTypeWeight wRoot treeRoot.1 = 0 := by
  change (parityWeights (wRoot .even) (wRoot .odd) treeRoot.1.tree).1 = 0
  rw [parityWeights_fst_eq_prod_parityDegrees]
  simp [treeRoot, parityDegrees_node, wRoot]

example : rootCountPMF (Function.update wRoot .even (degreeShift (wRoot .even)))
    wRoot .even 1 2 (by
      rw [rootNormalizerConcrete]
      norm_num [wRoot]) treeRoot = 1 := by
  have hw : rootTwoTypeWeight (Function.update wRoot .even (degreeShift (wRoot .even)))
      wRoot treeRoot.1 ≠ 0 := by
    rw [rootWeightConcrete]
    norm_num [wRoot]
  rw [rootCountPMF_apply, rootNormalizerConcrete, ← rootWeightConcrete]
  exact ENNReal.div_self (by exact_mod_cast hw) ENNReal.coe_ne_top

end BGW.Multitype.TwoType
