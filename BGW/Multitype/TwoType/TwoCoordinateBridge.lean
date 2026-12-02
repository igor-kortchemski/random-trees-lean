/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.CountConditioning

/-!
# Finite two-coordinate weighted bridges

A two-coordinate bridge consists of pairs of nonnegative integers with prescribed length and
coordinate sums. Its step weight is a black atom times the white weighted-bridge normalizer
indexed by that pair. Finite path weights, normalizers and normalized laws therefore reuse the
scalar weighted-bridge and finite-weight PMF interfaces without probability or summability
assumptions.

The pair-step formula and endpoint normalizer factorization follow [FerayKortchemski2018].

Weights and normalizers take values in `ℝ≥0`; PMF atoms take values in `ℝ≥0∞`.
A normalized law
is defined only with a positive-normalizer proof. The unique admissible empty path has weight one,
while a length-zero path with a nonzero endpoint has normalizer zero and receives no junk law. The
scoped Fintype instance is activated with `open scoped BGW.Multitype.TwoType`.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace BGW.Multitype.TwoType

/-- Length-`n` paths in `ℕ × ℕ` whose first and second coordinate sums are respectively `a` and
`b`. This records endpoint sums only, with no excursion or positivity constraint. -/
def TwoCoordinateBridge (n a b : ℕ) :=
  {x : Fin n → ℕ × ℕ // (∑ i, (x i).1) = a ∧ (∑ i, (x i).2) = b}

/-- The endpoint-bounded pair paths form a finite type, by injection into functions valued in
`Fin (a+1) × Fin (b+1)`. The instance is scoped to this library namespace. -/
noncomputable scoped instance fintypeTwoCoordinateBridge (n a b : ℕ) :
    Fintype (TwoCoordinateBridge n a b) := by
  classical
  let e : TwoCoordinateBridge n a b → (Fin n → Fin (a + 1) × Fin (b + 1)) :=
    fun p i =>
      (⟨(p.val i).1, Nat.lt_succ_of_le (by
        calc
          (p.val i).1 ≤ ∑ j, (p.val j).1 :=
            Finset.single_le_sum (f := fun j : Fin n => (p.val j).1)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          _ = a := p.property.1)⟩,
       ⟨(p.val i).2, Nat.lt_succ_of_le (by
        calc
          (p.val i).2 ≤ ∑ j, (p.val j).2 :=
            Finset.single_le_sum (f := fun j : Fin n => (p.val j).2)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          _ = b := p.property.2)⟩)
  apply Fintype.ofInjective e
  intro p q h
  apply Subtype.ext
  funext i
  apply Prod.ext
  · exact congrArg Fin.val (congrArg Prod.fst (congrFun h i))
  · exact congrArg Fin.val (congrArg Prod.snd (congrFun h i))

-- Activate the scoped instance for the definitions below.
open scoped BGW.Multitype.TwoType

/-- At pair `(h,j)`, the unnormalized weight is the black atom at `h` times the total white weight
of `h` scalar steps with sum `j`. At `h = 0`, this is `w .even 0` when `j = 0` and zero otherwise,
by the scalar empty-normalizer API. -/
noncomputable def twoCoordinateStepWeight (w : VertexType → ℕ → ℝ≥0)
    (x : ℕ × ℕ) : ℝ≥0 :=
  w .even x.1 * BGW.Probability.WeightedBridge.normalizer (w .odd) x.1 x.2

/-- The weight of a pair path is the product of its two-coordinate step weights. -/
noncomputable def twoCoordinateWeight {n a b : ℕ} (w : VertexType → ℕ → ℝ≥0)
    (p : TwoCoordinateBridge n a b) : ℝ≥0 :=
  ∏ i, twoCoordinateStepWeight w (p.val i)

/-- The total finite weight on the length-`n`, endpoint-`(a,b)` pair-path cell. It is zero when the
cell is empty or every path has zero weight. -/
noncomputable def twoCoordinateNormalizer (w : VertexType → ℕ → ℝ≥0)
    (n a b : ℕ) : ℝ≥0 :=
  ∑ p : TwoCoordinateBridge n a b, twoCoordinateWeight w p

/-- The finite pair-path law obtained by normalizing `twoCoordinateWeight`. The positive-normalizer
argument excludes a junk PMF when the cell has zero total weight. -/
noncomputable def twoCoordinateLaw (w : VertexType → ℕ → ℝ≥0) (n a b : ℕ)
    (h : 0 < twoCoordinateNormalizer w n a b) : PMF (TwoCoordinateBridge n a b) :=
  BGW.Probability.weightedFinitePMFNNReal _ h

/-- A pair-path atom is its weight divided by the cell normalizer in `ℝ≥0∞`. -/
@[simp]
theorem twoCoordinateLaw_apply (w : VertexType → ℕ → ℝ≥0) (n a b : ℕ)
    (h : 0 < twoCoordinateNormalizer w n a b) (p : TwoCoordinateBridge n a b) :
    twoCoordinateLaw w n a b h p =
      (twoCoordinateWeight w p : ℝ≥0∞) / (twoCoordinateNormalizer w n a b : ℝ≥0∞) := by
  unfold twoCoordinateLaw BGW.Probability.weightedFinitePMFNNReal twoCoordinateNormalizer
  rw [BGW.Probability.weightedFinitePMF_apply, ENNReal.ofNNReal_finsetSum]

private def twoCoordinateBridgeEquiv {n a b : ℕ} :
    TwoCoordinateBridge n a b ≃
      BGW.Probability.WeightedBridge.Bridge n a ×
        BGW.Probability.WeightedBridge.Bridge n b where
  toFun p := (⟨fun i => (p.val i).1, p.property.1⟩,
    ⟨fun i => (p.val i).2, p.property.2⟩)
  invFun x := ⟨fun i => (x.1.val i, x.2.val i), x.1.property, x.2.property⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    apply Prod.ext <;> rfl
  right_inv x := rfl

private theorem weight_twoCoordinateBridgeEquiv {n a b : ℕ} (w : VertexType → ℕ → ℝ≥0)
    (p : TwoCoordinateBridge n a b) :
    BGW.Probability.WeightedBridge.weight (w .even) (twoCoordinateBridgeEquiv p).1 *
        ∏ i, BGW.Probability.WeightedBridge.normalizer (w .odd)
          ((twoCoordinateBridgeEquiv p).1.val i) ((twoCoordinateBridgeEquiv p).2.val i) =
      twoCoordinateWeight w p := by
  simp only [twoCoordinateWeight, twoCoordinateStepWeight, twoCoordinateBridgeEquiv,
    BGW.Probability.WeightedBridge.weight, Finset.prod_mul_distrib]
  rfl

/-- Flattening the white composition blocks gives the product of the black length-`n` normalizer
and the white length-`a` normalizer at the respective endpoints `a` and `b`. -/
theorem twoCoordinateNormalizer_eq_mul (w : VertexType → ℕ → ℝ≥0) (n a b : ℕ) :
    twoCoordinateNormalizer w n a b =
      BGW.Probability.WeightedBridge.normalizer (w .even) n a *
        BGW.Probability.WeightedBridge.normalizer (w .odd) a b := by
  classical
  symm
  calc
    BGW.Probability.WeightedBridge.normalizer (w .even) n a *
        BGW.Probability.WeightedBridge.normalizer (w .odd) a b =
        ∑ x : BGW.Probability.WeightedBridge.Bridge n a ×
          BGW.Probability.WeightedBridge.Bridge n b,
          BGW.Probability.WeightedBridge.weight (w .even) x.1 *
            ∏ i, BGW.Probability.WeightedBridge.normalizer (w .odd)
              (x.1.val i) (x.2.val i) :=
      BGW.Probability.WeightedBridge.normalizer_mul_eq_sum _ _ _ _ _
    _ = ∑ p : TwoCoordinateBridge n a b,
        BGW.Probability.WeightedBridge.weight (w .even) (twoCoordinateBridgeEquiv p).1 *
          ∏ i, BGW.Probability.WeightedBridge.normalizer (w .odd)
            ((twoCoordinateBridgeEquiv p).1.val i) ((twoCoordinateBridgeEquiv p).2.val i) :=
      (Equiv.sum_comp twoCoordinateBridgeEquiv _).symm
    _ = ∑ p : TwoCoordinateBridge n a b, twoCoordinateWeight w p := by
      apply Finset.sum_congr rfl
      intro p _
      exact weight_twoCoordinateBridgeEquiv w p
    _ = twoCoordinateNormalizer w n a b := rfl

/-- Tilting one pair step multiplies its weight by
`c_even*d_even^h*c_odd^h*d_odd^j`; the black `c_even` factor is present even at `(0,0)`. -/
theorem twoCoordinateStepWeight_tilt (w : VertexType → ℕ → ℝ≥0)
    (c d : VertexType → ℝ≥0) (x : ℕ × ℕ) :
    twoCoordinateStepWeight (twoTypeTilt w c d) x =
      (c .even * d .even ^ x.1 * c .odd ^ x.1 * d .odd ^ x.2) *
        twoCoordinateStepWeight w x := by
  simp only [twoCoordinateStepWeight, twoTypeTilt,
    BGW.Probability.WeightedBridge.tilt, BGW.Probability.WeightedBridge.normalizer_tilt]
  ac_rfl

/-- On an `(n,a,b)` cell, tilting multiplies each full path weight by
`c_even^n*d_even^a*c_odd^a*d_odd^b`. -/
theorem twoCoordinateWeight_tilt (w : VertexType → ℕ → ℝ≥0)
    (c d : VertexType → ℝ≥0) {n a b : ℕ} (p : TwoCoordinateBridge n a b) :
    twoCoordinateWeight (twoTypeTilt w c d) p =
      (c .even ^ n * d .even ^ a * c .odd ^ a * d .odd ^ b) * twoCoordinateWeight w p := by
  simp only [twoCoordinateWeight, twoCoordinateStepWeight_tilt, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
    p.property.1, p.property.2]

/-- The common path tilt factor also transforms the finite cell normalizer. -/
theorem twoCoordinateNormalizer_tilt (w : VertexType → ℕ → ℝ≥0)
    (c d : VertexType → ℝ≥0) (n a b : ℕ) :
    twoCoordinateNormalizer (twoTypeTilt w c d) n a b =
      (c .even ^ n * d .even ^ a * c .odd ^ a * d .odd ^ b) *
        twoCoordinateNormalizer w n a b := by
  unfold twoCoordinateNormalizer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact twoCoordinateWeight_tilt w c d p

/-- Exponential colour-dependent tilting does not change the normalized pair-path law. The
hypothesis `h'` forces the constant factor of `twoCoordinateNormalizer_tilt` to be nonzero; `h`
follows from `h'` and is retained only to type the right-hand side. -/
theorem twoCoordinateLaw_tilt (w : VertexType → ℕ → ℝ≥0) (c d : VertexType → ℝ≥0)
    (n a b : ℕ) (h : 0 < twoCoordinateNormalizer w n a b)
    (h' : 0 < twoCoordinateNormalizer (twoTypeTilt w c d) n a b) :
    twoCoordinateLaw (twoTypeTilt w c d) n a b h' = twoCoordinateLaw w n a b h := by
  have hk : c .even ^ n * d .even ^ a * c .odd ^ a * d .odd ^ b ≠ 0 := by
    intro hk
    rw [twoCoordinateNormalizer_tilt, hk] at h'
    simp at h'
  apply PMF.ext
  intro p
  rw [twoCoordinateLaw_apply, twoCoordinateLaw_apply, twoCoordinateWeight_tilt,
    twoCoordinateNormalizer_tilt]
  have hk' : ((c .even ^ n : ℝ≥0) : ℝ≥0∞) * ((d .even ^ a : ℝ≥0) : ℝ≥0∞) *
      ((c .odd ^ a : ℝ≥0) : ℝ≥0∞) * ((d .odd ^ b : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    simpa only [← ENNReal.coe_mul] using
      (show ((c .even ^ n * d .even ^ a * c .odd ^ a * d .odd ^ b : ℝ≥0) : ℝ≥0∞) ≠ 0 by
        exact_mod_cast hk)
  simpa only [ENNReal.coe_mul] using
    ENNReal.mul_div_mul_left (twoCoordinateWeight w p : ℝ≥0∞)
      (twoCoordinateNormalizer w n a b : ℝ≥0∞) hk' (by
        simp only [← ENNReal.coe_mul]
        exact ENNReal.coe_ne_top)

/-- The unique length-zero, endpoint-zero pair path has total weight one. -/
@[simp]
theorem twoCoordinateNormalizer_empty (w : VertexType → ℕ → ℝ≥0) :
    twoCoordinateNormalizer w 0 0 0 = 1 := by
  classical
  let empty : TwoCoordinateBridge 0 0 0 := ⟨Fin.elim0, by simp⟩
  have : Unique (TwoCoordinateBridge 0 0 0) :=
    { default := empty
      uniq := fun p => Subtype.ext (Subsingleton.elim _ _) }
  simp [twoCoordinateNormalizer, twoCoordinateWeight, twoCoordinateStepWeight]

/-- At the admissible empty endpoint, the normalized pair-path law is the point mass at the empty
path. -/
theorem twoCoordinateLaw_empty (w : VertexType → ℕ → ℝ≥0) :
    twoCoordinateLaw w 0 0 0 (by simp) =
      PMF.pure (⟨Fin.elim0, by simp⟩ : TwoCoordinateBridge 0 0 0) := by
  classical
  let empty : TwoCoordinateBridge 0 0 0 := ⟨Fin.elim0, by simp⟩
  have : Unique (TwoCoordinateBridge 0 0 0) :=
    { default := empty
      uniq := fun p => Subtype.ext (Subsingleton.elim _ _) }
  apply PMF.ext
  intro p
  have hp : p = empty := Subsingleton.elim _ _
  subst p
  rw [twoCoordinateLaw_apply]
  have hpure : (⟨Fin.elim0, by simp⟩ : TwoCoordinateBridge 0 0 0) = empty :=
    Subsingleton.elim _ _
  rw [hpure]
  simp [twoCoordinateWeight, twoCoordinateStepWeight, empty]
  exact (PMF.pure_apply_self _).symm

/-- A length-zero cell with a nonzero coordinate endpoint has no path and hence normalizer zero.
No normalized law is defined for this cell. -/
theorem twoCoordinateNormalizer_empty_of_ne_zero (w : VertexType → ℕ → ℝ≥0) {a b : ℕ}
    (h : a ≠ 0 ∨ b ≠ 0) : twoCoordinateNormalizer w 0 a b = 0 := by
  have : IsEmpty (TwoCoordinateBridge 0 a b) := ⟨fun p => by
    have ha : a = 0 := by simpa using p.property.1.symm
    have hb : b = 0 := by simpa using p.property.2.symm
    rcases h with ha' | hb'
    · exact ha' ha
    · exact hb' hb⟩
  simp [twoCoordinateNormalizer]

end BGW.Multitype.TwoType
