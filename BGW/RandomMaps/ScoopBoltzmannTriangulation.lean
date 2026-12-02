/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.Scoop
public import BGW.RandomMaps.ScoopLawAuxBase
public import BGW.RandomMaps.SimpleBoundaryTriangulationEnumeration
public import BGW.RandomMaps.ScoopBoltzmannTriangulationAuxTree
public import BGW.RandomMaps.ScoopBoltzmannTriangulationAuxSums
public import BGW.RandomMaps.ScoopBoltzmannTriangulationAuxWeights
import all BGW.RandomMaps.ScoopBoltzmannTriangulationAuxPrivate
public import BGW.Multitype.TwoType.GeometricReduction
public import Mathlib.Probability.ConditionalProbability

/-!
# Exposure-Boltzmann triangulations through the scoop bijection

The exposure weight of a boundary triangulation is
$r_c^{|V(T)|}12^{-|\partial T|}a^{|\mathcal E(T)|}$, where $\mathcal E(T)$ is the set of
exterior (exposed) vertices. It is factored through the scoop bijection into a common
per-vertex power, a two-type tree weight, and independent critical partition functions attached
to the black vertices. The filling weight uses inner vertices, whereas the exposure weight uses
total vertices.

The distinguished perimeter-zero vertex map has one exposed and one total vertex,
empty fillings, and the one-vertex tree. Thus the full `gwQ` formula also covers
tree size one, without enlarging the domain of the scoop bijection. At positive
perimeter $n$, conditioning the exposure measure and projecting to the scoop tree
gives the two-type law on trees of size $n+1$, followed by the
Janson--Stefansson reduction to a one-type simply generated law.

For $a>0$, the white offspring weights are geometric. At $a=0$, the white
parameter is $\xi=1$ and every white offspring weight is zero; the weights are a
probability law only on the positive parameter domain.
-/


public section

noncomputable section

open MeasureTheory ProbabilityTheory
open BGW.PlaneTree BGW.Looptrees
open scoped ENNReal NNReal

namespace BGW.RandomMaps

/-! ### Proof dependencies

The `import all` of `BGW.RandomMaps.ScoopBoltzmannTriangulationAuxPrivate` is used only in
proofs. -/

/-! ## Critical constants and filling coefficients -/

/-- The constant `γ = sqrt 3 - 1`. -/
def criticalExposureGamma : ℝ≥0 := Real.toNNReal (Real.sqrt 3 - 1)

/-- The white geometric parameter `ξ = γ / (γ + 2a)`. At `a = 0`, `ξ = 1`. -/
def criticalExposureXi (a : ℝ≥0) : ℝ≥0 :=
  criticalExposureGamma / (criticalExposureGamma + 2 * a)

/-- The black-offspring normalizer `Z_• = γ r_c / 2`. -/
def criticalBlackNormalizer : ℝ≥0 :=
  criticalExposureGamma * criticalExposureRadius / 2

/-- The common per-vertex factor `r_c (2a + γ) / 2`. -/
def criticalExposureTreeFactor (a : ℝ≥0) : ℝ≥0 :=
  criticalExposureRadius * (2 * a + criticalExposureGamma) / 2
/-- The coefficient `q_p = 12^(-p) W_p(r_c)`. The finiteness theorem fences
`ENNReal.toNNReal`. -/
def criticalQ (p : ℕ) : ℝ≥0 :=
  ((12 : ℝ≥0∞)⁻¹ ^ p * criticalFillingPartition p).toNNReal
/-- Representative-free formula for `q_p`. -/
theorem coe_criticalQ (p : ℕ) :
    (criticalQ p : ℝ≥0∞) = (12 : ℝ≥0∞)⁻¹ ^ p * criticalFillingPartition p := by
  apply ENNReal.coe_toNNReal
  exact ENNReal.mul_ne_top (by simp) (criticalFillingPartition_ne_top p)
/-- The normalized black offspring law `μ_•(k) = q_(k+1) / Z_•`. -/
def criticalBlackOffspring (k : ℕ) : ℝ≥0 :=
  criticalBlackNormalizer⁻¹ * criticalQ (k + 1)
/-- The two-type weight system, white at even depth and black at odd depth. It is a probability
weight system on the positive parameter domain, not at `a = 0`. -/
def exposureTwoTypeWeights (a : ℝ≥0) :
    BGW.Multitype.TwoType.VertexType → ℕ → ℝ≥0 :=
  BGW.Multitype.TwoType.geometricWeights
    (1 - criticalExposureXi a) (criticalExposureXi a) criticalBlackOffspring
/-- The white offspring weights are the `.even` projection of the geometric specialization.
For `0 < a` these form a law; at `a = 0` they are identically zero because `ξ = 1`. -/
def criticalWhiteOffspring (a : ℝ≥0) (k : ℕ) : ℝ≥0 :=
  exposureTwoTypeWeights a .even k
/-- `γ` is positive. -/
theorem criticalExposureGamma_pos : 0 < criticalExposureGamma := by
  apply Real.toNNReal_pos.mpr
  apply sub_pos.mpr
  rw [← Real.sqrt_one]
  gcongr; norm_num
/-- `0 < ξ < 1` for `0 < a`. -/
theorem criticalExposureXi_pos_and_lt_one {a : ℝ≥0} (ha : 0 < a) :
    0 < criticalExposureXi a ∧ criticalExposureXi a < 1 := by
  have hγ := criticalExposureGamma_pos
  have hden : 0 < criticalExposureGamma + 2 * a :=
    add_pos hγ (mul_pos (by norm_num) ha)
  refine ⟨div_pos hγ hden, (div_lt_one hden).mpr ?_⟩
  exact lt_add_of_pos_right _ (mul_pos (by norm_num) ha)
private theorem coe_criticalExposureGamma :
    (criticalExposureGamma : ℝ) = Real.sqrt 3 - 1 := by
  apply Real.coe_toNNReal
  apply sub_nonneg.mpr
  rw [← Real.sqrt_one]
  gcongr; norm_num
private theorem coe_criticalBlackNormalizer :
    (criticalBlackNormalizer : ℝ) =
      (Real.sqrt 3 - 1) * (criticalExposureRadius : ℝ) / 2 := by
  simp [criticalBlackNormalizer, coe_criticalExposureGamma]
private theorem coe_criticalQ_real (k : ℕ) :
    (criticalQ (k + 1) : ℝ) =
      (criticalFillingPartition (k + 1)).toReal * (1 / 12 : ℝ) ^ (k + 1) := by
  have h := congrArg ENNReal.toReal (coe_criticalQ (k + 1))
  simpa [ENNReal.toReal_mul, mul_comm] using h
/-- Black normalization follows from the positive-perimeter endpoint identity
`hasSum_criticalFillingPartition_endpoint`. -/
theorem hasSum_criticalBlackOffspring : HasSum criticalBlackOffspring 1 := by
  let e : ℕ ≃ {p : ℕ // 1 ≤ p} :=
    { toFun := fun n => ⟨n + 1, by omega⟩
      invFun := fun p => p.1 - 1
      left_inv := fun n => by dsimp
      right_inv := fun p => by apply Subtype.ext; dsimp; omega }
  have hpoint (p : {p : ℕ // 1 ≤ p}) : (criticalQ p.1 : ℝ) =
      (criticalFillingPartition p.1).toReal * (1 / 12 : ℝ) ^ p.1 := by
    obtain ⟨p, hp⟩ := p
    cases p with
    | zero => omega
    | succ k => simpa using coe_criticalQ_real k
  have hend : HasSum (fun p : {p : ℕ // 1 ≤ p} => (criticalQ p.1 : ℝ))
      ((Real.sqrt 3 - 1) * (criticalExposureRadius : ℝ) / 2) := by
    convert hasSum_criticalFillingPartition_endpoint using 1
    funext p
    exact hpoint p
  have hreal : HasSum (fun k : ℕ => (criticalQ (k + 1) : ℝ))
      ((Real.sqrt 3 - 1) * (criticalExposureRadius : ℝ) / 2) := by
    simpa only [Function.comp_def, e, Equiv.coe_fn_mk] using e.hasSum_iff.mpr hend
  have hnn : HasSum (fun k : ℕ => criticalQ (k + 1)) criticalBlackNormalizer := by
    rw [← coe_criticalBlackNormalizer] at hreal
    exact NNReal.hasSum_coe.mp hreal
  have hZ : criticalBlackNormalizer ≠ 0 :=
    (div_pos (mul_pos criticalExposureGamma_pos criticalExposureRadius_pos)
      (by norm_num)).ne'
  have hs := hnn.mul_left criticalBlackNormalizer⁻¹
  rw [inv_mul_cancel₀ hZ] at hs
  change HasSum (fun k => criticalBlackNormalizer⁻¹ * criticalQ (k + 1)) 1
  exact hs
private theorem criticalExposureXi_le_one (a : ℝ≥0) : criticalExposureXi a ≤ 1 := by
  have hden : 0 < criticalExposureGamma + 2 * a :=
    add_pos_of_pos_of_nonneg criticalExposureGamma_pos (by positivity)
  apply (div_le_one hden).mpr
  exact le_add_of_nonneg_right (by positivity)
private theorem treeFactor_mul_one_sub_xi (a : ℝ≥0) :
    criticalExposureTreeFactor a * (1 - criticalExposureXi a) =
      a * criticalExposureRadius := by
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_sub (criticalExposureXi_le_one a), NNReal.coe_one]
  simp only [criticalExposureTreeFactor, criticalExposureXi, NNReal.coe_mul,
    NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat]
  have hγ : (0 : ℝ) < (criticalExposureGamma : ℝ) := by
    exact_mod_cast criticalExposureGamma_pos
  have hden : (criticalExposureGamma : ℝ) + 2 * (a : ℝ) ≠ 0 := by positivity
  field_simp
  ring
private theorem treeFactor_mul_xi (a : ℝ≥0) :
    criticalExposureTreeFactor a * criticalExposureXi a = criticalBlackNormalizer := by
  apply NNReal.eq
  simp only [criticalExposureTreeFactor, criticalBlackNormalizer, criticalExposureXi,
    NNReal.coe_mul, NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat]
  have hγ : (0 : ℝ) < (criticalExposureGamma : ℝ) := by
    exact_mod_cast criticalExposureGamma_pos
  have hden : (criticalExposureGamma : ℝ) + 2 * (a : ℝ) ≠ 0 := by positivity
  field_simp
  ring
private theorem treeFactor_pos {a : ℝ≥0} (ha : 0 < a) : 0 < criticalExposureTreeFactor a := by
  exact div_pos (mul_pos criticalExposureRadius_pos
    (add_pos (mul_pos (by norm_num) ha) criticalExposureGamma_pos)) (by norm_num)
/-- The white offspring weights sum to one for `0 < a`. -/
theorem hasSum_criticalWhiteOffspring {a : ℝ≥0} (ha : 0 < a) :
    HasSum (criticalWhiteOffspring a) 1 := by
  obtain ⟨_, hξ1⟩ := criticalExposureXi_pos_and_lt_one ha
  have hs := (NNReal.hasSum_geometric hξ1).mul_left (1 - criticalExposureXi a)
  rw [mul_inv_cancel₀ (tsub_pos_iff_lt.mpr hξ1).ne'] at hs
  exact hs
/-- The black normalizer is `q` divided by the normalized offspring atom. -/
theorem criticalQ_eq_normalizer_mul_offspring (k : ℕ) :
    criticalQ (k + 1) = criticalBlackNormalizer * criticalBlackOffspring k := by
  have hZ : criticalBlackNormalizer ≠ 0 :=
    (div_pos (mul_pos criticalExposureGamma_pos criticalExposureRadius_pos)
      (by norm_num)).ne'
  simp only [criticalBlackOffspring, ← mul_assoc]
  rw [mul_inv_cancel₀ hZ, one_mul]
/-- The perimeter-one monogon makes the first black offspring atom positive. -/
theorem criticalBlackOffspring_zero_pos : 0 < criticalBlackOffspring 0 := by
  have hZ : 0 < criticalBlackNormalizer :=
    div_pos (mul_pos criticalExposureGamma_pos criticalExposureRadius_pos) (by norm_num)
  have hQ : 0 < criticalQ 1 := by
    apply ENNReal.toNNReal_pos
    · apply mul_ne_zero
      · exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
      · exact criticalFillingPartition_one_pos.ne'
    · exact ENNReal.mul_ne_top (by simp) (criticalFillingPartition_ne_top 1)
  exact mul_pos (inv_pos.mpr hZ) (by simpa using hQ)
/-- Every white geometric atom is positive for `0 < a`. -/
theorem criticalWhiteOffspring_pos {a : ℝ≥0} (ha0 : 0 < a) (k : ℕ) :
    0 < criticalWhiteOffspring a k := by
  obtain ⟨hξ0, hξ1⟩ := criticalExposureXi_pos_and_lt_one ha0
  exact mul_pos (tsub_pos_iff_lt.mpr hξ1) (pow_pos hξ0 k)
/-! ## Triangulation filling fibres -/
/-- The product of critical filling weights at the black vertices. -/
def criticalScoopWeight (D : ScoopData) : ℝ≥0 :=
  ∏ᶠ b : BlackVertex D.1.1, criticalFillingWeight (D.2 b).1
/-- Total filling weight in one scoop-tree fibre. -/
def criticalScoopedTreeWeight (t : ScoopTree) : ℝ≥0∞ :=
  ∑' D : ScoopFibre t, (criticalScoopWeight D.1 : ℝ≥0∞)
/-- Independent filling partitions attached to the black vertices. -/
def criticalBlackFillingWeight (t : PlaneTree) : ℝ≥0∞ :=
  ∏ᶠ b : BlackVertex t, criticalFillingPartition (childCount t b.1.1 + 1)
/-- The independent filling-fibre sum specialized to triangulations. -/
theorem sum_criticalScoopWeight (t : ScoopTree) :
    criticalScoopedTreeWeight t = criticalBlackFillingWeight t.1 := by
  classical
  let _ : Finite (BlackVertex t.1) :=
    Finite.of_injective (fun b : BlackVertex t.1 => b.1) Subtype.val_injective
  let _ := Fintype.ofFinite (BlackVertex t.1)
  let E : ScoopFibre t ≃ (∀ b : BlackVertex t.1,
      SimpleFilling (childCount t.1 b.1.1 + 1)) :=
    { toFun := fun D => D.2 ▸ D.1.2
      invFun := fun f => ⟨⟨t, f⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨u, f⟩, rfl⟩
        rfl
      right_inv := fun f => rfl }
  calc
    criticalScoopedTreeWeight t = ∑' f : (∀ b : BlackVertex t.1,
        SimpleFilling (childCount t.1 b.1.1 + 1)),
        (criticalScoopWeight (E.symm f) : ℝ≥0∞) := by
      simpa [criticalScoopedTreeWeight] using
        E.tsum_eq (fun f => (criticalScoopWeight (E.symm f) : ℝ≥0∞))
    _ = ∑' f : (∀ b : BlackVertex t.1,
        SimpleFilling (childCount t.1 b.1.1 + 1)),
        ∏ b, (criticalFillingWeight (f b).1 : ℝ≥0∞) := by
      apply tsum_congr
      intro f
      simp [E, criticalScoopWeight, finprod_eq_prod_of_fintype, ENNReal.ofNNReal_finsetProd]
    _ = ∏ b : BlackVertex t.1, ∑' F : SimpleFilling (childCount t.1 b.1.1 + 1),
        (criticalFillingWeight F.1 : ℝ≥0∞) :=
      ScoopBoltzmannTriangulationAux.tsum_pi_prod (M := fun b : BlackVertex t.1 =>
        SimpleFilling (childCount t.1 b.1.1 + 1))
        (v := fun _ F => (criticalFillingWeight F.1 : ℝ≥0∞))
    _ = criticalBlackFillingWeight t.1 := by
      simp [criticalBlackFillingWeight, criticalFillingPartition_def,
        finprod_eq_prod_of_fintype]
/-- `Σ_•(k_u+1) = |t| - 1`, equivalently the black degrees sum to the perimeter. -/
private theorem finsum_childCount_add_one_blackVertex_sub_one (t : ScoopTree) :
    (∑ᶠ b : BlackVertex t.1, (childCount t.1 b.1.1 + 1)) = t.1.size - 1 := by
  exact ScoopBoltzmannTriangulationAux.finsum_one_add_childCount_blackVertex t.1
/-- The source product after `q`-normalization but before the white-count identity. -/
theorem criticalFibre_eq_white_mul_blackQ (t : ScoopTree) (a : ℝ≥0) :
    ((a * criticalExposureRadius) ^ Nat.card (WhiteVertex t.1) : ℝ≥0) *
        (12 : ℝ≥0∞)⁻¹ ^ (t.1.size - 1) * criticalScoopedTreeWeight t =
      ((a * criticalExposureRadius) ^ Nat.card (WhiteVertex t.1) : ℝ≥0∞) *
        ∏ᶠ b : BlackVertex t.1, (criticalQ (childCount t.1 b.1.1 + 1) : ℝ≥0∞) := by
  classical
  let _ : Finite (BlackVertex t.1) :=
    Finite.of_injective (fun b : BlackVertex t.1 => b.1) Subtype.val_injective
  let _ := Fintype.ofFinite (BlackVertex t.1)
  rw [sum_criticalScoopWeight, criticalBlackFillingWeight, finprod_eq_prod_of_fintype,
    ← finsum_childCount_add_one_blackVertex_sub_one t]
  simp_rw [coe_criticalQ]
  rw [ENNReal.coe_pow]
  rw [finprod_eq_prod_of_fintype, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← finsum_eq_sum_of_fintype, ENNReal.coe_mul]
  ac_rfl
/-! ## The full exposure carrier, including the singleton -/
/-- The extended carrier of general boundary maps, with a distinguished perimeter-zero
vertex map `none`. This is definitionally `OptionalBoundaryMap`; the exposure weight tests whether
a map is a triangulation. -/
abbrev ExposureBoundaryMap : Type := OptionalBoundaryMap
namespace ExposureBoundaryMap
/-- Perimeter, with the distinguished vertex assigned zero. -/
def perimeter : ExposureBoundaryMap → ℕ
  | none => 0
  | some M => M.2.perimeter
/-- The component tree, with the distinguished white singleton for `none`. -/
def scoopTree : ExposureBoundaryMap → PlaneTree
  | none => PlaneTree.leaf
  | some M => M.2.scoopSplit.1.1
/-- Exposed vertices are precisely the white vertices of the scoop tree. -/
def exposedVertexCount (M : ExposureBoundaryMap) : ℕ :=
  Nat.card (WhiteVertex M.scoopTree)
/-- Total vertices: exposed plus inner vertices; the singleton has one. -/
def totalVertexCount : ExposureBoundaryMap → ℕ
  | none => 1
  | some M => M.2.innerVertexCount + exposedVertexCount (some M)
/-- The white-vertex count equals the exterior-vertex count on a quotient representative. -/
theorem exposedVertexCount_some_ofRaw {m : ℕ} (R : RawBoundaryMap m) :
    exposedVertexCount (some ⟨m, BoundaryMap.ofRaw R⟩) = Nat.card R.ExteriorVertex := by
  rw [ExposureBoundaryMap.exposedVertexCount, ExposureBoundaryMap.scoopTree,
    BoundaryMap.scoopSplit_fst_fst, BoundaryMap.scoopTree_ofRaw,
    R.natCard_whiteVertex_scoopTree]
/-- Total vertices are all vertex orbits, divided into exterior and inner orbits. -/
theorem totalVertexCount_some_ofRaw {m : ℕ} (R : RawBoundaryMap m) :
    totalVertexCount (some ⟨m, BoundaryMap.ofRaw R⟩) =
      Nat.card (OrbitClass R.rotation.vertex) := by
  change (BoundaryMap.ofRaw R).innerVertexCount +
    exposedVertexCount (some ⟨m, BoundaryMap.ofRaw R⟩) = _
  rw [exposedVertexCount_some_ofRaw, BoundaryMap.innerVertexCount_ofRaw,
    Nat.add_comm]
  exact card_exterior_add_inner_aux R
/-- The size/perimeter identity also holds at the distinguished perimeter-zero vertex. -/
theorem scoopTree_size_eq_perimeter_add_one (M : ExposureBoundaryMap) :
    M.scoopTree.size = M.perimeter + 1 := by
  cases M with
  | none => exact PlaneTree.size_leaf
  | some M =>
    rw [ExposureBoundaryMap.scoopTree, ExposureBoundaryMap.perimeter,
      BoundaryMap.scoopSplit_fst_fst]
    exact M.2.perimeter_add_one.symm
end ExposureBoundaryMap
open scoped Classical in
/-- The critical exposure-Boltzmann atom, using total vertices and vanishing on
nontriangulations. -/
def criticalExposureWeight (a : ℝ≥0) : ExposureBoundaryMap → ℝ≥0
  | none => a * criticalExposureRadius
  | some M =>
      if M.2.IsTriangulation then
        criticalExposureRadius ^ ExposureBoundaryMap.totalVertexCount (some M) *
          (12 : ℝ≥0)⁻¹ ^ M.2.perimeter *
            a ^ ExposureBoundaryMap.exposedVertexCount (some M)
      else 0
/-- The distinguished vertex has weight `a r_c`. -/
@[simp] theorem criticalExposureWeight_none (a : ℝ≥0) :
    criticalExposureWeight a none = a * criticalExposureRadius := by
  rfl
/-- Total-vertex factorization through the scoop equivalence. -/
theorem criticalExposureWeight_some_eq (a : ℝ≥0) (M : Σ m, BoundaryMap m) :
    criticalExposureWeight a (some M) =
      (a * criticalExposureRadius) ^ Nat.card (WhiteVertex M.2.scoopTree) *
        (12 : ℝ≥0)⁻¹ ^ M.2.perimeter * criticalScoopWeight (scoopEquiv M) := by
  classical
  let _ : Finite (BlackVertex M.2.scoopSplit.1.1) :=
    Finite.of_injective (fun b : BlackVertex M.2.scoopSplit.1.1 => b.1) Subtype.val_injective
  let _ := Fintype.ofFinite (BlackVertex M.2.scoopSplit.1.1)
  rw [scoopEquiv_apply M]
  by_cases hM : M.2.IsTriangulation
  · have hfill := (isTriangulation_iff_forall_filling M.2).mp hM
    have hw : criticalScoopWeight M.2.scoopSplit =
        criticalExposureRadius ^ ∑ᶠ b, (M.2.scoopSplit.2 b).1.2.innerVertexCount := by
      rw [criticalScoopWeight]
      have hcrit (b : BlackVertex M.2.scoopSplit.1.1) :
          criticalFillingWeight (M.2.scoopSplit.2 b).1 =
            criticalExposureRadius ^ (M.2.scoopSplit.2 b).1.2.innerVertexCount := by
        rw [criticalFillingWeight_apply, ite_eq_left (hfill b)]
      simp_rw [hcrit]
      rw [finprod_eq_prod_of_fintype, Finset.prod_pow_eq_pow_sum, finsum_eq_sum_of_fintype]
    rw [criticalExposureWeight, ite_eq_left hM, hw, ← innerVertexCount_eq_finsum_filling]
    simp only [ExposureBoundaryMap.totalVertexCount,
      ExposureBoundaryMap.exposedVertexCount, ExposureBoundaryMap.scoopTree,
      BoundaryMap.scoopSplit_fst_fst, mul_pow, pow_add]
    ac_rfl
  · rw [criticalExposureWeight, ite_eq_right hM]
    have hfill : ∃ b, ¬(M.2.scoopSplit.2 b).1.2.IsTriangulation :=
      not_forall.mp (mt (isTriangulation_iff_forall_filling M.2).mpr hM)
    obtain ⟨b, hb⟩ := hfill
    have hw : criticalFillingWeight (M.2.scoopSplit.2 b).1 = 0 := by
      rw [criticalFillingWeight_apply, ite_eq_right hb]
    have hzero : criticalScoopWeight M.2.scoopSplit = 0 := by
      rw [criticalScoopWeight]
      apply finprod_eq_zero
        (fun b : BlackVertex M.2.scoopSplit.1.1 =>
          criticalFillingWeight (M.2.scoopSplit.2 b).1) b hw
      exact Set.finite_univ.subset (Set.subset_univ _)
    rw [hzero, mul_zero]
/-- The explicit discrete measurable-space interface for exposure maps. -/
abbrev exposureDiscreteMeasurableSpace : MeasurableSpace ExposureBoundaryMap := ⊤
/-- Explicit discrete sigma-algebra on plane trees. -/
abbrev planeTreeDiscreteMeasurableSpace : MeasurableSpace PlaneTree := ⊤
/-- Explicit discrete sigma-algebra on an even-rooted two-type size cell. -/
abbrev exposureSizeCellDiscreteMeasurableSpace (n : ℕ) :
    MeasurableSpace (BGW.Multitype.TwoType.SizeCell .even n) := ⊤
/-! Ordinary imports expose all three discrete spaces through this one scope. -/
namespace ExposureDiscrete
/-- The discrete measurable space on the extended exposure-map carrier. -/
scoped instance exposureMeasurableSpace : MeasurableSpace ExposureBoundaryMap :=
  exposureDiscreteMeasurableSpace
/-- The discrete measurable space on plane trees. -/
scoped instance planeTreeMeasurableSpace : MeasurableSpace PlaneTree :=
  planeTreeDiscreteMeasurableSpace
/-- The discrete measurable space on an even-rooted two-type size cell. -/
scoped instance exposureSizeCellMeasurableSpace (n : ℕ) :
    MeasurableSpace (BGW.Multitype.TwoType.SizeCell .even n) :=
  exposureSizeCellDiscreteMeasurableSpace n
end ExposureDiscrete
open scoped ExposureDiscrete
/-- The scoped exposure sigma-algebra is the exported discrete interface. -/
theorem exposureMeasurableSpace_eq_top :
    exposureDiscreteMeasurableSpace = (⊤ : MeasurableSpace ExposureBoundaryMap) := rfl
/-- Counting measure weighted by `criticalExposureWeight`. -/
def criticalExposureMeasure (a : ℝ≥0) : Measure ExposureBoundaryMap :=
  Measure.sum fun M : ExposureBoundaryMap =>
    (criticalExposureWeight a M : ℝ≥0∞) • Measure.dirac M
/-- Atomic mass under the exposure-Boltzmann measure. -/
@[simp] theorem criticalExposureMeasure_singleton (a : ℝ≥0) (M : ExposureBoundaryMap) :
    criticalExposureMeasure a {M} = (criticalExposureWeight a M : ℝ≥0∞) := by
  classical
  simp only [criticalExposureMeasure, Measure.sum_apply _ (measurableSet_singleton M),
    Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton M), smul_eq_mul]
  rw [tsum_eq_single M (fun N hN => by simp [hN])]
  simp
/-- Mass of the fibre of the component-tree projection. -/
def exposureTreeFibreMass (a : ℝ≥0) (t : PlaneTree) : ℝ≥0∞ :=
  criticalExposureMeasure a {M | ExposureBoundaryMap.scoopTree M = t}
/-- The `gwQ` tree weight with its unconditioned common factor. -/
def exposureTreeWeight (a : ℝ≥0) (t : PlaneTree) : ℝ≥0 :=
  criticalExposureTreeFactor a ^ t.size *
    BGW.Multitype.TwoType.twoTypeWeight (exposureTwoTypeWeights a) ⟨t, .even⟩
private theorem exposureTreeWeight_eq_white_mul_blackQ (a : ℝ≥0) (t : PlaneTree) :
    exposureTreeWeight a t = (a * criticalExposureRadius) ^ Nat.card (WhiteVertex t) *
      ∏ᶠ b : BlackVertex t, criticalQ (childCount t b.1.1 + 1) := by
  rw [exposureTreeWeight, exposureTwoTypeWeights]
  apply ScoopBoltzmannTriangulationAux.treeWeight_factor _ _ _ _ criticalQ
    (treeFactor_mul_one_sub_xi a) (treeFactor_mul_xi a)
  exact (div_pos (mul_pos criticalExposureGamma_pos criticalExposureRadius_pos)
    (by norm_num)).ne'
private theorem exposureTreeFibreMass_eq (a : ℝ≥0) (t : ScoopTree) :
    exposureTreeFibreMass a t.1 =
      ((a * criticalExposureRadius) ^ Nat.card (WhiteVertex t.1) : ℝ≥0) *
        (12 : ℝ≥0∞)⁻¹ ^ (t.1.size - 1) * criticalScoopedTreeWeight t := by
  classical
  have hset : MeasurableSet {M | ExposureBoundaryMap.scoopTree M = t.1} := by trivial
  rw [exposureTreeFibreMass, criticalExposureMeasure]
  have hsum : (Measure.sum fun M : ExposureBoundaryMap =>
      (criticalExposureWeight a M : ℝ≥0∞) • Measure.dirac M)
        {M | ExposureBoundaryMap.scoopTree M = t.1} =
      ∑' M : ExposureBoundaryMap, if ExposureBoundaryMap.scoopTree M = t.1 then
        (criticalExposureWeight a M : ℝ≥0∞) else 0 := by
    rw [Measure.sum_apply _ hset]
    apply tsum_congr; intro M
    by_cases hM : ExposureBoundaryMap.scoopTree M = t.1 <;>
      simp [Measure.smul_apply, Measure.dirac_apply' _ hset, hM]
  rw [hsum, ScoopBoltzmannTriangulationAux.tsum_option]
  have hn : PlaneTree.leaf ≠ t.1 := by
    intro h; have ht := t.2
    rw [← h, PlaneTree.size_leaf] at ht; omega
  have hnone : ExposureBoundaryMap.scoopTree (none : ExposureBoundaryMap) ≠ t.1 := hn
  rw [ite_eq_right hnone, zero_add]
  calc
    _ = ∑' M : Σ m, BoundaryMap m, if (scoopEquiv M).1 = t then
        (((a * criticalExposureRadius) ^ Nat.card (WhiteVertex t.1) *
          (12 : ℝ≥0)⁻¹ ^ (t.1.size - 1) *
          criticalScoopWeight (scoopEquiv M) : ℝ≥0) : ℝ≥0∞) else 0 := by
      apply tsum_congr; intro M
      have hTree : M.2.scoopTree = t.1 ↔ (scoopEquiv M).1 = t := by
        constructor
        · intro h
          apply Subtype.ext
          rw [scoopEquiv_apply M, BoundaryMap.scoopSplit_fst_fst]; exact h
        · intro h
          have hv := congrArg (fun u : ScoopTree => u.1) h
          rw [scoopEquiv_apply M, BoundaryMap.scoopSplit_fst_fst] at hv
          exact hv
      simp only [ExposureBoundaryMap.scoopTree, BoundaryMap.scoopSplit_fst_fst]
      by_cases h : (scoopEquiv M).1 = t
      · rw [ite_eq_left h, ite_eq_left (hTree.mpr h)]
        have ht : M.2.scoopTree = t.1 := hTree.mpr h
        have hp : M.2.perimeter = t.1.size - 1 := by
          have hs := M.2.perimeter_add_one
          rw [ht] at hs; omega
        rw [criticalExposureWeight_some_eq, ht, hp]
      · rw [ite_eq_right h, ite_eq_right (mt hTree.mp h)]
    _ = ∑' D : ScoopData, if D.1 = t then
        (((a * criticalExposureRadius) ^ Nat.card (WhiteVertex t.1) *
          (12 : ℝ≥0)⁻¹ ^ (t.1.size - 1) *
          criticalScoopWeight D : ℝ≥0) : ℝ≥0∞) else 0 :=
      scoopEquiv.tsum_eq (fun D : ScoopData => if D.1 = t then
        (((a * criticalExposureRadius) ^ Nat.card (WhiteVertex t.1) *
          (12 : ℝ≥0)⁻¹ ^ (t.1.size - 1) *
          criticalScoopWeight D : ℝ≥0) : ℝ≥0∞) else 0)
    _ = ∑' D : ScoopFibre t,
        (((a * criticalExposureRadius) ^ Nat.card (WhiteVertex t.1) *
          (12 : ℝ≥0)⁻¹ ^ (t.1.size - 1) *
            criticalScoopWeight D.1 : ℝ≥0) : ℝ≥0∞) := by
      let e : {D : ScoopData | D.1 = t} ≃ ScoopFibre t :=
        ⟨fun D => ⟨D.1, D.2⟩, fun D => ⟨D.1, D.2⟩, fun _ => rfl, fun _ => rfl⟩
      calc
        _ = ∑' D : {D : ScoopData | D.1 = t},
            (((a * criticalExposureRadius) ^ Nat.card (WhiteVertex t.1) *
              (12 : ℝ≥0)⁻¹ ^ (t.1.size - 1) *
              criticalScoopWeight D.1 : ℝ≥0) : ℝ≥0∞) := by
          simpa only [Set.indicator, Set.mem_ofPred_eq] using
            (tsum_subtype {D : ScoopData | D.1 = t} (fun D =>
              (((a * criticalExposureRadius) ^ Nat.card (WhiteVertex t.1) *
                (12 : ℝ≥0)⁻¹ ^ (t.1.size - 1) *
                criticalScoopWeight D : ℝ≥0) : ℝ≥0∞))).symm
        _ = _ := e.tsum_eq (fun D : ScoopFibre t =>
          (((a * criticalExposureRadius) ^ Nat.card (WhiteVertex t.1) *
            (12 : ℝ≥0)⁻¹ ^ (t.1.size - 1) * criticalScoopWeight D.1 : ℝ≥0) : ℝ≥0∞))
    _ = _ := by
      rw [criticalScoopedTreeWeight]
      simp_rw [ENNReal.coe_mul, ENNReal.coe_pow]
      rw [ENNReal.tsum_mul_left]
      have h12 : (((12 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = (12 : ℝ≥0∞)⁻¹ := by norm_num
      rw [h12]
private theorem scoopTree_gwQ_aux (a : ℝ≥0) (t : ScoopTree) :
    exposureTreeFibreMass a t.1 = (exposureTreeWeight a t.1 : ℝ≥0∞) := by
  classical
  let _ : Finite (BlackVertex t.1) :=
    Finite.of_injective (fun b : BlackVertex t.1 => b.1) Subtype.val_injective
  let _ := Fintype.ofFinite (BlackVertex t.1)
  rw [exposureTreeFibreMass_eq, criticalFibre_eq_white_mul_blackQ,
    exposureTreeWeight_eq_white_mul_blackQ]
  simp only [finprod_eq_prod_of_fintype, ENNReal.coe_mul, ENNReal.coe_pow,
    ENNReal.ofNNReal_finsetProd]
private theorem exposureTreeFibreMass_leaf (a : ℝ≥0) :
    exposureTreeFibreMass a PlaneTree.leaf = (a * criticalExposureRadius : ℝ≥0∞) := by
  have hset : {M | ExposureBoundaryMap.scoopTree M = PlaneTree.leaf} = {none} := by
    ext M
    cases M with
    | none => simp [ExposureBoundaryMap.scoopTree]
    | some M =>
      obtain ⟨m, M⟩ := M
      obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro ht
        have hsize := R.two_le_size_scoopTree
        change (BoundaryMap.ofRaw R).scoopSplit.1.1 = PlaneTree.leaf at ht
        rw [BoundaryMap.scoopSplit_fst_fst, BoundaryMap.scoopTree_ofRaw] at ht
        have hc := congrArg PlaneTree.size ht
        rw [PlaneTree.size_leaf] at hc
        omega
      · intro h; cases h
  rw [exposureTreeFibreMass, hset, criticalExposureMeasure_singleton,
    criticalExposureWeight_none, ENNReal.coe_mul]
/-- **Positive-edge fibre formula.** The source hypotheses `0 < a` and `a < 1` are kept but
unused on this main result. -/
@[nolint unusedArguments]
theorem scoopTree_gwQ {a : ℝ≥0} (_ha0 : 0 < a) (_ha1 : a < 1) (t : ScoopTree) :
    exposureTreeFibreMass a t.1 = (exposureTreeWeight a t.1 : ℝ≥0∞) := by
  exact scoopTree_gwQ_aux a t
/-- **Singleton branch.** The white singleton is the size-one case of the same formula. -/
theorem gwQ_singleton (a : ℝ≥0) :
    exposureTreeFibreMass a PlaneTree.leaf =
      (exposureTreeWeight a PlaneTree.leaf : ℝ≥0∞) := by
  have hw : BGW.Multitype.TwoType.twoTypeWeight (exposureTwoTypeWeights a)
      ⟨PlaneTree.leaf, .even⟩ = 1 - criticalExposureXi a := by
    rw [BGW.Multitype.TwoType.twoTypeWeight]
    change (BGW.Multitype.TwoType.parityWeights (exposureTwoTypeWeights a .even)
      (exposureTwoTypeWeights a .odd) PlaneTree.leaf).1 = _
    rw [show PlaneTree.leaf = PlaneTree.node [] from rfl,
      BGW.Multitype.TwoType.parityWeights_even_node]
    simp [exposureTwoTypeWeights, BGW.Multitype.TwoType.geometricWeights]
  rw [exposureTreeFibreMass_leaf, exposureTreeWeight, hw, PlaneTree.size_leaf, pow_one]
  exact_mod_cast (treeFactor_mul_one_sub_xi a).symm
/-- The singleton fibre mass is the exposure parameter times the critical radius, with no
upper bound on the parameter. -/
theorem gwQ_singleton_eq_mul_radius (a : ℝ≥0) :
    exposureTreeFibreMass a PlaneTree.leaf = (a * criticalExposureRadius : ℝ≥0∞) := by
  exact exposureTreeFibreMass_leaf a
private theorem gwQ_treeAtom_any (a : ℝ≥0) (t : PlaneTree) :
    exposureTreeFibreMass a t = (exposureTreeWeight a t : ℝ≥0∞) := by
  by_cases ht : t.size = 1
  · rw [(planeTree_size_eq_one_iff t).mp ht]; exact gwQ_singleton a
  · have hsize : 2 ≤ t.size := by
      have := PlaneTree.size_pos t
      omega
    exact scoopTree_gwQ_aux a ⟨t, hsize⟩
/-- **Full `gwQ` atom.** The positive-edge and singleton branches combine at every size. The
source hypotheses `0 < a` and `a < 1` are kept but unused. -/
@[nolint unusedArguments]
theorem gwQ_treeAtom {a : ℝ≥0} (_ha0 : 0 < a) (_ha1 : a < 1) (t : PlaneTree) :
    exposureTreeFibreMass a t = (exposureTreeWeight a t : ℝ≥0∞) := by
  exact gwQ_treeAtom_any a t
/-! ## Conditioned two-type and one-type clients -/
open BGW.Multitype.TwoType
private theorem criticalExposureWeight_zero (M : ExposureBoundaryMap) :
    criticalExposureWeight 0 M = 0 := by
  cases M with
  | none => simp
  | some M =>
    by_cases hM : M.2.IsTriangulation
    · rw [criticalExposureWeight, ite_eq_left hM]
      rw [ExposureBoundaryMap.exposedVertexCount, ExposureBoundaryMap.scoopTree,
        BoundaryMap.scoopSplit_fst_fst,
        zero_pow (natCard_whiteVertex_pos M.2.scoopTree).ne', mul_zero]
    · rw [criticalExposureWeight, ite_eq_right hM]
private theorem criticalExposureMeasure_zero : criticalExposureMeasure 0 = 0 := by
  ext S hS
  simp [criticalExposureMeasure, criticalExposureWeight_zero]
/-- Exposure mass of a rooted two-type size-cell representative. -/
def exposureCellMass (a : ℝ≥0) (n : ℕ) (t : SizeCell .even n) : ℝ≥0∞ :=
  exposureTreeFibreMass a t.1.tree
/-- The cell masses are the unconditioned tree weights. The source hypothesis `0 < a` is kept but
unused. -/
@[nolint unusedArguments]
theorem exposureCellMass_eq {a : ℝ≥0} (_ha0 : 0 < a)
    (n : ℕ) (t : SizeCell .even n) :
    exposureCellMass a n t = (exposureTreeWeight a t.1.tree : ℝ≥0∞) := by
  exact gwQ_treeAtom_any a t.1.tree
/-- Positivity transfers from the two-type cell to exposure masses. -/
theorem sum_exposureCellMass_ne_zero {a : ℝ≥0} (ha0 : 0 < a) (n : ℕ)
    (h : 0 < ∑ t : SizeCell .even n, twoTypeWeight (exposureTwoTypeWeights a) t) :
    ∑ t : SizeCell .even n, exposureCellMass a n t ≠ 0 := by
  classical
  have hs : 0 < ∑ t : SizeCell .even n, exposureTreeWeight a t.1.tree := by
    calc
      0 < criticalExposureTreeFactor a ^ n *
          ∑ t : SizeCell .even n, twoTypeWeight (exposureTwoTypeWeights a) t :=
        mul_pos (pow_pos (treeFactor_pos ha0) n) h
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        have ht : (t : TwoTypeTree) = ⟨t.1.tree, .even⟩ := by
          apply TwoTypeTree.ext
          · rfl
          · exact t.2.1
        have hsize : t.1.tree.size = n := t.2.2
        rw [exposureTreeWeight, hsize, ← ht]
  rw [show (∑ t : SizeCell .even n, exposureCellMass a n t) =
      ((∑ t : SizeCell .even n, exposureTreeWeight a t.1.tree : ℝ≥0) : ℝ≥0∞) by
    rw [ENNReal.ofNNReal_finsetSum]
    apply Finset.sum_congr rfl
    intro t _
    exact exposureCellMass_eq ha0 n t]
  apply ne_of_gt
  exact_mod_cast hs
/-- Every exact-size exposure cell has finite mass. -/
theorem sum_exposureCellMass_ne_top (a : ℝ≥0) (n : ℕ) :
    ∑ t : SizeCell .even n, exposureCellMass a n t ≠ ∞ := by
  classical
  by_cases ha : 0 < a
  · simp_rw [exposureCellMass_eq ha]
    rw [← ENNReal.ofNNReal_finsetSum]
    exact ENNReal.coe_ne_top
  · have ha0 : a = 0 := le_antisymm (le_of_not_gt ha) (by positivity)
    subst a
    simp [exposureCellMass, exposureTreeFibreMass, criticalExposureMeasure_zero]
private theorem twoTypeWeight_whiteRootStarCell_pos {a : ℝ≥0} (ha0 : 0 < a) (n : ℕ) :
    0 < twoTypeWeight (exposureTwoTypeWeights a) (whiteRootStarCell n) := by
  rw [twoTypeWeight_whiteRootStarCell (exposureTwoTypeWeights a)]
  exact mul_pos (criticalWhiteOffspring_pos ha0 n)
    (pow_pos criticalBlackOffspring_zero_pos n)
/-- Positive two-type normalizer at every positive perimeter, witnessed by the white-root star.
The source hypotheses `a < 1` and `1 ≤ n` are kept but unused on this main positivity
result. -/
@[nolint unusedArguments]
theorem sum_exposureTwoTypeWeight_pos {a : ℝ≥0} (ha0 : 0 < a) (_ha1 : a < 1)
    (n : ℕ) (_hn : 1 ≤ n) :
    0 < ∑ t : SizeCell .even (n + 1), twoTypeWeight (exposureTwoTypeWeights a) t := by
  classical
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨whiteRootStarCell n, Finset.mem_univ _,
    twoTypeWeight_whiteRootStarCell_pos ha0 n⟩
/-- The perimeter-conditioned exposure cells have positive mass for every `0 < a < 1` and
`n ≥ 1`, using the white-root star and positivity of the monogon weight. The source hypotheses
`a < 1` and `1 ≤ n` are kept but unused. -/
@[nolint unusedArguments]
theorem criticalExposurePerimeterCellMass_pos {a : ℝ≥0} (ha0 : 0 < a) (_ha1 : a < 1)
    (n : ℕ) (_hn : 1 ≤ n) :
    0 < criticalExposureMeasure a {M | ExposureBoundaryMap.perimeter M = n} := by
  classical
  let t := whiteRootStarCell n
  have ht : 0 < exposureTreeWeight a t.1.tree := by
    have hsize : t.1.tree.size = n + 1 := t.2.2
    have ht' : (t : TwoTypeTree) = ⟨t.1.tree, .even⟩ := by
      apply TwoTypeTree.ext
      · rfl
      · exact t.2.1
    rw [exposureTreeWeight, hsize, ← ht']
    exact mul_pos (pow_pos (treeFactor_pos ha0) (n + 1))
      (twoTypeWeight_whiteRootStarCell_pos ha0 n)
  have hm : 0 < exposureCellMass a (n + 1) t := by
    rw [exposureCellMass_eq ha0]
    exact_mod_cast ht
  have hsub : {M | ExposureBoundaryMap.scoopTree M = t.1.tree} ⊆
      {M | ExposureBoundaryMap.perimeter M = n} := by
    intro M hM
    have hs := ExposureBoundaryMap.scoopTree_size_eq_perimeter_add_one M
    change ExposureBoundaryMap.scoopTree M = t.1.tree at hM
    have hsize : t.1.tree.size = n + 1 := t.2.2
    rw [hM, hsize] at hs
    change ExposureBoundaryMap.perimeter M = n
    omega
  exact lt_of_lt_of_le hm (measure_mono hsub)
/-- The tree law obtained by normalizing the exposure fibre over one exact-size cell. The paper's
upper bound `a < 1` is not needed for this definition. -/
def criticalExposureConditionedTwoTypeLaw {a : ℝ≥0} (ha0 : 0 < a)
    (n : ℕ) (h : 0 < ∑ t : SizeCell .even (n + 1),
      twoTypeWeight (exposureTwoTypeWeights a) t) : PMF (SizeCell .even (n + 1)) :=
  BGW.Probability.weightedFinitePMF (exposureCellMass a (n + 1))
    (sum_exposureCellMass_ne_zero ha0 (n + 1) h)
    (sum_exposureCellMass_ne_top a (n + 1))
/-- **Conditioned two-type normalization.** At perimeter `n ≥ 1`, tree size is `n + 1`.
The source hypotheses `a < 1` and `1 ≤ n` are retained to preserve the source domain, although
the proof needs neither: the supplied positive normalizer suffices. -/
@[nolint unusedArguments]
theorem scoopTree_conditioned_twoTypeLaw {a : ℝ≥0} (ha0 : 0 < a) (_ha1 : a < 1)
    (n : ℕ) (_hn : 1 ≤ n)
    (h : 0 < ∑ t : SizeCell .even (n + 1),
      twoTypeWeight (exposureTwoTypeWeights a) t) :
    criticalExposureConditionedTwoTypeLaw ha0 n h =
      sizePMF (exposureTwoTypeWeights a) .even (n + 1) h := by
  classical
  let c : ℝ≥0∞ := (criticalExposureTreeFactor a ^ (n + 1) : ℝ≥0)
  have hc0 : c ≠ 0 := by
    apply ne_of_gt
    dsimp [c]
    exact_mod_cast pow_pos (treeFactor_pos ha0) (n + 1)
  have hctop : c ≠ ∞ := ENNReal.coe_ne_top
  have hweight (t : SizeCell .even (n + 1)) :
      exposureCellMass a (n + 1) t =
        c * (twoTypeWeight (exposureTwoTypeWeights a) t : ℝ≥0∞) := by
    have ht : (t : TwoTypeTree) = ⟨t.1.tree, .even⟩ := by
      apply TwoTypeTree.ext
      · rfl
      · exact t.2.1
    have hsize : t.1.tree.size = n + 1 := t.2.2
    rw [exposureCellMass_eq ha0, exposureTreeWeight, hsize, ← ht]
    rfl
  have hsum : (∑ t : SizeCell .even (n + 1), exposureCellMass a (n + 1) t) =
      c * (∑ t : SizeCell .even (n + 1),
        (twoTypeWeight (exposureTwoTypeWeights a) t : ℝ≥0∞)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => hweight t
  ext t
  rw [criticalExposureConditionedTwoTypeLaw, BGW.Probability.weightedFinitePMF_apply,
    sizePMF_apply, hweight, hsum, ENNReal.ofNNReal_finsetSum]
  exact ENNReal.mul_div_mul_left _ _ hc0 hctop
open scoped Classical in
private theorem criticalExposureMeasure_apply_tsum (a : ℝ≥0) (S : Set ExposureBoundaryMap) :
    criticalExposureMeasure a S = ∑' M : ExposureBoundaryMap,
      if M ∈ S then (criticalExposureWeight a M : ℝ≥0∞) else 0 := by
  classical
  have hS : MeasurableSet S := by trivial
  rw [criticalExposureMeasure, Measure.sum_apply _ hS]
  apply tsum_congr; intro M
  by_cases hM : M ∈ S <;>
    simp [Measure.smul_apply, Measure.dirac_apply' _ hS, hM]
private theorem criticalExposureMeasure_perimeter {a : ℝ≥0} (_ha0 : 0 < a) (n : ℕ) :
    criticalExposureMeasure a {M | ExposureBoundaryMap.perimeter M = n} =
      ∑ t : SizeCell .even (n + 1), exposureCellMass a (n + 1) t := by
  classical
  have hfibre (u : PlaneTree) : exposureTreeFibreMass a u = ∑' M : {M : ExposureBoundaryMap //
      ExposureBoundaryMap.scoopTree M = u}, (criticalExposureWeight a M.1 : ℝ≥0∞) := by
    rw [exposureTreeFibreMass, criticalExposureMeasure_apply_tsum]
    convert (tsum_subtype {M : ExposureBoundaryMap |
      ExposureBoundaryMap.scoopTree M = u}
      (fun M => (criticalExposureWeight a M : ℝ≥0∞))).symm using 1 <;> rfl
  rw [criticalExposureMeasure_apply_tsum]
  calc
    _ = ∑' M : ExposureBoundaryMap, if M.scoopTree.size = n + 1 then
        (criticalExposureWeight a M : ℝ≥0∞) else 0 := by
      apply tsum_congr; intro M
      by_cases hp : M.perimeter = n
      · have hs : M.scoopTree.size = n + 1 := by
          rw [ExposureBoundaryMap.scoopTree_size_eq_perimeter_add_one M]; omega
        simp only [Set.mem_ofPred_eq, hp, hs, ite_true]
      · have hs : M.scoopTree.size ≠ n + 1 := by
          rw [ExposureBoundaryMap.scoopTree_size_eq_perimeter_add_one M]; omega
        simp only [Set.mem_ofPred_eq, hp, hs, ite_false]
    _ = ∑' u : PlaneTree, ∑' M : {M : ExposureBoundaryMap //
        ExposureBoundaryMap.scoopTree M = u}, if M.1.scoopTree.size = n + 1 then
          (criticalExposureWeight a M.1 : ℝ≥0∞) else 0 :=
      (ENNReal.tsum_fiberwise _ (fun M : ExposureBoundaryMap => M.scoopTree)).symm
    _ = ∑' u : PlaneTree, if u.size = n + 1 then exposureTreeFibreMass a u else 0 := by
      apply tsum_congr; intro u
      by_cases hu : u.size = n + 1
      · rw [ite_eq_left hu, hfibre]
        apply tsum_congr; intro M
        rw [M.2, ite_eq_left hu]
      · rw [ite_eq_right hu]
        apply ENNReal.tsum_eq_zero.mpr; intro M
        rw [M.2, ite_eq_right hu]
    _ = ∑' u : {u : PlaneTree | u.size = n + 1}, exposureTreeFibreMass a u.1 := by
      convert (tsum_subtype {u : PlaneTree | u.size = n + 1}
        (fun u => exposureTreeFibreMass a u)).symm using 1;
        simp only [Set.indicator, Set.mem_ofPred_eq]
    _ = ∑ t : SizeCell .even (n + 1), exposureCellMass a (n + 1) t := by
      let _ : Fintype {u : PlaneTree | u.size = n + 1} :=
        (BGW.PlaneTree.finite_size_eq (n + 1)).fintype
      rw [tsum_fintype]
      let E : {u : PlaneTree | u.size = n + 1} ≃ SizeCell .even (n + 1) :=
        { toFun := fun u => ⟨⟨u.1, .even⟩, rfl, u.2⟩
          invFun := fun t => ⟨t.1.tree, t.2.2⟩
          left_inv := fun _ => rfl
          right_inv := by
            intro t
            apply Subtype.ext; apply TwoTypeTree.ext
            · rfl
            · exact t.2.1.symm }
      have hE := E.tsum_eq (fun t : SizeCell .even (n + 1) =>
        exposureCellMass a (n + 1) t)
      rw [tsum_fintype] at hE
      simpa [E, exposureCellMass] using hE
/-- **Perimeter-conditioned measure transport.** Pushing the exposure measure conditioned on
perimeter `n` through `scoopTree` gives the normalized two-type size-`n+1` law on plane trees. -/
theorem map_scoopTree_cond_criticalExposureMeasure {a : ℝ≥0} (ha0 : 0 < a) (ha1 : a < 1)
    (n : ℕ) (hn : 1 ≤ n) :
    Measure.map ExposureBoundaryMap.scoopTree
        ((criticalExposureMeasure a)[|{M | ExposureBoundaryMap.perimeter M = n}]) =
      Measure.map (fun t : SizeCell .even (n + 1) => t.1.tree)
        (sizePMF (exposureTwoTypeWeights a) .even (n + 1)
          (sum_exposureTwoTypeWeight_pos ha0 ha1 n hn)).toMeasure := by
  classical
  have hpos := sum_exposureTwoTypeWeight_pos ha0 ha1 n hn
  rw [← scoopTree_conditioned_twoTypeLaw ha0 ha1 n hn hpos]
  apply Measure.ext_of_singleton
  intro u
  rw [Measure.map_apply measurable_from_top (measurableSet_singleton u),
    Measure.map_apply measurable_from_top (measurableSet_singleton u),
    ProbabilityTheory.cond_apply (s := {M | ExposureBoundaryMap.perimeter M = n})
      (μ := criticalExposureMeasure a) (t := ExposureBoundaryMap.scoopTree ⁻¹' {u})
      (by trivial)]
  by_cases hu : u.size = n + 1
  · let t₀ : SizeCell .even (n + 1) := ⟨⟨u, .even⟩, rfl, hu⟩
    have hI : {M | ExposureBoundaryMap.perimeter M = n} ∩
        ExposureBoundaryMap.scoopTree ⁻¹' {u} =
        {M | ExposureBoundaryMap.scoopTree M = u} := by
      ext M
      constructor
      · rintro ⟨hper, htree⟩
        exact htree
      · intro htree
        have hs := ExposureBoundaryMap.scoopTree_size_eq_perimeter_add_one M
        change ExposureBoundaryMap.scoopTree M = u at htree
        rw [htree, hu] at hs
        exact ⟨by change ExposureBoundaryMap.perimeter M = n; omega, htree⟩
    have hpre : (fun t : SizeCell .even (n + 1) => t.1.tree) ⁻¹' {u} = {t₀} := by
      ext t
      constructor
      · intro ht
        apply Subtype.ext
        apply TwoTypeTree.ext
        · exact ht
        · exact t.2.1
      · intro ht
        cases ht
        rfl
    rw [hI, hpre]
    change (criticalExposureMeasure a {M | ExposureBoundaryMap.perimeter M = n})⁻¹ *
        exposureCellMass a (n + 1) t₀ = _
    rw [criticalExposureMeasure_perimeter ha0 n,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton t₀),
      criticalExposureConditionedTwoTypeLaw, BGW.Probability.weightedFinitePMF_apply]
    simp [div_eq_mul_inv, mul_comm]
  · have hI : {M | ExposureBoundaryMap.perimeter M = n} ∩
        ExposureBoundaryMap.scoopTree ⁻¹' {u} = ∅ := by
      ext M
      constructor
      · rintro ⟨hper, htree⟩
        have hs := ExposureBoundaryMap.scoopTree_size_eq_perimeter_add_one M
        change ExposureBoundaryMap.scoopTree M = u at htree
        rw [htree] at hs
        change ExposureBoundaryMap.perimeter M = n at hper
        exact (hu (by omega)).elim
      · intro hM
        exact hM.elim
    have hpre : (fun t : SizeCell .even (n + 1) => t.1.tree) ⁻¹' {u} = ∅ := by
      ext t
      constructor
      · intro ht
        change t.1.tree = u at ht
        exact (hu (ht ▸ t.2.2)).elim
      · intro ht
        exact ht.elim
    rw [hI, hpre]
    simp
/-- Positivity of the two-type normalizer implies positivity of the reduced one-type normalizer;
no separate hypothesis on the reduced normalizer is needed. -/
theorem sum_jsReducedOffspring_exposure_ne_zero {a : ℝ≥0} (ha0 : 0 < a) (ha1 : a < 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ∑ t : {t : PlaneTree // t.size = n + 1},
      PlaneTree.weight (fun k =>
        (jsReducedOffspring (1 - criticalExposureXi a) (criticalExposureXi a)
          criticalBlackOffspring k : ℝ≥0∞)) t.1 ≠ 0 := by
  apply (sum_weight_jsReducedOffspring_pos_iff
    (1 - criticalExposureXi a) (criticalExposureXi a)
    criticalBlackOffspring (n + 1)).mp
  simpa only [exposureTwoTypeWeights] using sum_exposureTwoTypeWeight_pos ha0 ha1 n hn
/-- **Conditioned JS reduction.** Use `sum_weight_jsReducedOffspring_pos_iff` for the reduced
normalizer and `map_sizePMF_geometric_jsCollapse` for the pushforward law. -/
theorem scoopTree_gwQ_oneType {a : ℝ≥0} (ha0 : 0 < a) (ha1 : a < 1)
    (n : ℕ) (hn : 1 ≤ n) :
    (criticalExposureConditionedTwoTypeLaw ha0 n
        (sum_exposureTwoTypeWeight_pos ha0 ha1 n hn)).map
        (jsCollapseSizeEquiv (n + 1)) =
      PlaneTree.simplyGeneratedPMF
        (jsReducedOffspring (1 - criticalExposureXi a) (criticalExposureXi a)
          criticalBlackOffspring) (n + 1)
        (sum_jsReducedOffspring_exposure_ne_zero ha0 ha1 n hn) := by
  rw [scoopTree_conditioned_twoTypeLaw ha0 ha1 n hn]
  exact map_sizePMF_geometric_jsCollapse _ _ _ _ _ _
/-! ## Characterization lemmas -/

/-- The defining body of the two-type exposure weights. -/
theorem exposureTwoTypeWeights_def (a : ℝ≥0) :
    exposureTwoTypeWeights a =
      BGW.Multitype.TwoType.geometricWeights
        (1 - criticalExposureXi a) (criticalExposureXi a) criticalBlackOffspring := by
  rfl

/-- The defining body of the filling weight on one scoop fibre. -/
theorem criticalScoopWeight_def (D : ScoopData) :
    criticalScoopWeight D = ∏ᶠ b : BlackVertex D.1.1, criticalFillingWeight (D.2 b).1 := by
  rfl

/-- The defining body of the total filling weight over a scoop-tree fibre. -/
theorem criticalScoopedTreeWeight_def (t : ScoopTree) :
    criticalScoopedTreeWeight t =
      ∑' D : ScoopFibre t, (criticalScoopWeight D.1 : ℝ≥0∞) := by
  rfl

/-- The defining body of the independent black filling weight. -/
theorem criticalBlackFillingWeight_def (t : PlaneTree) :
    criticalBlackFillingWeight t =
      ∏ᶠ b : BlackVertex t, criticalFillingPartition (childCount t b.1.1 + 1) := by
  rfl

namespace ExposureBoundaryMap

/-- The defining equation for the perimeter of an ordinary boundary map. -/
theorem perimeter_some (M : Σ m, BoundaryMap m) :
    perimeter (some M) = M.2.perimeter := by
  rfl

/-- The defining equation for the scoop tree of an ordinary boundary map. -/
theorem scoopTree_some (M : Σ m, BoundaryMap m) :
    scoopTree (some M) = M.2.scoopSplit.1.1 := by
  rfl

/-- The defining body of the exposed-vertex count. -/
theorem exposedVertexCount_def (M : ExposureBoundaryMap) :
    exposedVertexCount M = Nat.card (WhiteVertex M.scoopTree) := by
  rfl

/-- The defining equation for the total-vertex count of an ordinary boundary map. -/
theorem totalVertexCount_some (M : Σ m, BoundaryMap m) :
    totalVertexCount (some M) = M.2.innerVertexCount + exposedVertexCount (some M) := by
  rfl

end ExposureBoundaryMap

open scoped Classical in
/-- The defining equation for the exposure weight of an ordinary boundary map. -/
theorem criticalExposureWeight_some_apply (a : ℝ≥0) (M : Σ m, BoundaryMap m) :
    criticalExposureWeight a (some M) =
      if M.2.IsTriangulation then
        criticalExposureRadius ^ ExposureBoundaryMap.totalVertexCount (some M) *
          (12 : ℝ≥0)⁻¹ ^ M.2.perimeter *
            a ^ ExposureBoundaryMap.exposedVertexCount (some M)
      else 0 := by
  rfl

/-- The defining body of the unconditioned `gwQ` tree weight. -/
theorem exposureTreeWeight_def (a : ℝ≥0) (t : PlaneTree) :
    exposureTreeWeight a t =
      criticalExposureTreeFactor a ^ t.size *
        BGW.Multitype.TwoType.twoTypeWeight (exposureTwoTypeWeights a) ⟨t, .even⟩ := by
  rfl

end BGW.RandomMaps
end
