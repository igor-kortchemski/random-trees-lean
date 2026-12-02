/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopLawAuxBase
public import BGW.Multitype.TwoType.GeometricReduction
public import BGW.LocallyFinite.SizeTailConditioning
public import BGW.LocallyFinite.FiniteTreeDecode
public import BGW.Multitype.TwoType.CountConditioning
import all BGW.RandomMaps.ScoopLawAuxGH
import all BGW.RandomMaps.ScoopLawAuxParity

/-! Scoop metric classes and the explicit Ric17 fibre-weight identification. -/

public section

noncomputable section

open MeasureTheory ProbabilityTheory GromovHausdorff
open BGW.PlaneTree BGW.Looptrees BGW.Multitype.TwoType
open scoped ENNReal NNReal BigOperators Classical

namespace BGW.RandomMaps

/-- Discrete measurable structure on maps of [KortchemskiRichier2020]. -/
local instance optionalBoundaryMapMeasurableSpaceCore : MeasurableSpace OptionalBoundaryMap := ⊤

/-! ## §C. Metric codomain and the contracted JS identification -/

/-- The graph metric on exterior vertices of a raw map. -/
private abbrev RawBoundaryMap.exteriorMetricSpace {m : ℕ} (R : RawBoundaryMap m) :
    MetricSpace R.ExteriorVertex :=
  R.scoopGraph_connected.metricSpace

/-- An exterior root supplied by the first external dart. -/
private def RawBoundaryMap.exteriorRoot {m : ℕ} (R : RawBoundaryMap m) : R.ExteriorVertex :=
  ⟨orbit R.rotation.vertex (R.externalWalk 0).1,
    ⟨(R.externalWalk 0).1, (R.externalWalk 0).2, rfl⟩⟩

/-- The GH class of a raw map's simplified external metric space. -/
def rawScoopGH {m : ℕ} (R : RawBoundaryMap m) : GHSpace :=
  letI : MetricSpace R.ExteriorVertex := R.exteriorMetricSpace
  letI : Nonempty R.ExteriorVertex := ⟨R.exteriorRoot⟩
  toGHSpace R.ExteriorVertex

/-- Rooted-isomorphic raw maps have the same external GH class. -/
private theorem rawScoopGH_eq_of_iso {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) : rawScoopGH R = rawScoopGH S := by
  have htree := R.scoopTree_eq_of_iso h
  let eR := rawScoopIsometry R
  let eS := rawScoopIsometry S
  rw [← htree] at eS
  let _ : MetricSpace R.ExteriorVertex := R.exteriorMetricSpace
  let _ : MetricSpace S.ExteriorVertex := S.exteriorMetricSpace
  let _ : Nonempty R.ExteriorVertex := ⟨R.exteriorRoot⟩
  let _ : Nonempty S.ExteriorVertex := ⟨S.exteriorRoot⟩
  apply toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
  exact ⟨eR.trans eS.symm⟩

/-- The GH class of a quotient boundary map's simplified external space. -/
def boundaryScoopGH {m : ℕ} : BoundaryMap m → GHSpace :=
  BoundaryMap.elim rawScoopGH fun _ _ => rawScoopGH_eq_of_iso

/-- The representative computation of the quotient scoop GH class. -/
@[simp] theorem boundaryScoopGH_ofRaw {m : ℕ} (R : RawBoundaryMap m) :
    boundaryScoopGH (BoundaryMap.ofRaw R) = rawScoopGH R := by
  apply BoundaryMap.elim_ofRaw

/-- The scoop GH class of a map of [KortchemskiRichier2020]; `†` is the one-point space. -/
@[expose] def scoopGH : OptionalBoundaryMap → GHSpace
  | none => toGHSpace PUnit.{1}
  | some M => boundaryScoopGH M.2

/-- The contracted JS looptree of a finite plane tree as a GH class. -/
@[expose] def contractedGH (t : PlaneTree) : GHSpace :=
  toGHSpace (ContractedLoopPoint t)

/-- Computation rule for the contracted looptree GH class. -/
theorem contractedGH_eq_toGHSpace (t : PlaneTree) :
    contractedGH t = toGHSpace (ContractedLoopPoint t) := by
  rfl

/-- **[CurienKortchemski2015], Lemma 4.3**, extended from triangulations to graphs: the simplified
scoop graph is the contracted JS looptree. -/
theorem scoopLaw_jsCollapse {m : ℕ} (R : RawBoundaryMap m) :
    rawScoopGH R = contractedGH (jsCollapseEven R.scoopTree) := by
  let _ : MetricSpace R.ExteriorVertex := R.exteriorMetricSpace
  let _ : Nonempty R.ExteriorVertex := ⟨R.exteriorRoot⟩
  apply toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
  exact ⟨rawScoopIsometry R⟩

/-- The quotient-level simplified scoop graph is the contracted JS looptree. -/
theorem boundaryScoopGH_jsCollapse {m : ℕ} (M : BoundaryMap m) :
    boundaryScoopGH M = contractedGH (jsCollapseEven M.scoopTree) := by
  obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
  rw [boundaryScoopGH_ofRaw, BoundaryMap.scoopTree_ofRaw, scoopLaw_jsCollapse]

/-- The perimeter-zero scoop space is the GH singleton. -/
theorem scoopGH_none : scoopGH none = toGHSpace PUnit.{1} := by
  rfl

/-- The doubled-isthmus example has the two-point, distance-one GH space. -/
theorem scoopGH_singleEdge :
    scoopGH (some ⟨1, singleEdge⟩) =
      toGHSpace (LoopPrimePoint (PlaneTree.node [PlaneTree.leaf])) := by
  obtain ⟨R, hR⟩ := BoundaryMap.ofRaw_surjective singleEdge
  have hsingle : (⟨1, BoundaryMap.ofRaw R⟩ : Σ m, BoundaryMap m) = ⟨1, singleEdge⟩ :=
    congrArg (fun M : BoundaryMap 1 => (⟨1, M⟩ : Σ m, BoundaryMap m)) hR
  have hgeom := (eq_singleEdge_iff (BoundaryMap.ofRaw R)).mp hsingle
  rw [BoundaryMap.isSimpleBoundary_ofRaw, BoundaryMap.perimeter_ofRaw] at hgeom
  have hc : Nat.card R.ExteriorVertex = 2 := hgeom.1.trans hgeom.2.1
  have hc' : Fintype.card R.ExteriorVertex = 2 := by
    rwa [← Nat.card_eq_fintype_card]
  have ht : Fintype.card (LoopPrimePoint (PlaneTree.node [PlaneTree.leaf])) = 2 := by
    rw [card_loopPrimePoint]
    decide
  let _ : MetricSpace R.ExteriorVertex := R.exteriorMetricSpace
  let _ : Nonempty R.ExteriorVertex := ⟨R.exteriorRoot⟩
  let e : R.ExteriorVertex ≃ LoopPrimePoint (PlaneTree.node [PlaneTree.leaf]) :=
    Fintype.equivOfCardEq (hc'.trans ht.symm)
  rw [← hR]
  change boundaryScoopGH (BoundaryMap.ofRaw R) = _
  rw [boundaryScoopGH_ofRaw]
  apply toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
  refine ⟨{ toEquiv := e, isometry_toFun := ?_ }⟩
  apply Isometry.of_dist_eq
  intro x y
  by_cases hxy : x = y
  · subst y
    simp
  · exact ((dist_exterior_eq_one_of_ne R x y hxy hc').trans
      (dist_loopPrime_eq_one_of_ne _ (e x) (e y) ht (e.injective.ne hxy)).symm).symm

/-- Borel measurable structure on Gromov–Hausdorff space. -/
local instance ghMeasurableSpace : MeasurableSpace GHSpace := borel GHSpace

/-- The scoop GH map is measurable from discrete maps of [KortchemskiRichier2020] to Borel
`GHSpace`. -/
theorem measurable_scoopGH : Measurable scoopGH := by
  exact measurable_from_top

/-- Decoding from the locally finite tree space and contracting is measurable to Borel `GHSpace`.
Discreteness applies to the intermediate plane trees, through `measurable_finiteTreeOrLeaf`. -/
theorem measurable_contractedGH_finiteTreeOrLeaf :
    Measurable (contractedGH ∘ finiteTreeOrLeaf) := by
  let _ : MeasurableSpace PlaneTree := ⊤
  exact measurable_from_top.comp measurable_finiteTreeOrLeaf

/-! ## §D. Explicit Ric17 input and the two client laws -/

/-- One Ric17 parameter identification shared by exact and at-least conditioning. The
parameters `a`, `ρ` are finite by their `ℝ≥0` types. -/
structure Ric17ScoopIdentification (q : ℕ → ℝ≥0) where
  /-- The geometric even-degree parameter. -/
  a : ℝ≥0
  /-- The ratio in the geometric even-degree weights `a * b^k`. -/
  b : ℝ≥0
  /-- The odd-degree weights used by Ric17. -/
  μ : ℕ → ℝ≥0
  /-- The single reduced offspring law used for both conditionings. -/
  ν : PMF ℕ
  /-- The positive size-tilt parameter. -/
  ρ : ℝ≥0
  /-- The geometric leaf parameter is positive. -/
  a_pos : 0 < a
  /-- The size-tilt parameter is positive. -/
  ρ_pos : 0 < ρ
  /-- The geometric leaf parameter is the offspring atom at zero. -/
  ν_zero : ν 0 = (a : ℝ≥0∞)
  /-- The reduced offspring atoms are exactly the JS-reduced geometric weights. -/
  offspring_eq : ∀ n, ν n = (jsReducedOffspring a b μ n : ℝ≥0∞)
  /-- The per-degree Ric17 equations, with `F p = fillingPartition q p`. -/
  degree_eq : ∀ p : ℕ, 1 ≤ p →
    fillingPartition q p * (ρ : ℝ≥0∞) ^ p =
      (a : ℝ≥0∞) ^ (p - 1) * ν p
  /-- The shared unconditioned BGW tree is almost surely finite. -/
  finite_ae : ∀ᵐ τ ∂(BGW.LocallyFinite.bienaymeLaw ν.toMeasure),
    BGW.LocallyFinite.FiniteVertices τ

/-- **Size-tilted filling-fibre identity.** Summing a fibre gives the BGW weight of its single
JS collapse, with the explicit factor `a⁻¹ * ρ⁻(|t|-1)`. -/
theorem scoopedTreeWeight_eq (q : ℕ → ℝ≥0) (R : Ric17ScoopIdentification q)
    (t : ScoopTree) :
    scoopedTreeWeight q t =
      (R.a : ℝ≥0∞)⁻¹ * (R.ρ : ℝ≥0∞)⁻¹ ^ (t.1.size - 1) *
        BGW.PlaneTree.weight (fun n => R.ν n) (jsCollapseEven t.1) := by
  classical
  let L₀ := (parityDegrees t.1).1
  let L₁ := (parityDegrees t.1).2
  let F : ℕ → ℝ≥0∞ := fun k => fillingPartition q (k + 1)
  let V : ℕ → ℝ≥0∞ := fun k => (R.μ k : ℝ≥0∞)
  let N : ℕ → ℝ≥0∞ := fun k => R.ν (k + 1)
  have hdegree (k : ℕ) : F k * (R.ρ : ℝ≥0∞) ^ (k + 1) =
      (R.a : ℝ≥0∞) ^ k * N k := by
    simpa [F, N, pow_succ, add_comm] using R.degree_eq (k + 1) (Nat.succ_pos k)
  have hfill : (L₁.map F).prod * (R.ρ : ℝ≥0∞) ^ (L₁.sum + L₁.length) =
      (R.a : ℝ≥0∞) ^ L₁.sum * (L₁.map N).prod := by
    calc
      _ = (R.ρ : ℝ≥0∞) ^ L₁.sum * (R.ρ : ℝ≥0∞) ^ L₁.length *
          (L₁.map F).prod := by
        rw [pow_add]
        ac_rfl
      _ = (L₁.map fun k => (R.ρ : ℝ≥0∞) ^ k * R.ρ * F k).prod :=
        (prod_map_scaled F R.ρ R.ρ L₁).symm
      _ = (L₁.map fun k => F k * (R.ρ : ℝ≥0∞) ^ (k + 1)).prod := by
        apply congrArg List.prod
        apply List.map_congr_left
        intro k _
        rw [pow_succ]
        ac_rfl
      _ = (L₁.map fun k => (R.a : ℝ≥0∞) ^ k * N k).prod := by
        congr 1
        apply List.map_congr_left
        intro k _
        exact hdegree k
      _ = _ := by simpa using prod_map_scaled N R.a 1 L₁
  have hreduced : (L₁.map N).prod = (R.b : ℝ≥0∞) ^ L₁.length * (L₁.map V).prod := by
    have hν : L₁.map N = L₁.map (fun k => (R.b : ℝ≥0∞) * V k) := by
      apply List.map_congr_left
      intro k _
      simpa [N, V, jsReducedOffspring, ENNReal.coe_mul] using R.offspring_eq (k + 1)
    rw [hν]
    convert prod_map_scaled V 1 R.b L₁ using 1 <;> simp
  have hfunc : (fun n => R.ν n) = (fun n => (jsReducedOffspring R.a R.b R.μ n : ℝ≥0∞)) := by
    funext n
    exact R.offspring_eq n
  have hweight : BGW.PlaneTree.weight (fun n => R.ν n) (jsCollapseEven t.1) =
      (R.a : ℝ≥0∞) ^ L₀.length * (L₁.map N).prod := by
    rw [hfunc, ← coe_twoTypeWeight_geometric_jsCollapseEven R.a R.b R.μ t.1]
    rw [twoTypeWeight, parityWeights_fst_eq_prod_parityDegrees]
    change ((L₀.map (fun k => R.a * R.b ^ k)).prod : ℝ≥0∞) * (R.μ <$> L₁).prod =
      (R.a : ℝ≥0∞) ^ L₀.length * (L₁.map N).prod
    simp only [coe_listProdScoopLaw, List.map_map, Function.comp_def]
    have hscale : (L₀.map (fun k => (R.a : ℝ≥0∞) * (R.b : ℝ≥0∞) ^ k)).prod =
        (R.b : ℝ≥0∞) ^ L₀.sum * (R.a : ℝ≥0∞) ^ L₀.length := by
      simpa [mul_comm] using prod_map_scaled (fun _ => (1 : ℝ≥0∞)) R.b R.a L₀
    have hs := (parityDegrees_sums t.1).1
    change L₀.sum = L₁.length at hs
    have hscale' : (L₀.map (fun x => ENNReal.ofNNRealHom (R.a * R.b ^ x))).prod =
        (R.b : ℝ≥0∞) ^ L₀.sum * (R.a : ℝ≥0∞) ^ L₀.length := by
      have hfun : (fun x => ENNReal.ofNNRealHom (R.a * R.b ^ x)) =
          (fun k => (R.a : ℝ≥0∞) * (R.b : ℝ≥0∞) ^ k) := by
        funext k
        rfl
      rw [hfun]
      exact hscale
    have hμ : List.map (⇑ENNReal.ofNNRealHom) (R.μ <$> L₁) = L₁.map V := by
      induction L₁ with
      | nil => rfl
      | cons k l ih =>
        change (ENNReal.ofNNRealHom (R.μ k)) ::
          (List.map (⇑ENNReal.ofNNRealHom) (R.μ <$> l)) = V k :: List.map V l
        rw [ih]
        rfl
    rw [hreduced, hscale', hs, hμ]
    ac_rfl
  have hpar := parityDegrees_sums t.1
  change L₀.sum = L₁.length ∧ L₁.sum + 1 = L₀.length at hpar
  have hsize := size_eq_count_add_count (⟨t.1, .even⟩ : TwoTypeTree)
  change t.1.size = L₀.length + L₁.length at hsize
  have hexponent : L₁.sum + L₁.length = t.1.size - 1 := by omega
  have hmain : (R.a : ℝ≥0∞) * blackFillingWeight q t.1 *
      (R.ρ : ℝ≥0∞) ^ (t.1.size - 1) =
      BGW.PlaneTree.weight (fun n => R.ν n) (jsCollapseEven t.1) := by
    calc
      _ = R.a * ((L₁.map F).prod * (R.ρ : ℝ≥0∞) ^ (L₁.sum + L₁.length)) := by
        rw [← hexponent, blackFillingWeight, (whiteBlackProducts_eq_parityWeights F t.1).2,
          (parityWeightsEN_eq_prod_parityDegrees F (fun _ => 1) t.1).2]
        simp [F]
        ac_rfl
      _ = R.a * ((R.a : ℝ≥0∞) ^ L₁.sum * (L₁.map N).prod) := by rw [hfill]
      _ = (R.a : ℝ≥0∞) ^ (L₁.sum + 1) * (L₁.map N).prod := by
        rw [pow_succ]
        ac_rfl
      _ = (R.a : ℝ≥0∞) ^ L₀.length * (L₁.map N).prod := by rw [hpar.2]
      _ = _ := hweight.symm
  have ha0 : (R.a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr R.a_pos.ne'
  have haTop : (R.a : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hr0 : (R.ρ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr R.ρ_pos.ne'
  have hrTop : (R.ρ : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hpow0 : (R.ρ : ℝ≥0∞) ^ (t.1.size - 1) ≠ 0 := pow_ne_zero _ hr0
  have hpowTop : (R.ρ : ℝ≥0∞) ^ (t.1.size - 1) ≠ ∞ := ENNReal.pow_ne_top hrTop
  have hc : ((R.a : ℝ≥0∞) * (R.ρ : ℝ≥0∞) ^ (t.1.size - 1)) * blackFillingWeight q t.1 =
      BGW.PlaneTree.weight (fun n => R.ν n) (jsCollapseEven t.1) := by
    calc
      _ = R.a * (blackFillingWeight q t.1 * (R.ρ : ℝ≥0∞) ^ (t.1.size - 1)) := by ac_rfl
      _ = _ := by simpa [mul_assoc] using hmain
  rw [sum_scoopWeight]
  calc
    blackFillingWeight q t.1 =
        ((R.a : ℝ≥0∞) * (R.ρ : ℝ≥0∞) ^ (t.1.size - 1))⁻¹ *
          (((R.a : ℝ≥0∞) * (R.ρ : ℝ≥0∞) ^ (t.1.size - 1)) *
            blackFillingWeight q t.1) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (ENNReal.mul_inv_cancel_left (mul_ne_zero ha0 hpow0)
          (ENNReal.mul_ne_top haTop hpowTop) (b := blackFillingWeight q t.1)).symm
    _ = _ := by
      rw [hc, ENNReal.mul_inv (Or.inr hpowTop) (Or.inl haTop), ENNReal.inv_pow]


end BGW.RandomMaps

end
