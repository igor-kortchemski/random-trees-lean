/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxModel
public import BGW.BranchingRandomWalk.CriticalBinaryStoppedLine
public import BGW.BranchingRandomWalk.CriticalDaryField
import BGW.BranchingRandomWalk.CriticalDaryLadderNermanAuxExploration
import BGW.BranchingRandomWalk.CriticalDaryLadderNermanAuxRecords
public import BGW.BranchingRandomWalk.CriticalDaryLadderNermanAuxIntensity
import BGW.BranchingRandomWalk.CriticalDaryLadderNermanAuxLaws
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxBounds
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRenewal
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRegular
import BGW.BranchingRandomWalk.CriticalDaryLadderNermanAuxRegular
/-!
# The critical `d`-ary addressed ladder reproduction
The strict descending-record ladders of the critical deterministic `d`-ary shared-shift field
form an addressed reproduction in tilt-one time. Independent original-field fillers at absent
addresses give all-address independence without changing the raw ladder. The undershoot law is
exponential with rate `1 - sharedShiftCriticalTilt d`; it identifies the intensity, Malthusian
normalization, non-lattice property, finite expected litter and positive finite mean age. The
three raw characteristics and their regularity are supplied for the later ratio theorem.
-/
public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology
namespace BGW.BranchingRandomWalk
open BGW.LocallyFinite
open AddressedNermanRatio
/-! ## Critical `d`-ary ladder data: private J3-equivalent scaffolding -/
namespace CriticalDaryLadderNermanAux
/-- Tilt-one birth position `σ_u = -V'_ξ(u)` on the reused raw ladder tree. Elsewhere the
totalized position at the supplied address is used, without asserting ladder membership.
Law-free totalizations are meaningful for `2 ≤ d`: at `d = 1` the tilt is `0`
and `s / 0 = 0`; at `d = 0` the totalized tilt is `1`. -/
def _root_.BGW.BranchingRandomWalk.criticalDaryLadderPosition (d : ℕ)
    (ω : ReproductionField) (u : Address) : ℝ :=
  -(sharedShiftCriticalTilt d * position 0 ω u)
open scoped Classical in
/-- The active constructor retains simultaneous atoms and zeroes junk coordinates. -/
private def auxiliaryDaryLadderReproduction (d : ℕ) (ω : ReproductionField)
    (u : Address) : Reproduction :=
  let children := BranchingProcess.ladderChildrenList ω u
  ofActive children.length fun i => criticalDaryLadderPosition d ω (children.get i) -
    criticalDaryLadderPosition d ω u
/-- Finite strict-record litters at raw ladder vertices of one original field. -/
private def FiniteCriticalDaryLadder (ω : ReproductionField) : Prop :=
  ∀ u ∈ BranchingProcess.rawLadderTree ω, (BranchingProcess.ladderChildren ω u).Finite
/-- The discounted reproduction intensity is the law of `rho * U`. -/
private def criticalDaryLadderDiscountedIntensity (d : ℕ) (hd : 2 ≤ d) : Measure ℝ :=
  (Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)).map (fun ξ =>
    sharedShiftCriticalTilt d * firstNegativeUndershoot (walkPositions 0 ξ))
/-- The actual intensity has density `exp u` against its discounted version. -/
private def criticalDaryLadderIntensity (d : ℕ) (hd : 2 ≤ d) : Measure ℝ :=
  (criticalDaryLadderDiscountedIntensity d hd).withDensity (fun u => ENNReal.ofReal (Real.exp u))
/-- The raw ladder tree on new addresses uses reproduction at the represented old prefix. -/
private def criticalDaryLadderRawTree (d : ℕ) (ω : ReproductionField) : Tree :=
  tree (fun u => auxiliaryDaryLadderReproduction d ω (BranchingProcess.rawAddress ω u))
open scoped Classical in
/-- Nerman's raw count characteristic: zero at negative age and otherwise the number of strict
record children crossing age `x`. A nonsummable local real family has `tsum` zero.
Law-free totalizations are meaningful for `2 ≤ d`: at `d = 1` the tilt is `0`
and `s / 0 = 0`; at `d = 0` the totalized tilt is `1`. -/
def _root_.BGW.BranchingRandomWalk.criticalDaryLadderCountCharacteristic (d : ℕ)
    (ω : ReproductionField) (u : Address) (x : ℝ) : ℝ :=
  if 0 ≤ x then ∑' v : Address,
    {v | v ∈ BranchingProcess.ladderChildren ω u ∧
      x < criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u}.indicator
        (fun _ => (1 : ℝ)) v
  else 0
open scoped Classical in
/-- Nerman's raw exponential characteristic, with weight `exp (x - (σ_v - σ_u))` on each
crossing strict-record child. Negative age and a nonsummable real family give zero.
Law-free totalizations are meaningful for `2 ≤ d`: at `d = 1` the tilt is `0`
and `s / 0 = 0`; at `d = 0` the totalized tilt is `1`. -/
def _root_.BGW.BranchingRandomWalk.criticalDaryLadderExponentialCharacteristic (d : ℕ)
    (ω : ReproductionField) (u : Address) (x : ℝ) : ℝ :=
  if 0 ≤ x then ∑' v : Address,
    {v | v ∈ BranchingProcess.ladderChildren ω u ∧
      x < criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u}.indicator
        (fun v => Real.exp (x -
          (criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u))) v
  else 0
open scoped Classical in
/-- The raw remainder characteristic, with weight
`(σ_v - σ_u - x) * exp (x - (σ_v - σ_u))` on crossing children. It is zero at negative age and
when its local real family is nonsummable.
Law-free totalizations are meaningful for `2 ≤ d`: at `d = 1` the tilt is `0`
and `s / 0 = 0`; at `d = 0` the totalized tilt is `1`. -/
def _root_.BGW.BranchingRandomWalk.criticalDaryLadderRemainderCharacteristic (d : ℕ)
    (ω : ReproductionField) (u : Address) (x : ℝ) : ℝ :=
  if 0 ≤ x then ∑' v : Address,
    {v | v ∈ BranchingProcess.ladderChildren ω u ∧
      x < criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u}.indicator
        (fun v =>
          (criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u - x) *
            Real.exp (x -
              (criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u))) v
  else 0
/-- On a finite strict-record litter, the count envelope is at most the litter size. -/
private theorem auxiliaryDaryLadderCountCharacteristic_envelope_le (d : ℕ)
    (ω : ReproductionField) (u : Address)
    (hfinite : (BranchingProcess.ladderChildren ω u).Finite) :
    (⨆ x : ℝ, ENNReal.ofReal (criticalDaryLadderCountCharacteristic d ω u x)) ≤
      ((auxiliaryDaryLadderReproduction d ω u).1 : ℝ≥0∞) := by
  classical
  have hcard : (auxiliaryDaryLadderReproduction d ω u).1 = hfinite.toFinset.card := by
    simp [auxiliaryDaryLadderReproduction, BranchingProcess.ladderChildrenList, hfinite]
  rw [hcard, ← ENNReal.ofReal_natCast]
  have h := BranchingProcess.crossing_envelope_le hfinite
    (fun v => criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u)
    (fun x v => (1 : ℝ))
    (B := 1) (by positivity) (fun _ _ => fun _ _ => zero_le_one) (fun _ _ => fun _ _ => le_rfl)
  simpa [criticalDaryLadderCountCharacteristic] using h
/-- On a finite strict-record litter, the exponential envelope is at most the litter size. -/
private theorem auxiliaryDaryLadderExponentialCharacteristic_envelope_le (d : ℕ)
    (ω : ReproductionField) (u : Address)
    (hfinite : (BranchingProcess.ladderChildren ω u).Finite) :
    (⨆ x : ℝ, ENNReal.ofReal (criticalDaryLadderExponentialCharacteristic d ω u x)) ≤
      ((auxiliaryDaryLadderReproduction d ω u).1 : ℝ≥0∞) := by
  classical
  have hcard : (auxiliaryDaryLadderReproduction d ω u).1 = hfinite.toFinset.card := by
    simp [auxiliaryDaryLadderReproduction, BranchingProcess.ladderChildrenList, hfinite]
  rw [hcard, ← ENNReal.ofReal_natCast]
  have h := BranchingProcess.crossing_envelope_le hfinite
    (fun v => criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u)
    (fun x v => Real.exp (x - (criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω
      u)))
    (B := 1) (by positivity) (fun _ _ _ _ => (Real.exp_pos _).le)
    (fun _ _ _ h => Real.exp_le_one_iff.mpr (sub_nonpos.mpr h.le))
  simpa [criticalDaryLadderExponentialCharacteristic] using h
/-- On a finite strict-record litter, `y * exp (-y) ≤ exp (-1)` bounds the remainder envelope
by the litter size divided by `e`. -/
private theorem auxiliaryDaryLadderRemainderCharacteristic_envelope_le (d : ℕ)
    (ω : ReproductionField) (u : Address)
    (hfinite : (BranchingProcess.ladderChildren ω u).Finite) :
    (⨆ x : ℝ, ENNReal.ofReal (criticalDaryLadderRemainderCharacteristic d ω u x)) ≤
      ((auxiliaryDaryLadderReproduction d ω u).1 : ℝ≥0∞) / ENNReal.ofReal (Real.exp 1) := by
  classical
  have hcard : (auxiliaryDaryLadderReproduction d ω u).1 = hfinite.toFinset.card := by
    simp [auxiliaryDaryLadderReproduction, BranchingProcess.ladderChildrenList, hfinite]
  rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (Real.exp_pos 1)]
  have h := BranchingProcess.crossing_envelope_le hfinite
    (fun v => criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u)
    (fun x v => (criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u - x) *
      Real.exp (x - (criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u)))
    (B := Real.exp (-1)) (by positivity)
    (fun _ _ _ h => mul_nonneg (sub_nonneg.mpr h.le) (Real.exp_pos _).le)
    (fun x v _ _ => by
      let a := criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u
      have h : x - a = -(a - x) := by ring
      change (a - x) * Real.exp (x - a) ≤ _
      rw [h]
      exact Real.mul_exp_neg_le_exp_neg_one _)
  simpa [criticalDaryLadderRemainderCharacteristic, div_eq_mul_inv, ← Real.exp_neg,
    mul_comm (Real.exp (-1))] using h
end CriticalDaryLadderNermanAux
/-- A raw field and independent fillers; the abbreviation for the sample. -/
abbrev CriticalDaryLadderSample := BranchingProcess.LadderSample
open CriticalDaryLadderNermanAux
namespace CriticalDaryLadderNermanAux
/-- Reproduction and all three characteristics attached to the raw ladder root. -/
private def auxiliaryDaryLadderRootJointData (d : ℕ) (ω : ReproductionField) :
    BranchingProcess.LadderDatum :=
  (auxiliaryDaryLadderReproduction d ω [], criticalDaryLadderCountCharacteristic d ω [],
    criticalDaryLadderExponentialCharacteristic d ω [],
    criticalDaryLadderRemainderCharacteristic d ω [])
end CriticalDaryLadderNermanAux
/-- A product coupling: original field and one iid original-field filler at every address. -/
def criticalDaryLadderSampleLaw (d : ℕ) (hd : 2 ≤ d) : Measure CriticalDaryLadderSample :=
  (fieldLaw (sharedShiftCriticalDaryLaw d hd)).prod
    (Measure.infinitePi fun _ : Address => fieldLaw (sharedShiftCriticalDaryLaw d hd))
namespace CriticalDaryLadderNermanAux
open scoped Classical in
/-- Select raw data exactly at raw-present addresses and the independent joint filler elsewhere.
 -/
private def auxiliaryDaryLadderJointDataAt (d : ℕ) (ω : CriticalDaryLadderSample) (u : Address) :
    BranchingProcess.LadderDatum :=
  if Present (criticalDaryLadderRawTree d ω.1) u then
    let a := BranchingProcess.rawAddress ω.1 u
    (auxiliaryDaryLadderReproduction d ω.1 a, criticalDaryLadderCountCharacteristic d ω.1 a,
      criticalDaryLadderExponentialCharacteristic d ω.1 a,
      criticalDaryLadderRemainderCharacteristic d ω.1 a)
  else auxiliaryDaryLadderRootJointData d (ω.2 u)
/-- The selected raw data agree with the helper representation. -/
private theorem criticalDaryLadderCountCharacteristic_eq_weighted (d : ℕ)
    (ω : ReproductionField) (u : Address) :
    criticalDaryLadderCountCharacteristic d ω u =
      daryWeightedCrossing d ω (fun _ => 1) u := by
  funext t
  rfl
private theorem criticalDaryLadderExponentialCharacteristic_eq_weighted (d : ℕ)
    (ω : ReproductionField) (u : Address) :
    criticalDaryLadderExponentialCharacteristic d ω u =
      daryWeightedCrossing d ω Real.exp u := by
  funext t
  rfl
private theorem criticalDaryLadderRemainderCharacteristic_eq_weighted (d : ℕ)
    (ω : ReproductionField) (u : Address) :
    criticalDaryLadderRemainderCharacteristic d ω u =
      daryWeightedCrossing d ω (fun x => -x * Real.exp x) u := by
  funext t
  simp only [criticalDaryLadderRemainderCharacteristic, daryWeightedCrossing,
    daryLadderAge, criticalDaryLadderPosition, neg_sub]
private theorem auxiliaryDaryLadderRootJointData_eq_daryRaw (d : ℕ)
    (ω : ReproductionField) : auxiliaryDaryLadderRootJointData d ω =
      daryRawJointDatum d ω [] := by
  exact Prod.ext rfl (Prod.ext (criticalDaryLadderCountCharacteristic_eq_weighted d ω [])
    (Prod.ext (criticalDaryLadderExponentialCharacteristic_eq_weighted d ω [])
      (criticalDaryLadderRemainderCharacteristic_eq_weighted d ω [])))
private theorem auxiliaryDaryLadderJointDataAt_eq_darySelected (d : ℕ)
    (ω : CriticalDaryLadderSample) (u : Address) :
    auxiliaryDaryLadderJointDataAt d ω u = darySelectedJointDatum d ω u := by
  have htree : criticalDaryLadderRawTree d ω.1 = tree (daryRawJointField d ω.1) := by
    congr 1
  unfold auxiliaryDaryLadderJointDataAt darySelectedJointDatum
  rw [htree]
  by_cases hu : Present (tree (daryRawJointField d ω.1)) u
  · simp only [hu, ite_true]
    exact Prod.ext rfl (Prod.ext (criticalDaryLadderCountCharacteristic_eq_weighted _ _ _)
      (Prod.ext (criticalDaryLadderExponentialCharacteristic_eq_weighted _ _ _)
        (criticalDaryLadderRemainderCharacteristic_eq_weighted _ _ _)))
  · simp only [hu, ite_false]
    exact auxiliaryDaryLadderRootJointData_eq_daryRaw d (ω.2 u)
end CriticalDaryLadderNermanAux
/-- The enlarged critical ladder realization. Its all-address independence is Nerman's original
hypothesis, not a present-address weakening. -/
def criticalDaryLadderModel (d : ℕ) (hd : 2 ≤ d) :
    AddressedReproduction CriticalDaryLadderSample where
  law := criticalDaryLadderSampleLaw d hd
  reproduction u ω := (auxiliaryDaryLadderJointDataAt d ω u).1
  intensity := criticalDaryLadderIntensity d hd
/-- Consumer-facing equality for the model intensity. -/
theorem CriticalDaryLadderNermanAux.intensity_eq_daryLadderIntensityMeasure
    (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderModel d hd).intensity = daryLadderIntensityMeasure d hd := by
  change criticalDaryLadderIntensity d hd = daryLadderIntensityMeasure d hd
  rfl
/-- Count projection on the critical `d`-ary domain. `_hd` fixes the public domain without
changing the pointwise raw projection at samples or fillers. -/
@[nolint unusedArguments]
def criticalDaryAddressedCountCharacteristic (d : ℕ) (_hd : 2 ≤ d) :
    AddressedReproduction.Characteristic CriticalDaryLadderSample :=
  fun ω u => (auxiliaryDaryLadderJointDataAt d ω u).2.1
/-- Exponential projection on the critical `d`-ary domain. `_hd` is intentionally unused in the
pointwise raw projection at samples and fillers. -/
@[nolint unusedArguments]
def criticalDaryAddressedExponentialCharacteristic (d : ℕ) (_hd : 2 ≤ d) :
    AddressedReproduction.Characteristic CriticalDaryLadderSample :=
  fun ω u => (auxiliaryDaryLadderJointDataAt d ω u).2.2.1
/-- Remainder projection on the critical `d`-ary domain. `_hd` is intentionally unused in the
pointwise raw projection at samples and fillers. -/
@[nolint unusedArguments]
def criticalDaryAddressedRemainderCharacteristic (d : ℕ) (_hd : 2 ≤ d) :
    AddressedReproduction.Characteristic CriticalDaryLadderSample :=
  fun ω u => (auxiliaryDaryLadderJointDataAt d ω u).2.2.2
private theorem auxiliaryDaryLadderCountCharacteristic_nonneg_raw (d : ℕ)
    (ω : ReproductionField) (u : Address) (t : ℝ) :
    0 ≤ criticalDaryLadderCountCharacteristic d ω u t := by
  classical
  unfold criticalDaryLadderCountCharacteristic
  split_ifs
  · exact tsum_nonneg fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · exact le_rfl
private theorem auxiliaryDaryLadderExponentialCharacteristic_nonneg_raw (d : ℕ)
    (ω : ReproductionField) (u : Address) (t : ℝ) :
    0 ≤ criticalDaryLadderExponentialCharacteristic d ω u t := by
  classical
  unfold criticalDaryLadderExponentialCharacteristic
  split_ifs
  · exact tsum_nonneg fun _ => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  · exact le_rfl
private theorem auxiliaryDaryLadderRemainderCharacteristic_nonneg_raw (d : ℕ)
    (ω : ReproductionField) (u : Address) (t : ℝ) :
    0 ≤ criticalDaryLadderRemainderCharacteristic d ω u t := by
  classical
  unfold criticalDaryLadderRemainderCharacteristic
  split_ifs
  · exact tsum_nonneg fun _ => Set.indicator_nonneg (fun _ hv =>
      mul_nonneg (sub_nonneg.mpr hv.2.le) (Real.exp_pos _).le) _
  · exact le_rfl
/-- Count characteristics are nonnegative at every sample point, including every filler. -/
theorem criticalDaryAddressedCountCharacteristic_nonneg (d : ℕ) (hd : 2 ≤ d)
    (ω : CriticalDaryLadderSample) (u : Address) (t : ℝ) :
    0 ≤ criticalDaryAddressedCountCharacteristic d hd ω u t := by
  classical
  simp only [criticalDaryAddressedCountCharacteristic, auxiliaryDaryLadderJointDataAt,
    auxiliaryDaryLadderRootJointData]
  split_ifs <;> apply auxiliaryDaryLadderCountCharacteristic_nonneg_raw
/-- Count characteristics vanish at negative ages at every sample point. -/
theorem criticalDaryAddressedCountCharacteristic_eq_zero_of_neg (d : ℕ) (hd : 2 ≤ d)
    (ω : CriticalDaryLadderSample)
    (u : Address) {t : ℝ} (ht : t < 0) :
    criticalDaryAddressedCountCharacteristic d hd ω u t = 0 := by
  classical
  simp only [criticalDaryAddressedCountCharacteristic, auxiliaryDaryLadderJointDataAt,
    auxiliaryDaryLadderRootJointData]
  split_ifs <;> simp [criticalDaryLadderCountCharacteristic, not_le.mpr ht]
/-- Count evaluation is jointly measurable on the sample/time product for each address. -/
theorem measurable_criticalDaryAddressedCountCharacteristic (d : ℕ) (hd : 2 ≤ d) (u : Address) :
    Measurable (fun p : CriticalDaryLadderSample × ℝ =>
      criticalDaryAddressedCountCharacteristic d hd p.1 u p.2) := by
  classical
  change Measurable (fun p : CriticalDaryLadderSample × ℝ =>
    (auxiliaryDaryLadderJointDataAt d p.1 u).2.1 p.2)
  simp only [auxiliaryDaryLadderJointDataAt_eq_darySelected]
  convert measurable_darySelectedWeighted d (fun _ => 1) measurable_const u using 1
  funext p
  unfold darySelectedJointDatum daryRawJointDatum
  split_ifs <;> try rfl
/-- Exponential characteristics are nonnegative at every sample point, including fillers. -/
theorem criticalDaryAddressedExponentialCharacteristic_nonneg (d : ℕ) (hd : 2 ≤ d)
    (ω : CriticalDaryLadderSample)
    (u : Address) (t : ℝ) : 0 ≤ criticalDaryAddressedExponentialCharacteristic d hd ω u t := by
  classical
  simp only [criticalDaryAddressedExponentialCharacteristic, auxiliaryDaryLadderJointDataAt,
    auxiliaryDaryLadderRootJointData]
  split_ifs <;> apply auxiliaryDaryLadderExponentialCharacteristic_nonneg_raw
/-- Exponential characteristics vanish at negative ages at every sample point. -/
theorem criticalDaryAddressedExponentialCharacteristic_eq_zero_of_neg (d : ℕ) (hd : 2 ≤ d)
    (ω : CriticalDaryLadderSample)
    (u : Address) {t : ℝ} (ht : t < 0) :
    criticalDaryAddressedExponentialCharacteristic d hd ω u t = 0 := by
  classical
  simp only [criticalDaryAddressedExponentialCharacteristic, auxiliaryDaryLadderJointDataAt,
    auxiliaryDaryLadderRootJointData]
  split_ifs <;> simp [criticalDaryLadderExponentialCharacteristic, not_le.mpr ht]
/-- Exponential evaluation is jointly measurable on the sample/time product. -/
theorem measurable_criticalDaryAddressedExponentialCharacteristic (d : ℕ) (hd : 2 ≤ d)
    (u : Address) :
    Measurable (fun p : CriticalDaryLadderSample × ℝ =>
      criticalDaryAddressedExponentialCharacteristic d hd p.1 u p.2) := by
  classical
  change Measurable (fun p : CriticalDaryLadderSample × ℝ =>
    (auxiliaryDaryLadderJointDataAt d p.1 u).2.2.1 p.2)
  simp only [auxiliaryDaryLadderJointDataAt_eq_darySelected]
  convert measurable_darySelectedWeighted d Real.exp Real.measurable_exp u using 1
  funext p
  unfold darySelectedJointDatum daryRawJointDatum
  split_ifs <;> try rfl
/-- Remainder characteristics are nonnegative at every sample point, including fillers. -/
theorem criticalDaryAddressedRemainderCharacteristic_nonneg (d : ℕ) (hd : 2 ≤ d)
    (ω : CriticalDaryLadderSample)
    (u : Address) (t : ℝ) : 0 ≤ criticalDaryAddressedRemainderCharacteristic d hd ω u t := by
  classical
  simp only [criticalDaryAddressedRemainderCharacteristic, auxiliaryDaryLadderJointDataAt,
    auxiliaryDaryLadderRootJointData]
  split_ifs <;> apply auxiliaryDaryLadderRemainderCharacteristic_nonneg_raw
/-- Remainder characteristics vanish at negative ages at every sample point. -/
theorem criticalDaryAddressedRemainderCharacteristic_eq_zero_of_neg (d : ℕ) (hd : 2 ≤ d)
    (ω : CriticalDaryLadderSample)
    (u : Address) {t : ℝ} (ht : t < 0) :
    criticalDaryAddressedRemainderCharacteristic d hd ω u t = 0 := by
  classical
  simp only [criticalDaryAddressedRemainderCharacteristic, auxiliaryDaryLadderJointDataAt,
    auxiliaryDaryLadderRootJointData]
  split_ifs <;> simp [criticalDaryLadderRemainderCharacteristic, not_le.mpr ht]
/-- Remainder evaluation is jointly measurable on the sample/time product. -/
theorem measurable_criticalDaryAddressedRemainderCharacteristic (d : ℕ) (hd : 2 ≤ d)
    (u : Address) :
    Measurable (fun p : CriticalDaryLadderSample × ℝ =>
      criticalDaryAddressedRemainderCharacteristic d hd p.1 u p.2) := by
  classical
  change Measurable (fun p : CriticalDaryLadderSample × ℝ =>
    (auxiliaryDaryLadderJointDataAt d p.1 u).2.2.2 p.2)
  simp only [auxiliaryDaryLadderJointDataAt_eq_darySelected]
  convert measurable_darySelectedWeighted d (fun x => -x * Real.exp x) (by fun_prop) u using 1
  funext p
  unfold darySelectedJointDatum daryRawJointDatum
  split_ifs <;> try rfl
/-- The product sample law is a probability measure, not merely an almost-sure carrier. -/
theorem isProbabilityMeasure_criticalDaryLadderModel_law (d : ℕ) (hd : 2 ≤ d) :
    IsProbabilityMeasure (criticalDaryLadderModel d hd).law := by
  change IsProbabilityMeasure (criticalDaryLadderSampleLaw d hd)
  unfold criticalDaryLadderSampleLaw
  infer_instance
/-- The first marginal of the enlarged sample law is exactly the original field law. -/
theorem criticalDaryLadderSampleLaw_map_fst (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderSampleLaw d hd).map Prod.fst =
      fieldLaw (sharedShiftCriticalDaryLaw d hd) := by
  rw [criticalDaryLadderSampleLaw, Measure.map_fst_prod, measure_univ, one_smul]
/-- Sorted finite enumeration together with the independent filler is measurable. -/
theorem measurable_criticalDaryLadderModel_reproduction (d : ℕ) (hd : 2 ≤ d) (u : Address) :
    Measurable ((criticalDaryLadderModel d hd).reproduction u) := by
  classical
  change Measurable (fun ω : CriticalDaryLadderSample =>
    (auxiliaryDaryLadderJointDataAt d ω u).1)
  simp only [auxiliaryDaryLadderJointDataAt_eq_darySelected,
    darySelectedJointDatum, daryRawJointDatum, apply_ite]
  exact measurable_darySelectedReproduction d u
namespace CriticalDaryLadderNermanAux
/-- Generation iteration makes the complete joint data independent, including absent
addresses. -/
private theorem iIndepFun_criticalDaryLadderJointData (d : ℕ) (hd : 2 ≤ d) :
    iIndepFun (fun u ω => auxiliaryDaryLadderJointDataAt d ω u)
      (criticalDaryLadderModel d hd).law := by
  let data := fun (ω : BranchingProcess.LadderSample) (u : Address) =>
    auxiliaryDaryLadderJointDataAt d ω u
  have hm (u : Address) : Measurable (fun ω => data ω u) := by
    apply BranchingProcess.measurable_joint_of_eval
    · exact measurable_criticalDaryLadderModel_reproduction d hd u
    · exact measurable_criticalDaryAddressedCountCharacteristic d hd u
    · exact measurable_criticalDaryAddressedExponentialCharacteristic d hd u
    · exact measurable_criticalDaryAddressedRemainderCharacteristic d hd u
  have hm' (u : Address) : Measurable (fun ω => darySelectedJointDatum d ω u) := by
    simpa only [data, auxiliaryDaryLadderJointDataAt_eq_darySelected] using hm u
  have h := darySelectedJointDatum_laws d hd hm'
  simpa only [data, criticalDaryLadderModel, criticalDaryLadderSampleLaw,
    auxiliaryDaryLadderJointDataAt_eq_darySelected] using h.1
/-- Every joint datum has the original root joint law, including filler data. -/
private theorem sameLaw_criticalDaryLadderJointData (d : ℕ) (hd : 2 ≤ d) (u : Address) :
    (criticalDaryLadderModel d hd).law.map (fun ω => auxiliaryDaryLadderJointDataAt d ω u) =
      (criticalDaryLadderModel d hd).law.map
        (fun ω => auxiliaryDaryLadderRootJointData d ω.1) := by
  let data := fun (ω : BranchingProcess.LadderSample) (u : Address) =>
    auxiliaryDaryLadderJointDataAt d ω u
  have hm (u : Address) : Measurable (fun ω => data ω u) := by
    apply BranchingProcess.measurable_joint_of_eval
    · exact measurable_criticalDaryLadderModel_reproduction d hd u
    · exact measurable_criticalDaryAddressedCountCharacteristic d hd u
    · exact measurable_criticalDaryAddressedExponentialCharacteristic d hd u
    · exact measurable_criticalDaryAddressedRemainderCharacteristic d hd u
  have hm' (u : Address) : Measurable (fun ω => darySelectedJointDatum d ω u) := by
    simpa only [data, auxiliaryDaryLadderJointDataAt_eq_darySelected] using hm u
  have h := darySelectedJointDatum_laws d hd hm'
  simpa only [data, criticalDaryLadderModel, criticalDaryLadderSampleLaw,
    auxiliaryDaryLadderJointDataAt_eq_darySelected,
    auxiliaryDaryLadderRootJointData_eq_daryRaw] using h.2 u
/-- On a raw-present address the selected reproduction and characteristics are the raw data at
one and the same represented endpoint. -/
private theorem criticalDaryLadderJointData_eq_raw (d : ℕ)
    (ω : CriticalDaryLadderSample) (u : Address)
    (hu : Present (criticalDaryLadderRawTree d ω.1) u) :
    auxiliaryDaryLadderJointDataAt d ω u =
      let a := BranchingProcess.rawAddress ω.1 u
      (auxiliaryDaryLadderReproduction d ω.1 a,
        criticalDaryLadderCountCharacteristic d ω.1 a,
        criticalDaryLadderExponentialCharacteristic d ω.1 a,
        criticalDaryLadderRemainderCharacteristic d ω.1 a) := by
  simp [auxiliaryDaryLadderJointDataAt, hu]
/-- Filler attachments do not alter the raw addressed ladder tree. -/
private theorem criticalDaryLadderModel_tree (d : ℕ) (hd : 2 ≤ d)
    (ω : CriticalDaryLadderSample) :
    (criticalDaryLadderModel d hd).tree ω = criticalDaryLadderRawTree d ω.1 := by
  symm
  rw [(criticalDaryLadderModel d hd).tree_eq, criticalDaryLadderRawTree]
  apply BranchingProcess.tree_eq_of_eq_on_present
  intro u hu
  exact congrArg Prod.fst (criticalDaryLadderJointData_eq_raw d ω u hu).symm
/-- Raw birth time on present addressed vertices. -/
private theorem criticalDaryLadderModel_birthTime_raw (d : ℕ) (hd : 2 ≤ d)
    (ω : CriticalDaryLadderSample) {u : Address}
    (hu : Present (criticalDaryLadderRawTree d ω.1) u) :
    (criticalDaryLadderModel d hd).birthTime ω u =
      _root_.BGW.BranchingRandomWalk.position 0
        (fun v => auxiliaryDaryLadderReproduction d ω.1 (BranchingProcess.rawAddress ω.1 v)) u := by
  symm
  rw [(criticalDaryLadderModel d hd).birthTime_eq]
  apply BranchingProcess.position_eq_of_eq_on_present _ _ _ 0 hu
  intro v hv
  exact congrArg Prod.fst (criticalDaryLadderJointData_eq_raw d ω v hv).symm
end CriticalDaryLadderNermanAux
/-- Birth counts at each time depend only on the original-field coordinate, not on fillers. -/
theorem criticalDaryLadderModel_totalBirths_filler_invariant (d : ℕ) (hd : 2 ≤ d)
    (ω : ReproductionField) (f g : Address → ReproductionField) (t : ℝ) :
    (criticalDaryLadderModel d hd).totalBirths t (ω, f) =
      (criticalDaryLadderModel d hd).totalBirths t (ω, g) := by
  refine BranchingProcess.totalBirths_congr (criticalDaryLadderModel d hd)
    ((criticalDaryLadderModel_tree d hd (ω, f)).trans (criticalDaryLadderModel_tree d hd (ω,
      g)).symm) ?_ t
  intro u hu
  rw [criticalDaryLadderModel_tree d hd (ω, f)] at hu
  rw [criticalDaryLadderModel_birthTime_raw d hd (ω, f) hu, criticalDaryLadderModel_birthTime_raw d
    hd (ω, g) hu]
/-- The count characteristic sum is pointwise invariant under every change of fillers. -/
theorem criticalDaryLadderModel_countSum_filler_invariant (d : ℕ) (hd : 2 ≤ d)
    (ω : ReproductionField) (f g : Address → ReproductionField) (t : ℝ) :
    (criticalDaryLadderModel d hd).characteristicSum
      (criticalDaryAddressedCountCharacteristic d hd) t (ω, f) =
      (criticalDaryLadderModel d hd).characteristicSum
        (criticalDaryAddressedCountCharacteristic d hd) t (ω, g) := by
  refine BranchingProcess.characteristicSum_congr (criticalDaryLadderModel d hd)
    (criticalDaryAddressedCountCharacteristic d hd)
    ((criticalDaryLadderModel_tree d hd (ω, f)).trans (criticalDaryLadderModel_tree d hd (ω,
      g)).symm) ?_ ?_ t
  · intro u hu
    rw [criticalDaryLadderModel_tree d hd (ω, f)] at hu
    rw [criticalDaryLadderModel_birthTime_raw d hd (ω, f) hu, criticalDaryLadderModel_birthTime_raw
      d hd (ω, g) hu]
  · intro u hu
    rw [criticalDaryLadderModel_tree d hd (ω, f)] at hu
    exact congrArg (fun d => d.2.1)
      ((criticalDaryLadderJointData_eq_raw d (ω, f) u hu).trans
        (criticalDaryLadderJointData_eq_raw d (ω, g) u hu).symm)
/-- The exponential characteristic sum is pointwise invariant under every filler change. -/
theorem criticalDaryLadderModel_exponentialSum_filler_invariant (d : ℕ) (hd : 2 ≤ d)
    (ω : ReproductionField) (f g : Address → ReproductionField) (t : ℝ) :
    (criticalDaryLadderModel d hd).characteristicSum
      (criticalDaryAddressedExponentialCharacteristic d hd) t (ω, f) =
      (criticalDaryLadderModel d hd).characteristicSum
        (criticalDaryAddressedExponentialCharacteristic d hd) t (ω, g) := by
  refine BranchingProcess.characteristicSum_congr (criticalDaryLadderModel d hd)
    (criticalDaryAddressedExponentialCharacteristic d hd)
    ((criticalDaryLadderModel_tree d hd (ω, f)).trans (criticalDaryLadderModel_tree d hd (ω,
      g)).symm) ?_ ?_ t
  · intro u hu
    rw [criticalDaryLadderModel_tree d hd (ω, f)] at hu
    rw [criticalDaryLadderModel_birthTime_raw d hd (ω, f) hu, criticalDaryLadderModel_birthTime_raw
      d hd (ω, g) hu]
  · intro u hu
    rw [criticalDaryLadderModel_tree d hd (ω, f)] at hu
    exact congrArg (fun d => d.2.2.1)
      ((criticalDaryLadderJointData_eq_raw d (ω, f) u hu).trans
        (criticalDaryLadderJointData_eq_raw d (ω, g) u hu).symm)
/-- The remainder characteristic sum is pointwise invariant under every filler change. -/
theorem criticalDaryLadderModel_remainderSum_filler_invariant (d : ℕ) (hd : 2 ≤ d)
    (ω : ReproductionField) (f g : Address → ReproductionField) (t : ℝ) :
    (criticalDaryLadderModel d hd).characteristicSum
      (criticalDaryAddressedRemainderCharacteristic d hd) t (ω, f) =
      (criticalDaryLadderModel d hd).characteristicSum
        (criticalDaryAddressedRemainderCharacteristic d hd) t (ω, g) := by
  refine BranchingProcess.characteristicSum_congr (criticalDaryLadderModel d hd)
    (criticalDaryAddressedRemainderCharacteristic d hd)
    ((criticalDaryLadderModel_tree d hd (ω, f)).trans (criticalDaryLadderModel_tree d hd (ω,
      g)).symm) ?_ ?_ t
  · intro u hu
    rw [criticalDaryLadderModel_tree d hd (ω, f)] at hu
    rw [criticalDaryLadderModel_birthTime_raw d hd (ω, f) hu, criticalDaryLadderModel_birthTime_raw
      d hd (ω, g) hu]
  · intro u hu
    rw [criticalDaryLadderModel_tree d hd (ω, f)] at hu
    exact congrArg (fun d => d.2.2.2)
      ((criticalDaryLadderJointData_eq_raw d (ω, f) u hu).trans
        (criticalDaryLadderJointData_eq_raw d (ω, g) u hu).symm)
/-- Survival is filler-invariant, immediately from the corresponding total-birth identity. -/
theorem criticalDaryLadderModel_survival_filler_invariant (d : ℕ) (hd : 2 ≤ d)
    (ω : ReproductionField) (f g : Address → ReproductionField) :
    (ω, f) ∈ (criticalDaryLadderModel d hd).survival ↔
      (ω, g) ∈ (criticalDaryLadderModel d hd).survival := by
  rw [BranchingProcess.mem_survival, BranchingProcess.mem_survival]
  simp_rw [criticalDaryLadderModel_totalBirths_filler_invariant d hd ω f g]
namespace CriticalDaryLadderNermanAux
/-- On the finite-local-litter event, prefix readdressing is a bijection from new present
addresses onto the whole raw ladder tree. -/
private theorem criticalDaryLadderAddress_bijOn (d : ℕ) (ω : ReproductionField)
    (hfinite : FiniteCriticalDaryLadder ω) :
    Set.BijOn (BranchingProcess.rawAddress ω)
      {u | Present (criticalDaryLadderRawTree d ω) u} (BranchingProcess.rawLadderTree ω) := by
  exact BranchingProcess.ladderAddress_bijOn ω hfinite
/-- Prefix-sum birth time agrees with strict-record position on present addressed vertices. -/
private theorem criticalDaryLadderModel_birthTime (d : ℕ) (hd : 2 ≤ d)
    (ω : CriticalDaryLadderSample) (u : Address)
    (hu : Present ((criticalDaryLadderModel d hd).tree ω) u) :
    (criticalDaryLadderModel d hd).birthTime ω u =
      criticalDaryLadderPosition d ω.1 (BranchingProcess.rawAddress ω.1 u) := by
  rw [criticalDaryLadderModel_tree d hd ω] at hu
  rw [criticalDaryLadderModel_birthTime_raw d hd ω hu]
  exact BranchingProcess.position_eq_address_value (BranchingProcess.ladderChildrenList ω.1)
    (criticalDaryLadderPosition d ω.1) (by simp [criticalDaryLadderPosition]) u hu
end CriticalDaryLadderNermanAux
/-- Reproduction marginals of the independent joint data are independent at every address. -/
theorem iIndepFun_criticalDaryLadderModel_reproduction (d : ℕ) (hd : 2 ≤ d) :
    iIndepFun (criticalDaryLadderModel d hd).reproduction (criticalDaryLadderModel d hd).law := by
  simpa only [Function.comp_def, criticalDaryLadderModel] using
    (iIndepFun_criticalDaryLadderJointData d hd).comp (fun _ d => d.1) (fun _ => measurable_fst)
/-- Reproduction, count and exponential characteristics are jointly independent over addresses.
 -/
theorem iIndepFun_criticalDaryLadderModel_count_exponential (d : ℕ) (hd : 2 ≤ d) :
    iIndepFun (fun u ω =>
      ((criticalDaryLadderModel d hd).reproduction u ω,
        criticalDaryAddressedCountCharacteristic d hd ω u,
        criticalDaryAddressedExponentialCharacteristic d hd ω u))
      (criticalDaryLadderModel d hd).law := by
  simpa only [Function.comp_def, criticalDaryLadderModel, criticalDaryAddressedCountCharacteristic,
    criticalDaryAddressedExponentialCharacteristic] using
    (iIndepFun_criticalDaryLadderJointData d hd).comp
      (fun _ d => (d.1, d.2.1, d.2.2.1))
      (fun _ => measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))
/-- Reproduction, count and remainder characteristics are jointly independent over addresses. -/
theorem iIndepFun_criticalDaryLadderModel_count_remainder (d : ℕ) (hd : 2 ≤ d) :
    iIndepFun (fun u ω =>
      ((criticalDaryLadderModel d hd).reproduction u ω,
        criticalDaryAddressedCountCharacteristic d hd ω u,
        criticalDaryAddressedRemainderCharacteristic d hd ω u))
      (criticalDaryLadderModel d hd).law := by
  simpa only [Function.comp_def, criticalDaryLadderModel, criticalDaryAddressedCountCharacteristic,
    criticalDaryAddressedRemainderCharacteristic] using
    (iIndepFun_criticalDaryLadderJointData d hd).comp
      (fun _ d => (d.1, d.2.1, d.2.2.2))
      (fun _ => measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
/-- Every readdressed litter, including a filler litter, has the root strict-line law. -/
theorem sameLaw_criticalDaryLadderModel_reproduction (d : ℕ) (hd : 2 ≤ d) (u : Address) :
    (criticalDaryLadderModel d hd).law.map ((criticalDaryLadderModel d hd).reproduction u) =
      (criticalDaryLadderModel d hd).law.map ((criticalDaryLadderModel d hd).reproduction []) := by
  classical
  have hm (v : Address) : Measurable (fun ω => auxiliaryDaryLadderJointDataAt d ω v) :=
    BranchingProcess.measurable_joint_of_eval (r := (criticalDaryLadderModel d hd).reproduction v)
      (f := fun ω => criticalDaryAddressedCountCharacteristic d hd ω v)
      (g := fun ω => criticalDaryAddressedExponentialCharacteristic d hd ω v)
      (h := fun ω => criticalDaryAddressedRemainderCharacteristic d hd ω v)
      (measurable_criticalDaryLadderModel_reproduction d hd v)
      (measurable_criticalDaryAddressedCountCharacteristic d hd v)
      (measurable_criticalDaryAddressedExponentialCharacteristic d hd v)
      (measurable_criticalDaryAddressedRemainderCharacteristic d hd v)
  change (criticalDaryLadderModel d hd).law.map
      (Prod.fst ∘ (fun ω => auxiliaryDaryLadderJointDataAt d ω u)) =
    (criticalDaryLadderModel d hd).law.map
      (Prod.fst ∘ (fun ω => auxiliaryDaryLadderJointDataAt d ω []))
  rw [← Measure.map_map measurable_fst (hm u), ← Measure.map_map measurable_fst (hm []),
    sameLaw_criticalDaryLadderJointData d hd u, sameLaw_criticalDaryLadderJointData d hd []]
/-- The empirical one-step intensity is identified after fresh-copy generation iteration. -/
theorem criticalDaryLadderModel_hasReproductionIntensity (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderModel d hd).HasReproductionIntensity := by
  classical
  apply (BranchingProcess.hasReproductionIntensity_iff (criticalDaryLadderModel d hd)).2
  intro A hA
  have hroot (p : CriticalDaryLadderSample) :
      (criticalDaryLadderModel d hd).reproduction [] p =
        auxiliaryDaryLadderReproduction d p.1 [] := by
    simp [criticalDaryLadderModel, auxiliaryDaryLadderJointDataAt,
      BranchingProcess.rawAddress, BranchingProcess.address]
  have hg : Measurable fun ω : ReproductionField =>
      AddressedReproduction.litterMeasure (auxiliaryDaryLadderReproduction d ω []) A := by
    apply (BranchingProcess.measurable_litterMeasure_apply hA).comp
    change Measurable (daryLadderReproduction d [])
    exact measurable_daryLadderReproduction d []
  simp_rw [hroot]
  change criticalDaryLadderIntensity d hd A = ∫⁻ p, _ ∂criticalDaryLadderSampleLaw d hd
  rw [← lintegral_map hg measurable_fst, criticalDaryLadderSampleLaw_map_fst d hd]
  rw [show criticalDaryLadderIntensity d hd = daryLadderIntensityMeasure d hd from rfl]
  rw [daryLadderIntensityMeasure_apply_eq_line d hd A hA]
  apply lintegral_congr_ae
  filter_upwards [ae_criticalDaryStoppedLine_finite d hd] with ω hw
  have hline : BranchingProcess.ladderChildren ω [] = criticalStoppedLine 0 ω :=
    BranchingProcess.ladderChildren_root ω
  have hf : (BranchingProcess.ladderChildren ω []).Finite := by
    rw [hline]
    exact hw 0
  rw [← hline]
  have hC : BranchingProcess.ladderChildrenList ω [] = hf.toFinset.sort (· ≤ ·) := by
    unfold BranchingProcess.ladderChildrenList
    exact dite_eq_left hf
  symm
  refine (congrArg (fun c : List Address => AddressedReproduction.litterMeasure
    (ofActive c.length (fun i => criticalDaryLadderPosition d ω (c.get i) -
      criticalDaryLadderPosition d ω [])) A) hC).trans ?_
  simpa only [criticalDaryLadderPosition, position_nil, mul_zero, neg_zero, sub_zero] using
    BranchingProcess.litterMeasure_sorted_apply hf (criticalDaryLadderPosition d ω) A hA
/-- Every active ladder birth age is strictly positive, including filler births. -/
theorem criticalDaryLadderModel_positiveBirths (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderModel d hd).PositiveBirths := by
  classical
  apply (BranchingProcess.positiveBirths_iff (criticalDaryLadderModel d hd)).2
  have hraw (ω : ReproductionField) (u : Address) (i : ℕ)
      (hi : i < (auxiliaryDaryLadderReproduction d ω u).1) :
      0 < (auxiliaryDaryLadderReproduction d ω u).2 i := by
    change i < (BranchingProcess.ladderChildrenList ω u).length at hi
    rw [auxiliaryDaryLadderReproduction, ofActive_displacement_of_lt _ _ hi]
    have hm := List.get_mem (l := BranchingProcess.ladderChildrenList ω u) ⟨i, hi⟩
    have hc : (BranchingProcess.ladderChildrenList ω u).get ⟨i, hi⟩ ∈ BranchingProcess.ladderChildren ω u := by
      generalize (BranchingProcess.ladderChildrenList ω u).get ⟨i, hi⟩ = v at hm ⊢
      by_cases hf : (BranchingProcess.ladderChildren ω u).Finite
      · simpa [BranchingProcess.ladderChildrenList, hf] using hm
      · simp [BranchingProcess.ladderChildrenList, hf] at hm
    exact sub_pos.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hc.2.2.2.2
      (CriticalDaryDerivativeMartingaleAux.tilt_pos hd)))
  filter_upwards [] with ω
  intro u i
  by_cases hu : Present (criticalDaryLadderRawTree d ω.1) u
  · simpa [criticalDaryLadderModel, auxiliaryDaryLadderJointDataAt, hu] using
      hraw ω.1 (BranchingProcess.rawAddress ω.1 u) i
  · simpa [criticalDaryLadderModel, auxiliaryDaryLadderJointDataAt, hu,
      auxiliaryDaryLadderRootJointData] using hraw (ω.2 u) [] i
namespace CriticalDaryLadderNermanAux
/-- The discounted form of the intensity is the strict-undershoot law in tilt-one time. -/
private theorem criticalDaryLadderDiscountedIntensity_eq (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderIntensity d hd).withDensity (fun u => ENNReal.ofReal (Real.exp (-u))) =
      criticalDaryLadderDiscountedIntensity d hd := by
  exact BranchingProcess.withDensity_exp_neg_cancel _
end CriticalDaryLadderNermanAux
/-- Exponential strict-undershoot support gives non-lattice intensity. -/
theorem criticalDaryLadderModel_nonLattice (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderModel d hd).NonLattice := by
  apply (BranchingProcess.nonLattice_iff (criticalDaryLadderModel d hd)).2
  rw [intensity_eq_daryLadderIntensityMeasure]
  exact daryLadderIntensityMeasure_nonLattice d hd
/-- Beta-zero Condition 6.1: the expected litter size is finite. -/
theorem criticalDaryLadderModel_finiteExpectedLitter (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderModel d hd).intensity Set.univ ≠ ⊤ := by
  rw [intensity_eq_daryLadderIntensityMeasure]
  exact daryLadderIntensityMeasure_finite d hd
/-- The critical ladder intensity has Malthusian parameter one. -/
theorem criticalDaryLadderModel_malthusianOne (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderModel d hd).MalthusianOne := by
  apply (BranchingProcess.malthusianOne_iff (criticalDaryLadderModel d hd)).2
  let _ : IsProbabilityMeasure (criticalDaryStepLaw d hd) :=
    criticalDaryStepLaw_probability d hd
  change (∫⁻ u, ENNReal.ofReal (Real.exp (-u)) ∂criticalDaryLadderIntensity d hd) = 1
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    criticalDaryLadderDiscountedIntensity_eq d hd]
  rw [criticalDaryLadderDiscountedIntensity, Measure.map_apply
    (show Measurable (fun ξ : ℕ → ℝ => sharedShiftCriticalTilt d *
      firstNegativeUndershoot (walkPositions 0 ξ)) from
      measurable_const.mul (measurable_firstNegativeUndershoot_walkPositions 0))
    MeasurableSet.univ]
  simp
/-- Positive finite discounted mean age, identified with the positive undershoot mean. -/
theorem criticalDaryLadderModel_positiveFiniteDiscountedMeanAge (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderModel d hd).PositiveFiniteDiscountedMeanAge := by
  apply (BranchingProcess.positiveFiniteDiscountedMeanAge_iff
    (criticalDaryLadderModel d hd)).2
  rw [intensity_eq_daryLadderIntensityMeasure]
  exact daryLadderIntensityMeasure_meanAge d hd
/-! ## Fresh stopping-line copies and finite exploration -/
namespace CriticalDaryLadderNermanAux
/-- Reconstruct the observation from its second projection; the proof uses
`BranchingProcess.firstLineObservation_line` and `measurable_stoppedLine_zero`. -/
private theorem criticalDaryFirstLineObservation_eq_comp :
    ∃ F : ReproductionField → Set Address × ReproductionField,
      Measurable F ∧ BranchingProcess.firstLineObservation =
        F ∘ (fun ω => (BranchingProcess.firstLineObservation ω).2) := by
  refine ⟨fun r => (criticalStoppedLine 0 r, r),
    BranchingProcess.measurable_stoppedLine_zero.prodMk measurable_id, ?_⟩
  funext ω
  exact Prod.ext (BranchingProcess.firstLineObservation_line ω).symm rfl
/-- Conditional independence uses normalized conditioning and the common J2 interior theorem.
The scaled marginal and unnormalized joint law are retained separately; at zero mass every
restricted measure vanishes. -/
private theorem criticalDaryFirstLine_freshCopies (d : ℕ) (hd : 2 ≤ d)
    {ι : Type*} (roots : ι → Address)
    (hroots : Function.Injective roots) :
    let P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
    let E := {ω : ReproductionField | ∀ j, roots j ∈ criticalStoppedLine 0 ω}
    IndepFun BranchingProcess.firstLineObservation (BranchingProcess.firstLineFreshFields roots)
      (ProbabilityTheory.cond P E) ∧
      (P.restrict E).map (BranchingProcess.firstLineFreshFields roots) =
        (P E) • Measure.infinitePi (fun _ : ι => P) ∧
      (P.restrict E).map (fun ω =>
        (BranchingProcess.firstLineObservation ω, BranchingProcess.firstLineFreshFields roots ω)) =
        ((P.restrict E).map BranchingProcess.firstLineObservation).prod
          (Measure.infinitePi fun _ : ι => P) := by
  exact daryFirstLine_freshCopies_of_ae (sharedShiftCriticalDaryLaw d hd)
    (ae_criticalDaryTotalSurvivingProgeny_ne_top d hd 0) roots hroots
/-- Public-consumer form of the registered fresh-copies theorem. -/
theorem criticalDaryFirstLine_freshCopies_for_consumer (d : ℕ) (hd : 2 ≤ d)
    {ι : Type*} (roots : ι → Address) (hroots : Function.Injective roots) :
    let P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
    let E := {ω : ReproductionField | ∀ j, roots j ∈ criticalStoppedLine 0 ω}
    IndepFun BranchingProcess.firstLineObservation (BranchingProcess.firstLineFreshFields roots)
      (ProbabilityTheory.cond P E) ∧
      (P.restrict E).map (BranchingProcess.firstLineFreshFields roots) =
        (P E) • Measure.infinitePi (fun _ : ι => P) ∧
      (P.restrict E).map (fun ω =>
        (BranchingProcess.firstLineObservation ω, BranchingProcess.firstLineFreshFields roots ω)) =
        ((P.restrict E).map BranchingProcess.firstLineObservation).prod
          (Measure.infinitePi fun _ : ι => P) :=
  criticalDaryFirstLine_freshCopies d hd roots hroots
/-- The complete joint datum is measurable at every address, fillers included. -/
private theorem measurable_criticalDaryLadderJointDataAt (d : ℕ) (hd : 2 ≤ d) (u : Address) :
    Measurable (fun ω : CriticalDaryLadderSample => auxiliaryDaryLadderJointDataAt d ω u) :=
  BranchingProcess.measurable_joint_of_eval (r := (criticalDaryLadderModel d hd).reproduction u)
    (f := fun ω => criticalDaryAddressedCountCharacteristic d hd ω u)
    (g := fun ω => criticalDaryAddressedExponentialCharacteristic d hd ω u)
    (h := fun ω => criticalDaryAddressedRemainderCharacteristic d hd ω u)
    (measurable_criticalDaryLadderModel_reproduction d hd u)
    (measurable_criticalDaryAddressedCountCharacteristic d hd u)
    (measurable_criticalDaryAddressedExponentialCharacteristic d hd u)
    (measurable_criticalDaryAddressedRemainderCharacteristic d hd u)
/-- Selected raw weighted crossings with weights in `[0, 1]` before crossing are regular
characteristics: joint iteration gives independence and the common law, finite litters give
right-continuous D-paths with a rational separant, and the root litter bounds the envelope. -/
private theorem criticalDaryLadder_regular (d : ℕ) (hd : 2 ≤ d)
    (F : BranchingProcess.LadderDatum → ℝ → ℝ) (K : ℝ → ℝ) (hmF : Measurable F)
    (hF : ∀ r a, F (daryRawJointDatum d r a) = daryWeightedCrossing d r K a)
    (hK : Continuous K) (h0 : ∀ x < 0, 0 ≤ K x) (h1 : ∀ x < 0, K x ≤ 1)
    (hnn : ∀ ω u t, 0 ≤ F (auxiliaryDaryLadderJointDataAt d ω u) t)
    (hneg : ∀ ω u t, t < 0 → F (auxiliaryDaryLadderJointDataAt d ω u) t = 0)
    (hmeas : ∀ u, Measurable (fun p : CriticalDaryLadderSample × ℝ =>
      F (auxiliaryDaryLadderJointDataAt d p.1 u) p.2)) :
    (criticalDaryLadderModel d hd).RegularCharacteristic
      (fun ω u => F (auxiliaryDaryLadderJointDataAt d ω u)) := by
  let f (x : BranchingProcess.LadderDatum) := (x.1, F x)
  have hf : Measurable f := measurable_fst.prodMk hmF
  have hm := measurable_criticalDaryLadderJointDataAt d hd
  have hfin : ∀ᵐ p ∂(criticalDaryLadderModel d hd).law,
      (∀ u, (BranchingProcess.ladderChildren p.1 u).Finite) ∧
        ∀ v u, (BranchingProcess.ladderChildren (p.2 v) u).Finite := darySample_ae_finite d hd
  have hpaths : ∀ᵐ p ∂(criticalDaryLadderModel d hd).law, ∀ u,
      DPath (F (auxiliaryDaryLadderJointDataAt d p u)) ∧ ∀ t : ℝ,
        Tendsto (F (auxiliaryDaryLadderJointDataAt d p u)) (𝓝[>] t)
          (𝓝 (F (auxiliaryDaryLadderJointDataAt d p u) t)) := by
    filter_upwards [hfin] with p hp u
    rw [auxiliaryDaryLadderJointDataAt_eq_darySelected]
    exact darySelected_paths d F K hF hK p hp u
  have hind : iIndepFun (fun u ω => ((criticalDaryLadderModel d hd).reproduction u ω,
      F (auxiliaryDaryLadderJointDataAt d ω u))) (criticalDaryLadderModel d hd).law :=
    (iIndepFun_criticalDaryLadderJointData d hd).comp (fun _ => f) (fun _ => hf)
  apply (BranchingProcess.regularCharacteristic_iff _ _).2
  refine ⟨hnn, hneg, hmeas, fun u => hf.comp (hm u), hind, ?_,
    hpaths.mono fun _ h u => (h u).1, ?_, ?_⟩
  · apply (BranchingProcess.sameJointLaw_iff _ _).2
    intro u
    change (criticalDaryLadderModel d hd).law.map
        (f ∘ fun ω => auxiliaryDaryLadderJointDataAt d ω u) =
      (criticalDaryLadderModel d hd).law.map
        (f ∘ fun ω => auxiliaryDaryLadderJointDataAt d ω [])
    rw [← Measure.map_map hf (hm u), ← Measure.map_map hf (hm []),
      sameLaw_criticalDaryLadderJointData d hd u, sameLaw_criticalDaryLadderJointData d hd []]
  · apply (BranchingProcess.separable_iff _).2
    exact ⟨Set.range ((↑) : ℚ → ℝ), Set.countable_range _, Rat.denseRange_cast,
      hpaths.mono fun _ h u => BranchingProcess.separableOn_rat_of_right (h u).2⟩
  · have hbound : ∀ᵐ p ∂(criticalDaryLadderModel d hd).law,
        AddressedReproduction.characteristicEnvelope
          (fun ω u => F (auxiliaryDaryLadderJointDataAt d ω u)) p ≤
          (((criticalDaryLadderModel d hd).reproduction [] p).1 : ℝ≥0∞) := by
      filter_upwards [hfin] with p hp
      rw [BranchingProcess.characteristicEnvelope_eq]
      change (⨆ t : ℝ, ENNReal.ofReal (F (auxiliaryDaryLadderJointDataAt d p []) t)) ≤
        ((auxiliaryDaryLadderJointDataAt d p []).1.1 : ℝ≥0∞)
      rw [auxiliaryDaryLadderJointDataAt_eq_darySelected]
      exact darySelected_envelope_le d F K hF h0 h1 p (hp.1 [])
    have hI := (BranchingProcess.hasReproductionIntensity_iff _).mp
      (criticalDaryLadderModel_hasReproductionIntensity d hd) Set.univ MeasurableSet.univ
    simp only [daryLitterMeasure_univ] at hI
    exact ne_top_of_le_ne_top
      (by rw [← hI]; exact criticalDaryLadderModel_finiteExpectedLitter d hd)
      (lintegral_mono_ae hbound)
/-- Remainder weights `-x * exp x` are nonnegative before crossing. -/
private theorem daryRemainderWeight_nonneg (x : ℝ) (h : x < 0) : 0 ≤ -x * Real.exp x :=
  mul_nonneg (neg_nonneg.mpr h.le) (Real.exp_nonneg _)
/-- Remainder weights `-x * exp x` are at most `exp (-1) ≤ 1`. -/
private theorem daryRemainderWeight_le_one (x : ℝ) : -x * Real.exp x ≤ 1 := by
  simpa only [neg_neg] using (Real.mul_exp_neg_le_exp_neg_one (-x)).trans
    (Real.exp_le_one_iff.mpr (by norm_num))
end CriticalDaryLadderNermanAux
/-- Joint iteration gives the regular count characteristic, fillers included. -/
theorem criticalDaryLadderModel_regularCharacteristic_count (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderModel d hd).RegularCharacteristic
      (criticalDaryAddressedCountCharacteristic d hd) := by
  exact criticalDaryLadder_regular d hd (fun x => x.2.1) (fun _ => 1)
    (measurable_fst.comp measurable_snd) (fun _ _ => rfl) continuous_const
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    (criticalDaryAddressedCountCharacteristic_nonneg d hd)
    (fun ω u _ ht => criticalDaryAddressedCountCharacteristic_eq_zero_of_neg d hd ω u ht)
    (measurable_criticalDaryAddressedCountCharacteristic d hd)
/-- Joint iteration gives the regular exponential characteristic and its finite envelope. -/
theorem criticalDaryLadderModel_regularCharacteristic_exponential (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderModel d hd).RegularCharacteristic
      (criticalDaryAddressedExponentialCharacteristic d hd) := by
  exact criticalDaryLadder_regular d hd (fun x => x.2.2.1) Real.exp
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) (fun _ _ => rfl)
    Real.continuous_exp (fun x _ => Real.exp_nonneg x)
    (fun _ h => Real.exp_le_one_iff.mpr h.le)
    (criticalDaryAddressedExponentialCharacteristic_nonneg d hd)
    (fun ω u _ ht => criticalDaryAddressedExponentialCharacteristic_eq_zero_of_neg d hd ω u ht)
    (measurable_criticalDaryAddressedExponentialCharacteristic d hd)
/-- Joint iteration gives the regular remainder characteristic and its finite envelope. -/
theorem criticalDaryLadderModel_regularCharacteristic_remainder (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderModel d hd).RegularCharacteristic
      (criticalDaryAddressedRemainderCharacteristic d hd) := by
  exact criticalDaryLadder_regular d hd (fun x => x.2.2.2) (fun x => -x * Real.exp x)
    (measurable_snd.comp (measurable_snd.comp measurable_snd)) (fun _ _ => rfl)
    (by fun_prop) daryRemainderWeight_nonneg (fun x _ => daryRemainderWeight_le_one x)
    (criticalDaryAddressedRemainderCharacteristic_nonneg d hd)
    (fun ω u _ ht => criticalDaryAddressedRemainderCharacteristic_eq_zero_of_neg d hd ω u ht)
    (measurable_criticalDaryAddressedRemainderCharacteristic d hd)
namespace CriticalDaryLadderNermanAux
/-- The second discounted reproduction moment used in the nonexplosion estimate. -/
private def criticalDaryLadderSecondDiscountedMoment (d : ℕ) (hd : 2 ≤ d) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (Real.exp (-2 * u)) ∂criticalDaryLadderIntensity d hd
/-- The second discounted moment `∫ e^{-2u} dμ` is below one. -/
private theorem criticalDaryLadderSecondDiscountedMoment_lt_one (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryLadderSecondDiscountedMoment d hd < 1 := by
  change (∫⁻ u, ENNReal.ofReal (Real.exp (-2 * u))
    ∂daryLadderIntensityMeasure d hd) < 1
  exact daryLadderIntensityMeasure_secondMoment_lt_one d hd
/-- Expected births are bounded by `exp(2t)` times the geometric series `sum q^n`. -/
private theorem criticalDaryLadder_nonexplosion_bound (d : ℕ) (hd : 2 ≤ d)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫⁻ ω, (criticalDaryLadderModel d hd).totalBirths t ω
      ∂(criticalDaryLadderModel d hd).law) ≤
      ENNReal.ofReal (Real.exp (2 * t)) *
        ∑' n : ℕ, criticalDaryLadderSecondDiscountedMoment d hd ^ n := by
  let _ : IsProbabilityMeasure (criticalDaryLadderModel d hd).law :=
    isProbabilityMeasure_criticalDaryLadderModel_law d hd
  have h := BranchingProcess.lintegral_totalBirths_le (criticalDaryLadderModel d hd)
    (measurable_criticalDaryLadderModel_reproduction d hd)
    (iIndepFun_criticalDaryLadderModel_reproduction d hd)
    (criticalDaryLadderModel_hasReproductionIntensity d hd)
    (sameLaw_criticalDaryLadderModel_reproduction d hd) (max t 0)
  rwa [max_eq_left ht] at h
end CriticalDaryLadderNermanAux
/-- Nonexplosion and positive ages give simultaneous finite births at all real times. -/
theorem ae_criticalDaryLadder_finite_births (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂(criticalDaryLadderModel d hd).law, ∀ t : ℝ,
      (criticalDaryLadderModel d hd).totalBirths t ω ≠ ⊤ := by
  let _ := isProbabilityMeasure_criticalDaryLadderModel_law d hd
  exact BranchingProcess.ae_finite_births_of_regular _
    (criticalDaryLadderModel_hasReproductionIntensity d hd)
    (criticalDaryLadderModel_positiveBirths d hd) (criticalDaryLadderModel_malthusianOne d hd)
    _ (criticalDaryLadderModel_regularCharacteristic_count d hd)
namespace CriticalDaryLadderNermanAux
/-- Successive strict records on the original first-child lineage, starting at root index zero,
are embedded as ladder descendants at the corresponding record vertices. -/
private def HasSuccessiveStrictDaryRecords (ω : ReproductionField) : Prop :=
  let ξ := fun n => (ω (List.replicate n 1)).2 0
  ∃ τ : ℕ → ℕ, StrictMono τ ∧ τ 0 = 0 ∧
    (∀ n : ℕ, (∀ j < τ (n + 1), walkPositions 0 ξ (τ n) ≤ walkPositions 0 ξ j) ∧
      walkPositions 0 ξ (τ (n + 1)) < walkPositions 0 ξ (τ n)) ∧
    ∀ n : ℕ, List.replicate (τ n) 1 ∈ BranchingProcess.rawLadderTree ω
/-- The original field's iid first-child increments have negative drift, hence successive strict
records almost surely. Their vertices form an infinite embedded ladder lineage. -/
private theorem ae_hasSuccessiveStrictDaryRecords (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd), HasSuccessiveStrictDaryRecords ω := by
  simpa only [HasSuccessiveStrictDaryRecords,
    show BranchingProcess.rawLadderTree = fun ω => ⋃ m : ℕ, Nat.rec ({[]} : Set Address)
      (fun _ prev => {v | ∃ a ∈ prev, v ∈ BranchingProcess.ladderChildren ω a}) m from
      funext fun ω => (BranchingProcess.rawLadderTree_eq_of_generations ω _ rfl
        (fun _ => rfl)).symm] using ae_daryFirstChild_records d hd
end CriticalDaryLadderNermanAux
/-- Arbitrarily many distinct original-field record births give eventual finite thresholds for
the birth count, hence corrected survival; simultaneous finite births remain a separate conjunct.
Transport to the product sample uses `criticalDaryLadderSampleLaw_map_fst d hd`;
arbitrary fillers are removed by the birth-count and survival invariance lemmas. No
nonempty-litter shortcut or singular spine change is used. -/
theorem ae_criticalDaryLadder_survival (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂(criticalDaryLadderModel d hd).law,
      ω ∈ (criticalDaryLadderModel d hd).survival := by
  apply BranchingProcess.ae_survival_of_strictMono_bijOn (criticalDaryLadderModel d hd) (fun ω _ => ω)
    (criticalDaryLadderSampleLaw_map_fst d hd)
    (criticalDaryLadderModel_survival_filler_invariant d hd)
  have hfin : ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      FiniteCriticalDaryLadder ω :=
    (ae_daryLadderChildren_finite d hd).mono fun _ h u _ => h u
  filter_upwards [hfin, ae_hasSuccessiveStrictDaryRecords d hd] with ω hω hrec
  obtain ⟨τ, hτ, _hzero, _hstep, hmem⟩ := hrec
  refine ⟨?_, τ, hτ, hmem⟩
  simpa only [criticalDaryLadderModel_tree] using criticalDaryLadderAddress_bijOn d ω hω
namespace CriticalDaryLadderNermanAux
/-- The original `d`-ary field has simultaneous finite strict-record litters. -/
private theorem ae_finiteCriticalDaryLadder (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd), FiniteCriticalDaryLadder ω := by
  exact (ae_daryLadderChildren_finite d hd).mono fun _ h u _ => h u
end CriticalDaryLadderNermanAux
end BGW.BranchingRandomWalk
