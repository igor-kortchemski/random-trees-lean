/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRatio
import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxConstruction
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxMeasurable
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxBounds
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxAcceptance
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRenewal
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRecords
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxLaws
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxCharacteristics
/-!
# Nerman's ratio theorem for addressed reproduction
The abstract ratio theorem and its critical-binary instance; elementary support is auxiliary.
-/
public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology
namespace BGW.BranchingRandomWalk
open BGW.LocallyFinite
namespace AddressedNermanRatio
/-! ## Critical binary ladder data: private J3-equivalent scaffolding -/
/-- Strict lower-exit descendants, read at prefix parents. Private to avoid a public J3 alias. -/
private def auxiliaryLadderChild (ω : ReproductionField) (u v : Address) : Prop :=
  u <+: v ∧ u.length < v.length ∧ Present (tree ω) v ∧
    (∀ k, u.length ≤ k → k < v.length →
      position 0 ω u ≤ position 0 ω (v.take k)) ∧
    position 0 ω v < position 0 ω u
/-- The `n`-th generation of strict lower-exit descendants, with the root at generation zero. -/
private def auxiliaryLadderGeneration (ω : ReproductionField) : ℕ → Set Address
  | 0 => {[]}
  | n + 1 => {v | ∃ u ∈ auxiliaryLadderGeneration ω n, auxiliaryLadderChild ω u v}
/-- The union of all strict lower-exit ladder generations. -/
private def auxiliaryLadderTree (ω : ReproductionField) : Set Address :=
  ⋃ n : ℕ, auxiliaryLadderGeneration ω n
/-- Original position converted to tilt-one time. -/
private def auxiliaryLadderPosition (ω : ReproductionField) (u : Address) : ℝ :=
  -(criticalBinaryTilt * position 0 ω u)
open scoped Classical in
/-- Finite strict-record children, with the empty-list fallback at an infinite litter. -/
private def auxiliaryLadderChildrenList (ω : ReproductionField) (u : Address) : List Address :=
  if h : {v : Address | auxiliaryLadderChild ω u v}.Finite then
    h.toFinset.sort (· ≤ ·)
  else []
open scoped Classical in
/-- The active constructor retains simultaneous atoms and zeroes junk coordinates. -/
private def auxiliaryLadderReproduction (ω : ReproductionField) (u : Address) : Reproduction :=
  let children := auxiliaryLadderChildrenList ω u
  ofActive children.length fun i => auxiliaryLadderPosition ω (children.get i) -
    auxiliaryLadderPosition ω u
/-- Simultaneous local finiteness rules out every empty-list fallback used below. -/
private def FiniteCriticalLadder (ω : ReproductionField) : Prop :=
  ∀ u ∈ auxiliaryLadderTree ω, {v : Address | auxiliaryLadderChild ω u v}.Finite
/-- The discounted reproduction intensity is the law of `rho * U`. -/
private def criticalLadderDiscountedIntensity : Measure ℝ :=
  (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)).map (fun ξ =>
    criticalBinaryTilt * firstNegativeUndershoot (walkPositions 0 ξ))
/-- The actual intensity has density `exp u` against its discounted version. -/
private def criticalLadderIntensity : Measure ℝ :=
  criticalLadderDiscountedIntensity.withDensity (fun u => ENNReal.ofReal (Real.exp u))
open scoped Classical in
/-- Extend a represented prefix by one enumerated strict-record child. -/
private def auxiliaryLadderAddress (ω : ReproductionField) (u : Address) : Address :=
  u.foldl (fun a j => (auxiliaryLadderChildrenList ω a).getD (j - 1) []) []
/-- The raw ladder tree on new addresses uses reproduction at the represented old prefix. -/
private def criticalLadderRawTree (ω : ReproductionField) : Tree :=
  tree (fun u => auxiliaryLadderReproduction ω (auxiliaryLadderAddress ω u))
open scoped Classical in
/-- The raw local count characteristic: zero at negative age and exact crossing. A nonsummable
real `tsum` has the standard zero default, excluded on finite-local-litter events. -/
private def auxiliaryLadderCountCharacteristic (ω : ReproductionField) (u : Address)
    (x : ℝ) : ℝ :=
  if 0 ≤ x then ∑' v : Address,
    {v | auxiliaryLadderChild ω u v ∧
      x < auxiliaryLadderPosition ω v - auxiliaryLadderPosition ω u}.indicator
        (fun _ => (1 : ℝ)) v
  else 0
open scoped Classical in
/-- The raw exponential characteristic, with the same real-`tsum` convention. -/
private def auxiliaryLadderExponentialCharacteristic (ω : ReproductionField) (u : Address)
    (x : ℝ) : ℝ :=
  if 0 ≤ x then ∑' v : Address,
    {v | auxiliaryLadderChild ω u v ∧
      x < auxiliaryLadderPosition ω v - auxiliaryLadderPosition ω u}.indicator
        (fun v => Real.exp (x -
          (auxiliaryLadderPosition ω v - auxiliaryLadderPosition ω u))) v
  else 0
open scoped Classical in
/-- The raw remainder characteristic, with the same real-`tsum` convention. -/
private def auxiliaryLadderRemainderCharacteristic (ω : ReproductionField) (u : Address)
    (x : ℝ) : ℝ :=
  if 0 ≤ x then ∑' v : Address,
    {v | auxiliaryLadderChild ω u v ∧
      x < auxiliaryLadderPosition ω v - auxiliaryLadderPosition ω u}.indicator
        (fun v =>
          (auxiliaryLadderPosition ω v - auxiliaryLadderPosition ω u - x) *
            Real.exp (x -
              (auxiliaryLadderPosition ω v - auxiliaryLadderPosition ω u))) v
  else 0
/-- On a finite strict-record litter, the count envelope is at most the litter size. -/
private theorem auxiliaryLadderCountCharacteristic_envelope_le
    (ω : ReproductionField) (u : Address)
    (hfinite : {v : Address | auxiliaryLadderChild ω u v}.Finite) :
    (⨆ x : ℝ, ENNReal.ofReal (auxiliaryLadderCountCharacteristic ω u x)) ≤
      ((auxiliaryLadderReproduction ω u).1 : ℝ≥0∞) := by
  classical
  have hcard : (auxiliaryLadderReproduction ω u).1 = hfinite.toFinset.card := by
    simp [auxiliaryLadderReproduction, auxiliaryLadderChildrenList, hfinite]
  rw [hcard, ← ENNReal.ofReal_natCast]
  have h := BranchingProcess.crossing_envelope_le hfinite
    (fun v => auxiliaryLadderPosition ω v - auxiliaryLadderPosition ω u)
    (fun x v => (1 : ℝ))
    (B := 1) (by positivity) (fun _ _ => fun _ _ => zero_le_one) (fun _ _ => fun _ _ => le_rfl)
  simpa [auxiliaryLadderCountCharacteristic] using h
/-- On a finite strict-record litter, the exponential envelope is at most the litter size. -/
private theorem auxiliaryLadderExponentialCharacteristic_envelope_le
    (ω : ReproductionField) (u : Address)
    (hfinite : {v : Address | auxiliaryLadderChild ω u v}.Finite) :
    (⨆ x : ℝ, ENNReal.ofReal (auxiliaryLadderExponentialCharacteristic ω u x)) ≤
      ((auxiliaryLadderReproduction ω u).1 : ℝ≥0∞) := by
  classical
  have hcard : (auxiliaryLadderReproduction ω u).1 = hfinite.toFinset.card := by
    simp [auxiliaryLadderReproduction, auxiliaryLadderChildrenList, hfinite]
  rw [hcard, ← ENNReal.ofReal_natCast]
  have h := BranchingProcess.crossing_envelope_le hfinite
    (fun v => auxiliaryLadderPosition ω v - auxiliaryLadderPosition ω u)
    (fun x v => Real.exp (x - (auxiliaryLadderPosition ω v - auxiliaryLadderPosition ω u)))
    (B := 1) (by positivity) (fun _ _ _ _ => (Real.exp_pos _).le)
    (fun _ _ _ h => Real.exp_le_one_iff.mpr (sub_nonpos.mpr h.le))
  simpa [auxiliaryLadderExponentialCharacteristic] using h
/-- On a finite strict-record litter, `y * exp (-y) ≤ exp (-1)` bounds the remainder envelope
by the litter size divided by `e`. -/
private theorem auxiliaryLadderRemainderCharacteristic_envelope_le
    (ω : ReproductionField) (u : Address)
    (hfinite : {v : Address | auxiliaryLadderChild ω u v}.Finite) :
    (⨆ x : ℝ, ENNReal.ofReal (auxiliaryLadderRemainderCharacteristic ω u x)) ≤
      ((auxiliaryLadderReproduction ω u).1 : ℝ≥0∞) / ENNReal.ofReal (Real.exp 1) := by
  classical
  have hcard : (auxiliaryLadderReproduction ω u).1 = hfinite.toFinset.card := by
    simp [auxiliaryLadderReproduction, auxiliaryLadderChildrenList, hfinite]
  rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (Real.exp_pos 1)]
  have h := BranchingProcess.crossing_envelope_le hfinite
    (fun v => auxiliaryLadderPosition ω v - auxiliaryLadderPosition ω u)
    (fun x v => (auxiliaryLadderPosition ω v - auxiliaryLadderPosition ω u - x) *
      Real.exp (x - (auxiliaryLadderPosition ω v - auxiliaryLadderPosition ω u)))
    (B := Real.exp (-1)) (by positivity)
    (fun _ _ _ h => mul_nonneg (sub_nonneg.mpr h.le) (Real.exp_pos _).le)
    (fun x v _ _ => by
      let a := auxiliaryLadderPosition ω v - auxiliaryLadderPosition ω u
      have h : x - a = -(a - x) := by ring
      change (a - x) * Real.exp (x - a) ≤ _
      rw [h]
      exact Real.mul_exp_neg_le_exp_neg_one _)
  simpa [auxiliaryLadderRemainderCharacteristic, div_eq_mul_inv, ← Real.exp_neg,
    mul_comm (Real.exp (-1))] using h
/-- One joint datum keeps reproduction and all three characteristics at the same vertex. -/
private abbrev CriticalLadderJointData :=
  Reproduction × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)
/-- A raw field and independent original-field fillers for addresses absent from the ladder. -/
abbrev CriticalLadderSample := ReproductionField × (Address → ReproductionField)
/-- Reproduction and all three characteristics attached to the raw ladder root. -/
private def auxiliaryLadderRootJointData (ω : ReproductionField) : CriticalLadderJointData :=
  (auxiliaryLadderReproduction ω [], auxiliaryLadderCountCharacteristic ω [],
    auxiliaryLadderExponentialCharacteristic ω [],
    auxiliaryLadderRemainderCharacteristic ω [])
/-- A product coupling: original field and one iid original-field filler at every address. -/
def criticalLadderSampleLaw : Measure CriticalLadderSample :=
  (fieldLaw sharedShiftCriticalBinaryLaw).prod
    (Measure.infinitePi fun _ : Address => fieldLaw sharedShiftCriticalBinaryLaw)
open scoped Classical in
/-- Select raw data exactly at raw-present addresses and the independent joint filler elsewhere. -/
private def auxiliaryLadderJointDataAt (ω : CriticalLadderSample) (u : Address) :
    CriticalLadderJointData :=
  if Present (criticalLadderRawTree ω.1) u then
    let a := auxiliaryLadderAddress ω.1 u
    (auxiliaryLadderReproduction ω.1 a, auxiliaryLadderCountCharacteristic ω.1 a,
      auxiliaryLadderExponentialCharacteristic ω.1 a,
      auxiliaryLadderRemainderCharacteristic ω.1 a)
  else auxiliaryLadderRootJointData (ω.2 u)
/-- The enlarged critical ladder realization. Its all-address independence is Nerman's original
hypothesis, not a present-address weakening. -/
def criticalLadderModel : AddressedReproduction CriticalLadderSample where
  law := criticalLadderSampleLaw
  reproduction u ω := (auxiliaryLadderJointDataAt ω u).1
  intensity := criticalLadderIntensity
/-- Count data are read from the same selected joint datum as reproduction. -/
def criticalAddressedCountCharacteristic :
    AddressedReproduction.Characteristic CriticalLadderSample :=
  fun ω u => (auxiliaryLadderJointDataAt ω u).2.1
/-- Exponential data are read from the same selected joint datum as reproduction. -/
def criticalAddressedExponentialCharacteristic :
    AddressedReproduction.Characteristic CriticalLadderSample :=
  fun ω u => (auxiliaryLadderJointDataAt ω u).2.2.1
/-- Remainder data are read from the same selected joint datum as reproduction. -/
def criticalAddressedRemainderCharacteristic :
    AddressedReproduction.Characteristic CriticalLadderSample :=
  fun ω u => (auxiliaryLadderJointDataAt ω u).2.2.2

private theorem auxiliaryLadderCountCharacteristic_nonneg_raw
    (ω : ReproductionField) (u : Address) (t : ℝ) :
    0 ≤ auxiliaryLadderCountCharacteristic ω u t := by
  classical
  unfold auxiliaryLadderCountCharacteristic
  split_ifs
  · exact tsum_nonneg fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · exact le_rfl

private theorem auxiliaryLadderExponentialCharacteristic_nonneg_raw
    (ω : ReproductionField) (u : Address) (t : ℝ) :
    0 ≤ auxiliaryLadderExponentialCharacteristic ω u t := by
  classical
  unfold auxiliaryLadderExponentialCharacteristic
  split_ifs
  · exact tsum_nonneg fun _ => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  · exact le_rfl

private theorem auxiliaryLadderRemainderCharacteristic_nonneg_raw
    (ω : ReproductionField) (u : Address) (t : ℝ) :
    0 ≤ auxiliaryLadderRemainderCharacteristic ω u t := by
  classical
  unfold auxiliaryLadderRemainderCharacteristic
  split_ifs with ht
  · refine tsum_nonneg fun v => ?_
    by_cases hv : auxiliaryLadderChild ω u v ∧
        t < auxiliaryLadderPosition ω v - auxiliaryLadderPosition ω u
    · simpa [hv] using mul_nonneg (sub_nonneg.mpr hv.2.le) (Real.exp_pos _).le
    · simp [hv]
  · exact le_rfl

/-- Count characteristics are nonnegative at every sample point, including every filler. -/
theorem criticalAddressedCountCharacteristic_nonneg (ω : CriticalLadderSample)
    (u : Address) (t : ℝ) : 0 ≤ criticalAddressedCountCharacteristic ω u t := by
  classical
  simp only [criticalAddressedCountCharacteristic, auxiliaryLadderJointDataAt,
    auxiliaryLadderRootJointData]
  split_ifs <;> apply auxiliaryLadderCountCharacteristic_nonneg_raw
/-- Count characteristics vanish at negative ages at every sample point. -/
theorem criticalAddressedCountCharacteristic_eq_zero_of_neg (ω : CriticalLadderSample)
    (u : Address) {t : ℝ} (ht : t < 0) : criticalAddressedCountCharacteristic ω u t = 0 := by
  classical
  simp only [criticalAddressedCountCharacteristic, auxiliaryLadderJointDataAt,
    auxiliaryLadderRootJointData]
  split_ifs <;> simp [auxiliaryLadderCountCharacteristic, not_le.mpr ht]
/-- Count evaluation is jointly measurable on the sample/time product for each address. -/
theorem measurable_criticalAddressedCountCharacteristic (u : Address) :
    Measurable (fun p : CriticalLadderSample × ℝ =>
      criticalAddressedCountCharacteristic p.1 u p.2) := by
  classical
  convert BranchingProcess.measurable_ladderCrossingSum (fun _ _ _ => 1)
    (fun _ _ => measurable_const) u using 1
  funext p
  unfold criticalAddressedCountCharacteristic auxiliaryLadderJointDataAt BranchingProcess.selectedLadderData
  dsimp only
  split_ifs <;> try rfl
  all_goals rename_i h h'; first | exact (h' h).elim | exact (h h').elim
/-- Exponential characteristics are nonnegative at every sample point, including fillers. -/
theorem criticalAddressedExponentialCharacteristic_nonneg (ω : CriticalLadderSample)
    (u : Address) (t : ℝ) : 0 ≤ criticalAddressedExponentialCharacteristic ω u t := by
  classical
  simp only [criticalAddressedExponentialCharacteristic, auxiliaryLadderJointDataAt,
    auxiliaryLadderRootJointData]
  split_ifs <;> apply auxiliaryLadderExponentialCharacteristic_nonneg_raw
/-- Exponential characteristics vanish at negative ages at every sample point. -/
theorem criticalAddressedExponentialCharacteristic_eq_zero_of_neg (ω : CriticalLadderSample)
    (u : Address) {t : ℝ} (ht : t < 0) :
    criticalAddressedExponentialCharacteristic ω u t = 0 := by
  classical
  simp only [criticalAddressedExponentialCharacteristic, auxiliaryLadderJointDataAt,
    auxiliaryLadderRootJointData]
  split_ifs <;> simp [auxiliaryLadderExponentialCharacteristic, not_le.mpr ht]
/-- Exponential evaluation is jointly measurable on the sample/time product. -/
theorem measurable_criticalAddressedExponentialCharacteristic (u : Address) :
    Measurable (fun p : CriticalLadderSample × ℝ =>
      criticalAddressedExponentialCharacteristic p.1 u p.2) := by
  classical
  convert BranchingProcess.measurable_ladderCrossingSum
    (fun a v p => Real.exp (p.2 - BranchingProcess.ladderAge a v p.1))
    (fun a v => (measurable_snd.sub
      ((BranchingProcess.measurable_ladderAge a v).comp measurable_fst)).exp) u using 1
  funext p
  unfold criticalAddressedExponentialCharacteristic auxiliaryLadderJointDataAt
    BranchingProcess.selectedLadderData
  dsimp only
  split_ifs <;> try rfl
  all_goals rename_i h h'; first | exact (h' h).elim | exact (h h').elim
/-- Remainder characteristics are nonnegative at every sample point, including fillers. -/
theorem criticalAddressedRemainderCharacteristic_nonneg (ω : CriticalLadderSample)
    (u : Address) (t : ℝ) : 0 ≤ criticalAddressedRemainderCharacteristic ω u t := by
  classical
  simp only [criticalAddressedRemainderCharacteristic, auxiliaryLadderJointDataAt,
    auxiliaryLadderRootJointData]
  split_ifs <;> apply auxiliaryLadderRemainderCharacteristic_nonneg_raw
/-- Remainder characteristics vanish at negative ages at every sample point. -/
theorem criticalAddressedRemainderCharacteristic_eq_zero_of_neg (ω : CriticalLadderSample)
    (u : Address) {t : ℝ} (ht : t < 0) :
    criticalAddressedRemainderCharacteristic ω u t = 0 := by
  classical
  simp only [criticalAddressedRemainderCharacteristic, auxiliaryLadderJointDataAt,
    auxiliaryLadderRootJointData]
  split_ifs <;> simp [auxiliaryLadderRemainderCharacteristic, not_le.mpr ht]
/-- Remainder evaluation is jointly measurable on the sample/time product. -/
theorem measurable_criticalAddressedRemainderCharacteristic (u : Address) :
    Measurable (fun p : CriticalLadderSample × ℝ =>
      criticalAddressedRemainderCharacteristic p.1 u p.2) := by
  classical
  convert BranchingProcess.measurable_ladderCrossingSum (fun a v p => (BranchingProcess.ladderAge a v p.1 - p.2) *
      Real.exp (p.2 - BranchingProcess.ladderAge a v p.1))
    (fun a v => by
      have hm : Measurable (fun p : ReproductionField × ℝ => BranchingProcess.ladderAge a v p.1) :=
        (BranchingProcess.measurable_ladderAge a v).comp measurable_fst
      exact (hm.sub measurable_snd).mul ((measurable_snd.sub hm).exp)) u using 1
  funext p
  unfold criticalAddressedRemainderCharacteristic auxiliaryLadderJointDataAt
    BranchingProcess.selectedLadderData
  dsimp only
  split_ifs <;> try rfl
  all_goals rename_i h h'; first | exact (h' h).elim | exact (h h').elim
/-- An arbitrary filler section used only on present addresses, where its choice is irrelevant. -/
private def auxiliaryLadderSection (ω : ReproductionField) : CriticalLadderSample :=
  (ω, fun _ => ω)
/-- The product sample law is a probability measure, not merely an almost-sure carrier. -/
theorem isProbabilityMeasure_criticalLadderModel_law :
    IsProbabilityMeasure criticalLadderModel.law := by
  change IsProbabilityMeasure criticalLadderSampleLaw
  unfold criticalLadderSampleLaw
  infer_instance
/-- The first marginal of the enlarged sample law is exactly the original field law. -/
theorem criticalLadderSampleLaw_map_fst :
    criticalLadderSampleLaw.map Prod.fst = fieldLaw sharedShiftCriticalBinaryLaw := by
  rw [criticalLadderSampleLaw, Measure.map_fst_prod, measure_univ, one_smul]
/-- Generation iteration makes the complete joint data independent, including absent
addresses. -/
private theorem iIndepFun_criticalLadderJointData :
    iIndepFun (fun u ω => auxiliaryLadderJointDataAt ω u) criticalLadderModel.law := by
  exact (BranchingProcess.selectedDatum_laws BranchingProcess.measurable_selectedDatum).1
/-- Every joint datum has the original root joint law, including filler data. -/
private theorem sameLaw_criticalLadderJointData (u : Address) :
    criticalLadderModel.law.map (fun ω => auxiliaryLadderJointDataAt ω u) =
      criticalLadderModel.law.map (fun ω => auxiliaryLadderRootJointData ω.1) := by
  exact (BranchingProcess.selectedDatum_laws BranchingProcess.measurable_selectedDatum).2 u
/-- On a raw-present address the selected reproduction and characteristics are the raw data at
one and the same represented endpoint. -/
private theorem criticalLadderJointData_eq_raw (ω : CriticalLadderSample) (u : Address)
    (hu : Present (criticalLadderRawTree ω.1) u) :
    auxiliaryLadderJointDataAt ω u =
      let a := auxiliaryLadderAddress ω.1 u
      (auxiliaryLadderReproduction ω.1 a, auxiliaryLadderCountCharacteristic ω.1 a,
        auxiliaryLadderExponentialCharacteristic ω.1 a,
        auxiliaryLadderRemainderCharacteristic ω.1 a) := by
  simp [auxiliaryLadderJointDataAt, hu]
/-- Filler attachments do not alter the raw addressed ladder tree. -/
private theorem criticalLadderModel_tree (ω : CriticalLadderSample) :
    criticalLadderModel.tree ω = criticalLadderRawTree ω.1 := by
  symm
  rw [criticalLadderModel.tree_eq, criticalLadderRawTree]
  apply BranchingProcess.tree_eq_of_eq_on_present
  intro u hu
  exact congrArg Prod.fst (criticalLadderJointData_eq_raw ω u hu).symm
private theorem criticalLadderModel_birthTime_raw (ω : CriticalLadderSample)
    {u : Address} (hu : Present (criticalLadderRawTree ω.1) u) :
    criticalLadderModel.birthTime ω u =
      _root_.BGW.BranchingRandomWalk.position 0
        (fun v => auxiliaryLadderReproduction ω.1 (auxiliaryLadderAddress ω.1 v)) u := by
  symm
  rw [criticalLadderModel.birthTime_eq]
  apply BranchingProcess.position_eq_of_eq_on_present _ _ _ 0 hu
  intro v hv
  exact congrArg Prod.fst (criticalLadderJointData_eq_raw ω v hv).symm
/-- Birth counts at each time depend only on the original-field coordinate, not on fillers. -/
theorem criticalLadderModel_totalBirths_filler_invariant
    (ω : ReproductionField) (f g : Address → ReproductionField) (t : ℝ) :
    criticalLadderModel.totalBirths t (ω, f) =
      criticalLadderModel.totalBirths t (ω, g) := by
  refine BranchingProcess.totalBirths_congr criticalLadderModel
    ((criticalLadderModel_tree (ω, f)).trans (criticalLadderModel_tree (ω, g)).symm) ?_ t
  intro u hu
  rw [criticalLadderModel_tree (ω, f)] at hu
  rw [criticalLadderModel_birthTime_raw (ω, f) hu, criticalLadderModel_birthTime_raw (ω, g) hu]
/-- The count characteristic sum is pointwise invariant under every change of fillers. -/
theorem criticalLadderModel_countSum_filler_invariant
    (ω : ReproductionField) (f g : Address → ReproductionField) (t : ℝ) :
    criticalLadderModel.characteristicSum criticalAddressedCountCharacteristic t (ω, f) =
      criticalLadderModel.characteristicSum criticalAddressedCountCharacteristic t (ω, g) := by
  refine BranchingProcess.characteristicSum_congr criticalLadderModel criticalAddressedCountCharacteristic
    ((criticalLadderModel_tree (ω, f)).trans (criticalLadderModel_tree (ω, g)).symm) ?_ ?_ t
  · intro u hu
    rw [criticalLadderModel_tree (ω, f)] at hu
    rw [criticalLadderModel_birthTime_raw (ω, f) hu, criticalLadderModel_birthTime_raw (ω, g) hu]
  · intro u hu
    rw [criticalLadderModel_tree (ω, f)] at hu
    exact congrArg (fun d => d.2.1)
      ((criticalLadderJointData_eq_raw (ω, f) u hu).trans
        (criticalLadderJointData_eq_raw (ω, g) u hu).symm)
/-- The exponential characteristic sum is pointwise invariant under every filler change. -/
theorem criticalLadderModel_exponentialSum_filler_invariant
    (ω : ReproductionField) (f g : Address → ReproductionField) (t : ℝ) :
    criticalLadderModel.characteristicSum criticalAddressedExponentialCharacteristic t (ω, f) =
      criticalLadderModel.characteristicSum
        criticalAddressedExponentialCharacteristic t (ω, g) := by
  refine BranchingProcess.characteristicSum_congr criticalLadderModel
    criticalAddressedExponentialCharacteristic
    ((criticalLadderModel_tree (ω, f)).trans (criticalLadderModel_tree (ω, g)).symm) ?_ ?_ t
  · intro u hu
    rw [criticalLadderModel_tree (ω, f)] at hu
    rw [criticalLadderModel_birthTime_raw (ω, f) hu, criticalLadderModel_birthTime_raw (ω, g) hu]
  · intro u hu
    rw [criticalLadderModel_tree (ω, f)] at hu
    exact congrArg (fun d => d.2.2.1)
      ((criticalLadderJointData_eq_raw (ω, f) u hu).trans
        (criticalLadderJointData_eq_raw (ω, g) u hu).symm)
/-- The remainder characteristic sum is pointwise invariant under every filler change. -/
theorem criticalLadderModel_remainderSum_filler_invariant
    (ω : ReproductionField) (f g : Address → ReproductionField) (t : ℝ) :
    criticalLadderModel.characteristicSum criticalAddressedRemainderCharacteristic t (ω, f) =
      criticalLadderModel.characteristicSum
        criticalAddressedRemainderCharacteristic t (ω, g) := by
  refine BranchingProcess.characteristicSum_congr criticalLadderModel criticalAddressedRemainderCharacteristic
    ((criticalLadderModel_tree (ω, f)).trans (criticalLadderModel_tree (ω, g)).symm) ?_ ?_ t
  · intro u hu
    rw [criticalLadderModel_tree (ω, f)] at hu
    rw [criticalLadderModel_birthTime_raw (ω, f) hu, criticalLadderModel_birthTime_raw (ω, g) hu]
  · intro u hu
    rw [criticalLadderModel_tree (ω, f)] at hu
    exact congrArg (fun d => d.2.2.2)
      ((criticalLadderJointData_eq_raw (ω, f) u hu).trans
        (criticalLadderJointData_eq_raw (ω, g) u hu).symm)
/-- Survival is filler-invariant, immediately from the corresponding total-birth identity. -/
theorem criticalLadderModel_survival_filler_invariant
    (ω : ReproductionField) (f g : Address → ReproductionField) :
    (ω, f) ∈ criticalLadderModel.survival ↔ (ω, g) ∈ criticalLadderModel.survival := by
  rw [BranchingProcess.mem_survival, BranchingProcess.mem_survival]
  simp_rw [criticalLadderModel_totalBirths_filler_invariant ω f g]
/-- On the finite-local-litter event, prefix readdressing is a bijection from new present
addresses onto the whole raw ladder tree. -/
private theorem criticalLadderAddress_bijOn (ω : ReproductionField)
    (hfinite : FiniteCriticalLadder ω) :
    Set.BijOn (auxiliaryLadderAddress ω)
      {u | Present (criticalLadderRawTree ω) u} (auxiliaryLadderTree ω) := by
  exact BranchingProcess.ladderAddress_bijOn_of_generation_eq ω (auxiliaryLadderGeneration ω) rfl
    (fun n => by rw [auxiliaryLadderGeneration]; rfl) hfinite
/-- Prefix-sum birth time agrees with strict-record position on present addressed vertices. -/
private theorem criticalLadderModel_birthTime (ω : CriticalLadderSample) (u : Address)
    (hu : Present (criticalLadderModel.tree ω) u) :
    criticalLadderModel.birthTime ω u =
      auxiliaryLadderPosition ω.1 (auxiliaryLadderAddress ω.1 u) := by
  rw [criticalLadderModel_tree ω] at hu
  rw [criticalLadderModel_birthTime_raw ω hu]
  exact BranchingProcess.position_eq_address_value (auxiliaryLadderChildrenList ω.1)
    (auxiliaryLadderPosition ω.1) (by simp [auxiliaryLadderPosition]) u hu
/-- Sorted finite enumeration together with the independent filler is measurable. -/
theorem measurable_criticalLadderModel_reproduction (u : Address) :
    Measurable (criticalLadderModel.reproduction u) := by
  classical
  simp only [criticalLadderModel, auxiliaryLadderJointDataAt, apply_ite]
  exact BranchingProcess.measurable_selectedLadderReproduction u
/-- Reproduction marginals of the independent joint data are independent at every address. -/
theorem iIndepFun_criticalLadderModel_reproduction :
    iIndepFun criticalLadderModel.reproduction criticalLadderModel.law := by
  simpa only [Function.comp_def, criticalLadderModel] using
    iIndepFun_criticalLadderJointData.comp (fun _ d => d.1) (fun _ => measurable_fst)
/-- Reproduction, count and exponential characteristics are jointly independent over addresses. -/
theorem iIndepFun_criticalLadderModel_count_exponential :
    iIndepFun (fun u ω =>
      (criticalLadderModel.reproduction u ω, criticalAddressedCountCharacteristic ω u,
        criticalAddressedExponentialCharacteristic ω u)) criticalLadderModel.law := by
  simpa only [Function.comp_def, criticalLadderModel, criticalAddressedCountCharacteristic,
    criticalAddressedExponentialCharacteristic] using
    iIndepFun_criticalLadderJointData.comp
      (fun _ d => (d.1, d.2.1, d.2.2.1))
      (fun _ => measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))
/-- Reproduction, count and remainder characteristics are jointly independent over addresses. -/
theorem iIndepFun_criticalLadderModel_count_remainder :
    iIndepFun (fun u ω =>
      (criticalLadderModel.reproduction u ω, criticalAddressedCountCharacteristic ω u,
        criticalAddressedRemainderCharacteristic ω u)) criticalLadderModel.law := by
  simpa only [Function.comp_def, criticalLadderModel, criticalAddressedCountCharacteristic,
    criticalAddressedRemainderCharacteristic] using
    iIndepFun_criticalLadderJointData.comp
      (fun _ d => (d.1, d.2.1, d.2.2.2))
      (fun _ => measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
/-- Every readdressed litter, including a filler litter, has the root strict-line law. -/
theorem sameLaw_criticalLadderModel_reproduction (u : Address) :
    criticalLadderModel.law.map (criticalLadderModel.reproduction u) =
      criticalLadderModel.law.map (criticalLadderModel.reproduction []) := by
  classical
  have hm (v : Address) : Measurable (fun ω => auxiliaryLadderJointDataAt ω v) :=
    BranchingProcess.measurable_joint_of_eval (r := criticalLadderModel.reproduction v)
      (f := fun ω => criticalAddressedCountCharacteristic ω v)
      (g := fun ω => criticalAddressedExponentialCharacteristic ω v)
      (h := fun ω => criticalAddressedRemainderCharacteristic ω v)
      (measurable_criticalLadderModel_reproduction v)
      (measurable_criticalAddressedCountCharacteristic v)
      (measurable_criticalAddressedExponentialCharacteristic v)
      (measurable_criticalAddressedRemainderCharacteristic v)
  change criticalLadderModel.law.map (Prod.fst ∘ (fun ω => auxiliaryLadderJointDataAt ω u)) =
    criticalLadderModel.law.map (Prod.fst ∘ (fun ω => auxiliaryLadderJointDataAt ω []))
  rw [← Measure.map_map measurable_fst (hm u), ← Measure.map_map measurable_fst (hm []),
    sameLaw_criticalLadderJointData u, sameLaw_criticalLadderJointData []]
/-- The root litter has the prescribed mean point measure. -/
theorem criticalLadderModel_hasReproductionIntensity :
    criticalLadderModel.HasReproductionIntensity := by
  classical
  apply (BranchingProcess.hasReproductionIntensity_iff criticalLadderModel).2
  intro A hA
  have hroot (p : CriticalLadderSample) :
      criticalLadderModel.reproduction [] p = auxiliaryLadderReproduction p.1 [] := by
    simp [criticalLadderModel, auxiliaryLadderJointDataAt, auxiliaryLadderAddress]
  have hg : Measurable fun ω : ReproductionField =>
      AddressedReproduction.litterMeasure (auxiliaryLadderReproduction ω []) A :=
    (BranchingProcess.measurable_litterMeasure_apply hA).comp (BranchingProcess.measurable_ladderReproduction [])
  simp_rw [hroot]
  change criticalLadderIntensity A = ∫⁻ p, _ ∂criticalLadderSampleLaw
  rw [← lintegral_map hg measurable_fst, criticalLadderSampleLaw_map_fst]
  change BranchingProcess.intensity A = ∫⁻ ω, _ ∂fieldLaw sharedShiftCriticalBinaryLaw
  rw [BranchingProcess.intensity_apply_eq_line A hA]
  apply lintegral_congr_ae
  filter_upwards [ae_criticalStoppedLine_finite] with ω hw
  have hline : {v | auxiliaryLadderChild ω [] v} = criticalStoppedLine 0 ω := by
    ext v
    cases v with
    | nil => simp [auxiliaryLadderChild, criticalStoppedLine]
    | cons j v => simp [auxiliaryLadderChild, criticalStoppedLine]
  have hf : {v | auxiliaryLadderChild ω [] v}.Finite := by
    rw [hline]
    exact hw 0
  rw [← hline]
  have hC : auxiliaryLadderChildrenList ω [] = hf.toFinset.sort (· ≤ ·) := by
    unfold auxiliaryLadderChildrenList
    exact dite_eq_left hf
  symm
  refine (congrArg (fun c : List Address => AddressedReproduction.litterMeasure
    (ofActive c.length (fun i => auxiliaryLadderPosition ω (c.get i) -
      auxiliaryLadderPosition ω [])) A) hC).trans ?_
  simpa only [auxiliaryLadderPosition, position_nil, mul_zero, neg_zero, sub_zero] using
    BranchingProcess.litterMeasure_sorted_apply hf (auxiliaryLadderPosition ω) A hA
/-- Every active ladder birth age is strictly positive, including filler births. -/
theorem criticalLadderModel_positiveBirths : criticalLadderModel.PositiveBirths := by
  classical
  apply (BranchingProcess.positiveBirths_iff criticalLadderModel).2
  have hraw (ω : ReproductionField) (u : Address) (i : ℕ)
      (hi : i < (auxiliaryLadderReproduction ω u).1) :
      0 < (auxiliaryLadderReproduction ω u).2 i := by
    change i < (auxiliaryLadderChildrenList ω u).length at hi
    rw [auxiliaryLadderReproduction, ofActive_displacement_of_lt _ _ hi]
    have hm := List.get_mem (l := auxiliaryLadderChildrenList ω u) ⟨i, hi⟩
    have hc : auxiliaryLadderChild ω u ((auxiliaryLadderChildrenList ω u).get ⟨i, hi⟩) := by
      generalize (auxiliaryLadderChildrenList ω u).get ⟨i, hi⟩ = v at hm ⊢
      by_cases hf : {v : Address | auxiliaryLadderChild ω u v}.Finite
      · simpa [auxiliaryLadderChildrenList, hf] using hm
      · simp [auxiliaryLadderChildrenList, hf] at hm
    exact sub_pos.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hc.2.2.2.2 BranchingProcess.ladderTilt_pos))
  filter_upwards [] with ω
  intro u i
  by_cases hu : Present (criticalLadderRawTree ω.1) u
  · simpa [criticalLadderModel, auxiliaryLadderJointDataAt, hu] using
      hraw ω.1 (auxiliaryLadderAddress ω.1 u) i
  · simpa [criticalLadderModel, auxiliaryLadderJointDataAt, hu,
      auxiliaryLadderRootJointData] using hraw (ω.2 u) [] i
/-- The discounted form of the intensity is the strict-undershoot law in tilt-one time. -/
private theorem criticalLadderDiscountedIntensity_eq :
    criticalLadderIntensity.withDensity (fun u => ENNReal.ofReal (Real.exp (-u))) =
      criticalLadderDiscountedIntensity := by
  exact BranchingProcess.withDensity_exp_neg_cancel _

example : criticalLadderIntensity.withDensity (fun u => ENNReal.ofReal (Real.exp (-u))) =
    criticalLadderDiscountedIntensity := by
  exact criticalLadderDiscountedIntensity_eq
/-- Exponential strict-undershoot support gives non-lattice intensity. -/
theorem criticalLadderModel_nonLattice : criticalLadderModel.NonLattice := by
  exact (BranchingProcess.nonLattice_iff criticalLadderModel).2 BranchingProcess.criticalLadderIntensity_nonLattice
/-- Beta-zero Condition 6.1: the expected litter size is finite. -/
theorem criticalLadderModel_finiteExpectedLitter :
    criticalLadderModel.intensity Set.univ ≠ ⊤ := by
  exact BranchingProcess.criticalLadderIntensity_finite
/-- The critical ladder intensity has Malthusian parameter one. -/
theorem criticalLadderModel_malthusianOne : criticalLadderModel.MalthusianOne := by
  apply (BranchingProcess.malthusianOne_iff criticalLadderModel).2
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  change (∫⁻ u, ENNReal.ofReal (Real.exp (-u)) ∂criticalLadderIntensity) = 1
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    criticalLadderDiscountedIntensity_eq]
  rw [criticalLadderDiscountedIntensity, Measure.map_apply
    (show Measurable (fun ξ : ℕ → ℝ => criticalBinaryTilt *
      firstNegativeUndershoot (walkPositions 0 ξ)) from
      measurable_const.mul (measurable_firstNegativeUndershoot_walkPositions 0))
    MeasurableSet.univ]
  simp
/-- Positive finite discounted mean age, identified with the positive undershoot mean. -/
theorem criticalLadderModel_positiveFiniteDiscountedMeanAge :
    criticalLadderModel.PositiveFiniteDiscountedMeanAge := by
  exact (BranchingProcess.positiveFiniteDiscountedMeanAge_iff criticalLadderModel).2
    BranchingProcess.criticalLadderIntensity_meanAge
/-! ## Fresh stopping-line copies and finite exploration -/
open scoped Classical in
/-- Vertices whose entire prefix survives threshold zero; only these litters are revealed. -/
private def auxiliaryFirstLineInterior (ω : ReproductionField) : Set Address :=
  {u | Present (tree ω) u ∧ ∀ k ≤ u.length, 0 ≤ position 0 ω (u.take k)}
open scoped Classical in
/-- The threshold-zero finite-exploration coordinates, exactly the J2 interior mask;
coordinates outside the observed interior receive the empty-litter filler. -/
private def auxiliaryFiniteExploration (ω : ReproductionField) : ReproductionField :=
  fun u => if u ∈ auxiliaryFirstLineInterior ω then ω u else (0, fun _ => 0)
open scoped Classical in
/-- Record the stopped line separately and retain no reproduction outside the explored interior. -/
private def auxiliaryFirstLineObservation (ω : ReproductionField) :
    Set Address × ReproductionField :=
  (criticalStoppedLine 0 ω, auxiliaryFiniteExploration ω)
/-- Threshold-zero J3A observation is measurably reconstructed from the finite exploration. -/
private theorem criticalFirstLineObservation_eq_comp :
    ∃ F : ReproductionField → Set Address × ReproductionField,
      Measurable F ∧ auxiliaryFirstLineObservation = F ∘ auxiliaryFiniteExploration := by
  refine ⟨fun r => (criticalStoppedLine 0 r, r),
    BranchingProcess.measurable_stoppedLine_zero.prodMk measurable_id, ?_⟩
  funext ω
  classical
  have he : auxiliaryFiniteExploration ω = fun u =>
      if Present (tree ω) u ∧ (∀ k ≤ u.length, 0 ≤ position 0 ω (u.take k))
      then ω u else (0, fun _ => 0) := by
    funext u
    simp only [auxiliaryFiniteExploration, auxiliaryFirstLineInterior, Set.mem_ofPred_eq]
    split_ifs with h <;> first | exact ite_eq_left h | exact ite_eq_right h
  exact congrArg (fun L => (L, auxiliaryFiniteExploration ω))
    (he.symm ▸ (BranchingProcess.stoppedLine_zero_mask ω).symm)
open scoped Classical in
/-- The fresh endpoint subtree includes its own reproduction; nonendpoints get an empty field. -/
private def auxiliaryFirstLineFreshField (ω : ReproductionField) (u : Address) :
    ReproductionField :=
  if u ∈ criticalStoppedLine 0 ω then criticalDescendantField ω u
  else (fun _ => (0, fun _ => 0))
open scoped Classical in
/-- The fresh fields indexed by endpoint addresses, with empty fields away from endpoints. -/
private def auxiliaryFirstLineFreshFields {ι : Type*} (roots : ι → Address)
    (ω : ReproductionField) : ι → ReproductionField :=
  fun j => auxiliaryFirstLineFreshField ω (roots j)
/-- Conditional independence uses normalized conditioning. The scaled marginal and unnormalized
joint law are retained separately; at zero mass all displayed restricted measures vanish. -/
private theorem criticalFirstLine_freshCopies {ι : Type*} (roots : ι → Address)
    (hroots : Function.Injective roots) :
    let P := fieldLaw sharedShiftCriticalBinaryLaw
    let E := {ω : ReproductionField | ∀ j, roots j ∈ criticalStoppedLine 0 ω}
    IndepFun auxiliaryFirstLineObservation (auxiliaryFirstLineFreshFields roots)
      (ProbabilityTheory.cond P E) ∧
      (P.restrict E).map (auxiliaryFirstLineFreshFields roots) =
        (P E) • Measure.infinitePi (fun _ : ι => P) ∧
      (P.restrict E).map (fun ω =>
        (auxiliaryFirstLineObservation ω, auxiliaryFirstLineFreshFields roots ω)) =
        ((P.restrict E).map auxiliaryFirstLineObservation).prod
          (Measure.infinitePi fun _ : ι => P) := by
  exact BranchingProcess.firstLine_freshCopies roots hroots


/-- The positive-mass single-endpoint event exercises all three conditional laws. -/
example :
    let P := fieldLaw sharedShiftCriticalBinaryLaw
    let E := {ω : ReproductionField | ∀ _ : Unit, ([1] : Address) ∈ criticalStoppedLine 0 ω}
    IsProbabilityMeasure (ProbabilityTheory.cond P E) ∧
      IndepFun auxiliaryFirstLineObservation
        (auxiliaryFirstLineFreshFields (fun _ : Unit => ([1] : Address)))
        (ProbabilityTheory.cond P E) ∧
      (P.restrict E).map (auxiliaryFirstLineFreshFields (fun _ : Unit => ([1] : Address))) =
        (P E) • Measure.infinitePi (fun _ : Unit => P) ∧
      (P.restrict E).map (fun ω => (auxiliaryFirstLineObservation ω,
        auxiliaryFirstLineFreshFields (fun _ : Unit => ([1] : Address)) ω)) =
        ((P.restrict E).map auxiliaryFirstLineObservation).prod
          (Measure.infinitePi fun _ : Unit => P) := by
  intro P E
  have hE : 0 < P E := BranchingProcess.criticalBinary_single_root_line_event_pos
  let _ := ProbabilityTheory.cond_isProbabilityMeasure hE.ne'
  have hroots : Function.Injective (fun _ : Unit => ([1] : Address)) :=
    fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨hnormalized, hscaled, hjoint⟩ := criticalFirstLine_freshCopies
    (fun _ : Unit => ([1] : Address)) hroots
  exact ⟨inferInstance, hnormalized, hscaled, hjoint⟩

/-- Joint iteration gives the regular count characteristic, fillers included. -/
theorem criticalLadderModel_regularCharacteristic_count :
    criticalLadderModel.RegularCharacteristic criticalAddressedCountCharacteristic := by
  exact BranchingProcess.ladderModel_regular_count criticalLadderModel_hasReproductionIntensity
/-- Joint iteration gives the regular exponential characteristic and its finite envelope. -/
theorem criticalLadderModel_regularCharacteristic_exponential :
    criticalLadderModel.RegularCharacteristic criticalAddressedExponentialCharacteristic := by
  exact BranchingProcess.ladderModel_regular_exponential criticalLadderModel_hasReproductionIntensity
/-- Joint iteration gives the regular remainder characteristic and its finite envelope. -/
theorem criticalLadderModel_regularCharacteristic_remainder :
    criticalLadderModel.RegularCharacteristic criticalAddressedRemainderCharacteristic := by
  exact BranchingProcess.ladderModel_regular_remainder criticalLadderModel_hasReproductionIntensity
/-- The second discounted reproduction moment used in the nonexplosion estimate. -/
private def criticalLadderSecondDiscountedMoment : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (Real.exp (-2 * u)) ∂criticalLadderIntensity
/-- The critical binary ladder strictly satisfies `q < 1`. -/
private theorem criticalLadderSecondDiscountedMoment_lt_one :
    criticalLadderSecondDiscountedMoment < 1 := by
  exact BranchingProcess.criticalLadderIntensity_secondMoment_lt_one

example : criticalLadderSecondDiscountedMoment < 1 := by
  exact criticalLadderSecondDiscountedMoment_lt_one
/-- Expected births are bounded by `exp(2t)` times the geometric series `sum q^n`. -/
private theorem criticalLadder_nonexplosion_bound (t : ℝ) (ht : 0 ≤ t) :
    (∫⁻ ω, criticalLadderModel.totalBirths t ω ∂criticalLadderModel.law) ≤
      ENNReal.ofReal (Real.exp (2 * t)) *
        ∑' n : ℕ, criticalLadderSecondDiscountedMoment ^ n := by
  let _ : IsProbabilityMeasure criticalLadderModel.law :=
    isProbabilityMeasure_criticalLadderModel_law
  have h := BranchingProcess.lintegral_totalBirths_le criticalLadderModel
    measurable_criticalLadderModel_reproduction iIndepFun_criticalLadderModel_reproduction
    criticalLadderModel_hasReproductionIntensity sameLaw_criticalLadderModel_reproduction (max t 0)
  rwa [max_eq_left ht] at h
/-- Nonexplosion and positive ages give simultaneous finite births at all real times. -/
theorem ae_criticalLadder_finite_births :
    ∀ᵐ ω ∂criticalLadderModel.law, ∀ t : ℝ,
      criticalLadderModel.totalBirths t ω ≠ ⊤ := by
  let _ := isProbabilityMeasure_criticalLadderModel_law
  exact BranchingProcess.ae_finite_births_of_regular _ criticalLadderModel_hasReproductionIntensity
    criticalLadderModel_positiveBirths criticalLadderModel_malthusianOne
    _ criticalLadderModel_regularCharacteristic_count
/-- Successive strict records on the original first-child lineage, starting at root index zero,
are embedded as ladder descendants at the corresponding record vertices. -/
private def HasSuccessiveStrictRecords (ω : ReproductionField) : Prop :=
  let ξ := fun n => (ω (List.replicate n 1)).2 0
  ∃ τ : ℕ → ℕ, StrictMono τ ∧ τ 0 = 0 ∧
    (∀ n : ℕ, (∀ j < τ (n + 1), walkPositions 0 ξ (τ n) ≤ walkPositions 0 ξ j) ∧
      walkPositions 0 ξ (τ (n + 1)) < walkPositions 0 ξ (τ n)) ∧
    ∀ n : ℕ, List.replicate (τ n) 1 ∈ auxiliaryLadderTree ω
/-- The original field's iid first-child increments have negative drift, hence successive strict
records almost surely. Their vertices form an infinite embedded ladder lineage. -/
private theorem ae_hasSuccessiveStrictRecords :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, HasSuccessiveStrictRecords ω := by
  simpa only [HasSuccessiveStrictRecords, show auxiliaryLadderTree = BranchingProcess.rawLadderTree from
    funext fun ω => BranchingProcess.rawLadderTree_eq_of_generations ω _ rfl (fun _ => rfl),
    BranchingProcess.rawLadderTree] using BranchingProcess.ae_firstChild_records
/-- The original binary field has simultaneous finite strict-record litters. -/
private theorem ae_finiteCriticalLadder :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, FiniteCriticalLadder ω := by
  exact BranchingProcess.ae_ladderChildren_finite.mono fun _ h u _ => h u
/-- Arbitrarily many distinct original-field record births give eventual finite thresholds for
the birth count, hence corrected survival; simultaneous finite births remain a separate conjunct.
Transport to the product sample uses `criticalLadderSampleLaw_map_fst`; arbitrary fillers are
removed by the birth-count and survival invariance lemmas. No nonempty-litter shortcut or singular
spine change is used. -/
theorem ae_criticalLadder_survival :
    ∀ᵐ ω ∂criticalLadderModel.law, ω ∈ criticalLadderModel.survival := by
  apply BranchingProcess.ae_survival_of_strictMono_bijOn criticalLadderModel (fun ω _ => ω)
    criticalLadderSampleLaw_map_fst criticalLadderModel_survival_filler_invariant
  filter_upwards [ae_finiteCriticalLadder, ae_hasSuccessiveStrictRecords] with ω hfin hrec
  obtain ⟨τ, hτ, _hzero, _hstep, hmem⟩ := hrec
  refine ⟨?_, τ, hτ, hmem⟩
  simpa only [criticalLadderModel_tree] using criticalLadderAddress_bijOn ω hfin
/-! ## Narrow-consumer tests -/
/-- Private scaffold for J3's established tilt-one line; integration keeps the J3 owner. -/
private def addressedCriticalStoppedLine (s : ℝ) (ω : ReproductionField) : Set Address :=
  criticalStoppedLine (s / criticalBinaryTilt) ω
/-- J2's stopped-line count at `s / criticalBinaryTilt`; an infinite line has value `⊤`. -/
private def addressedCriticalStoppedLineCount (s : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  criticalStoppedLineCount (s / criticalBinaryTilt) ω
open scoped Classical in
/-- Private J3-equivalent exponential sum. A nonsummable real `tsum` has the zero default. -/
private def addressedCriticalStoppedLineExpSum (s : ℝ) (ω : ReproductionField) : ℝ :=
  ∑' u : Address, (addressedCriticalStoppedLine s ω).indicator (fun u =>
    Real.exp (criticalBinaryTilt * position 0 ω u + s)) u
open scoped Classical in
/-- Private J3-equivalent remainder sum. A nonsummable real `tsum` has the zero default. -/
private def addressedCriticalStoppedLineRemainder (s : ℝ) (ω : ReproductionField) : ℝ :=
  ∑' u : Address, (addressedCriticalStoppedLine s ω).indicator (fun u =>
    -(criticalBinaryTilt * position 0 ω u + s) *
      Real.exp (criticalBinaryTilt * position 0 ω u + s)) u
/-- Finite local litters and a finite target line permit unique-parent count regrouping. -/
private theorem addressedCritical_count_regrouping (s : ℝ) (ω : ReproductionField) (hs : 0 ≤ s)
    (hlocal : FiniteCriticalLadder ω) (hfinite : (addressedCriticalStoppedLine s ω).Finite) :
    criticalLadderModel.characteristicSum criticalAddressedCountCharacteristic
        s (auxiliaryLadderSection ω) =
      (addressedCriticalStoppedLineCount s ω).toReal := by
  exact BranchingProcess.ladderModel_count_regroup (auxiliaryLadderSection ω) s hs
    (BranchingProcess.rawLadderTree_localFinite ω _ rfl (fun _ => rfl) hlocal) hfinite
/-- Exponential regrouping requires both finite local litters and a finite target line. -/
private theorem addressedCritical_exponential_regrouping (s : ℝ) (ω : ReproductionField)
    (hs : 0 ≤ s) (hlocal : FiniteCriticalLadder ω)
    (hfinite : (addressedCriticalStoppedLine s ω).Finite) :
    criticalLadderModel.characteristicSum criticalAddressedExponentialCharacteristic
        s (auxiliaryLadderSection ω) =
      addressedCriticalStoppedLineExpSum s ω := by
  exact BranchingProcess.ladderModel_exponential_regroup (auxiliaryLadderSection ω) s hs
    (BranchingProcess.rawLadderTree_localFinite ω _ rfl (fun _ => rfl) hlocal) hfinite
/-- Remainder regrouping requires both finite local litters and a finite target line. -/
private theorem addressedCritical_remainder_regrouping (s : ℝ) (ω : ReproductionField)
    (hs : 0 ≤ s) (hlocal : FiniteCriticalLadder ω)
    (hfinite : (addressedCriticalStoppedLine s ω).Finite) :
    criticalLadderModel.characteristicSum criticalAddressedRemainderCharacteristic
        s (auxiliaryLadderSection ω) =
      addressedCriticalStoppedLineRemainder s ω := by
  exact BranchingProcess.ladderModel_remainder_regroup (auxiliaryLadderSection ω) s hs
    (BranchingProcess.rawLadderTree_localFinite ω _ rfl (fun _ => rfl) hlocal) hfinite
/-- J2 finiteness and `L=Z+1` give a common real-line finite positive denominator event. -/
private theorem ae_addressedCriticalStoppedLine_finite_pos :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ s : ℝ, 0 ≤ s →
      (addressedCriticalStoppedLine s ω).Finite ∧
        0 < addressedCriticalStoppedLineCount s ω := by
  filter_upwards [ae_criticalStoppedLine_finite,
    BranchingProcess.ae_criticalStoppedLineCount_pos] with ω hfinite hcount
  exact fun s _ => ⟨hfinite _, hcount _⟩
/-- The count integral is `E[exp(rho U)] - 1 = 1 + sqrt 2`. -/
theorem addressedCritical_count_discountedExpectation_eq :
    criticalLadderModel.discountedExpectation criticalAddressedCountCharacteristic =
      1 + Real.sqrt 2 := by
  exact BranchingProcess.ladderModel_discounted_count criticalLadderModel_hasReproductionIntensity
/-- The count characteristic's discounted expectation is positive. -/
theorem addressedCritical_count_discountedExpectation_pos :
    0 < criticalLadderModel.discountedExpectation criticalAddressedCountCharacteristic := by
  rw [addressedCritical_count_discountedExpectation_eq]
  positivity
/-- The exponential discounted expectation is `sqrt 2 / 2`, as in J3's checked numerator. -/
theorem addressedCritical_exponential_discountedExpectation_eq :
    criticalLadderModel.discountedExpectation criticalAddressedExponentialCharacteristic =
      Real.sqrt 2 / 2 := by
  exact BranchingProcess.ladderModel_discounted_exponential criticalLadderModel_hasReproductionIntensity
/-- The remainder discounted expectation is `1 / 2`, as in J3's checked numerator. -/
theorem addressedCritical_remainder_discountedExpectation_eq :
    criticalLadderModel.discountedExpectation criticalAddressedRemainderCharacteristic =
      1 / 2 := by
  exact BranchingProcess.ladderModel_discounted_remainder criticalLadderModel_hasReproductionIntensity
/-- The unscaled exponential/count ratio under the original field law. -/
private theorem ae_addressedCritical_exponential_ratio :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun s : ℝ => addressedCriticalStoppedLineExpSum s ω /
        (addressedCriticalStoppedLineCount s ω).toReal) atTop
        (𝓝 ((Real.sqrt 2 - 1) / Real.sqrt 2)) := by
  let _ := isProbabilityMeasure_criticalLadderModel_law
  refine BranchingProcess.ae_regrouped_ratio_of_regular _ _ (fun ω _ => ω) criticalLadderModel rfl
    criticalLadderModel_hasReproductionIntensity criticalLadderModel_positiveBirths
    criticalLadderModel_nonLattice criticalLadderModel_malthusianOne
    criticalLadderModel_finiteExpectedLitter criticalLadderModel_positiveFiniteDiscountedMeanAge
    _ _ criticalLadderModel_regularCharacteristic_exponential
    criticalLadderModel_regularCharacteristic_count
    iIndepFun_criticalLadderModel_count_exponential
    addressedCritical_count_discountedExpectation_pos
    ae_criticalLadder_survival ?_
    (fun s ω f => criticalLadderModel_exponentialSum_filler_invariant ω f _ s)
    (fun s ω f => criticalLadderModel_countSum_filler_invariant ω f _ s) ?_
  · rw [addressedCritical_exponential_discountedExpectation_eq,
      addressedCritical_count_discountedExpectation_eq, BranchingProcess.exponential_ratio_constant]
  · filter_upwards [ae_finiteCriticalLadder, ae_addressedCriticalStoppedLine_finite_pos]
      with ω hloc hline
    exact fun s hs => ⟨addressedCritical_exponential_regrouping s ω hs hloc (hline s hs).1,
      addressedCritical_count_regrouping s ω hs hloc (hline s hs).1⟩
/-- Public form of `ae_addressedCritical_exponential_ratio`, using only the existing public
stopped-line vocabulary. The direct real `tsum` retains its zero default when nonsummable. -/
theorem ae_addressedCritical_exponential_ratio_bridge :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun s : ℝ =>
        (∑' u : Address, (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator (fun u =>
          Real.exp (criticalBinaryTilt * position 0 ω u + s)) u) /
          (criticalStoppedLineCount (s / criticalBinaryTilt) ω).toReal) atTop
        (𝓝 ((Real.sqrt 2 - 1) / Real.sqrt 2)) := by
  exact ae_addressedCritical_exponential_ratio
/-- The unscaled remainder/count ratio under the original field law. -/
private theorem ae_addressedCritical_remainder_ratio :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun s : ℝ => addressedCriticalStoppedLineRemainder s ω /
        (addressedCriticalStoppedLineCount s ω).toReal) atTop
        (𝓝 ((Real.sqrt 2 - 1) / 2)) := by
  let _ := isProbabilityMeasure_criticalLadderModel_law
  refine BranchingProcess.ae_regrouped_ratio_of_regular _ _ (fun ω _ => ω) criticalLadderModel rfl
    criticalLadderModel_hasReproductionIntensity criticalLadderModel_positiveBirths
    criticalLadderModel_nonLattice criticalLadderModel_malthusianOne
    criticalLadderModel_finiteExpectedLitter criticalLadderModel_positiveFiniteDiscountedMeanAge
    _ _ criticalLadderModel_regularCharacteristic_remainder
    criticalLadderModel_regularCharacteristic_count
    iIndepFun_criticalLadderModel_count_remainder addressedCritical_count_discountedExpectation_pos
    ae_criticalLadder_survival ?_
    (fun s ω f => criticalLadderModel_remainderSum_filler_invariant ω f _ s)
    (fun s ω f => criticalLadderModel_countSum_filler_invariant ω f _ s) ?_
  · rw [addressedCritical_remainder_discountedExpectation_eq,
      addressedCritical_count_discountedExpectation_eq, BranchingProcess.remainder_ratio_constant]
  · filter_upwards [ae_finiteCriticalLadder, ae_addressedCriticalStoppedLine_finite_pos]
      with ω hloc hline
    exact fun s hs => ⟨addressedCritical_remainder_regrouping s ω hs hloc (hline s hs).1,
      addressedCritical_count_regrouping s ω hs hloc (hline s hs).1⟩
/-- Public form of `ae_addressedCritical_remainder_ratio`, again without private scaffolding or
any public alias of a J3-owned name. -/
theorem ae_addressedCritical_remainder_ratio_bridge :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun s : ℝ =>
        (∑' u : Address, (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator (fun u =>
          -(criticalBinaryTilt * position 0 ω u + s) *
            Real.exp (criticalBinaryTilt * position 0 ω u + s)) u) /
          (criticalStoppedLineCount (s / criticalBinaryTilt) ω).toReal) atTop
        (𝓝 ((Real.sqrt 2 - 1) / 2)) := by
  exact ae_addressedCritical_remainder_ratio
/-- One full-measure original-field event contains finite local litters, survival, simultaneous
finite births, finite positive lines, all three regroupings and both ratio limits. It is obtained
from the sample-level event by pushing forward through `Prod.fst` and using the four pointwise
filler-invariance lemmas above, with survival following from births. -/
private theorem ae_addressedCritical_joint_acceptance :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      FiniteCriticalLadder ω ∧
      auxiliaryLadderSection ω ∈ criticalLadderModel.survival ∧
      (∀ t : ℝ, criticalLadderModel.totalBirths t (auxiliaryLadderSection ω) ≠ ⊤) ∧
      (∀ s : ℝ, 0 ≤ s → (addressedCriticalStoppedLine s ω).Finite ∧
        0 < addressedCriticalStoppedLineCount s ω) ∧
      (∀ s : ℝ, 0 ≤ s →
        criticalLadderModel.characteristicSum criticalAddressedCountCharacteristic
            s (auxiliaryLadderSection ω) =
          (addressedCriticalStoppedLineCount s ω).toReal) ∧
      (∀ s : ℝ, 0 ≤ s →
        criticalLadderModel.characteristicSum criticalAddressedExponentialCharacteristic
            s (auxiliaryLadderSection ω) =
          addressedCriticalStoppedLineExpSum s ω) ∧
      (∀ s : ℝ, 0 ≤ s →
        criticalLadderModel.characteristicSum criticalAddressedRemainderCharacteristic
            s (auxiliaryLadderSection ω) =
          addressedCriticalStoppedLineRemainder s ω) ∧
      Tendsto (fun s : ℝ => addressedCriticalStoppedLineExpSum s ω /
          (addressedCriticalStoppedLineCount s ω).toReal) atTop
        (𝓝 ((Real.sqrt 2 - 1) / Real.sqrt 2)) ∧
      Tendsto (fun s : ℝ => addressedCriticalStoppedLineRemainder s ω /
          (addressedCriticalStoppedLineCount s ω).toReal) atTop
        (𝓝 ((Real.sqrt 2 - 1) / 2)) := by
  have hsample : ∀ᵐ p ∂criticalLadderModel.law,
      p ∈ criticalLadderModel.survival ∧ ∀ t, criticalLadderModel.totalBirths t p ≠ ⊤ :=
    ae_criticalLadder_survival.and ae_criticalLadder_finite_births
  have hsection := BranchingProcess.ae_product_section (fieldLaw sharedShiftCriticalBinaryLaw)
    (Measure.infinitePi fun _ : Address => fieldLaw sharedShiftCriticalBinaryLaw)
    (fun ω _ => ω) (fun ω f h => ⟨(criticalLadderModel_survival_filler_invariant ω f _).mp h.1,
      fun t => by rw [← criticalLadderModel_totalBirths_filler_invariant ω f _ t]; exact h.2 t⟩)
    hsample
  filter_upwards [ae_finiteCriticalLadder, hsection, ae_addressedCriticalStoppedLine_finite_pos,
    ae_addressedCritical_exponential_ratio, ae_addressedCritical_remainder_ratio]
    with ω hloc hfinite hline hexp hrem
  exact ⟨hloc, hfinite.1, hfinite.2, hline,
    fun s hs => addressedCritical_count_regrouping s ω hs hloc (hline s hs).1,
    fun s hs => addressedCritical_exponential_regrouping s ω hs hloc (hline s hs).1,
    fun s hs => addressedCritical_remainder_regrouping s ω hs hloc (hline s hs).1, hexp, hrem⟩
open scoped Classical in
/-- Public form of `ae_addressedCritical_joint_acceptance`. The local `let` abbreviations inline
the private ladder generation and section; every name in the exported elaborated type is public. -/
theorem ae_addressedCritical_joint_acceptance_bridge :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      let child : Address → Address → Prop := fun u v =>
        u <+: v ∧ u.length < v.length ∧ Present (tree ω) v ∧
          (∀ k, u.length ≤ k → k < v.length →
            position 0 ω u ≤ position 0 ω (v.take k)) ∧
          position 0 ω v < position 0 ω u
      let generation : ℕ → Set Address := fun n => Nat.rec {[]}
        (fun _ previous => {v | ∃ u ∈ previous, child u v}) n
      let finiteLocal : Prop :=
        ∀ u ∈ ⋃ n : ℕ, generation n, {v : Address | child u v}.Finite
      let sample : CriticalLadderSample := (ω, fun _ => ω)
      finiteLocal ∧
      sample ∈ criticalLadderModel.survival ∧
      (∀ t : ℝ, criticalLadderModel.totalBirths t sample ≠ ⊤) ∧
      (∀ s : ℝ, 0 ≤ s → (criticalStoppedLine (s / criticalBinaryTilt) ω).Finite ∧
        0 < criticalStoppedLineCount (s / criticalBinaryTilt) ω) ∧
      (∀ s : ℝ, 0 ≤ s →
        criticalLadderModel.characteristicSum criticalAddressedCountCharacteristic s sample =
          (criticalStoppedLineCount (s / criticalBinaryTilt) ω).toReal) ∧
      (∀ s : ℝ, 0 ≤ s →
        criticalLadderModel.characteristicSum criticalAddressedExponentialCharacteristic
            s sample =
          ∑' u : Address, (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator (fun u =>
            Real.exp (criticalBinaryTilt * position 0 ω u + s)) u) ∧
      (∀ s : ℝ, 0 ≤ s →
        criticalLadderModel.characteristicSum criticalAddressedRemainderCharacteristic
            s sample =
          ∑' u : Address, (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator (fun u =>
            -(criticalBinaryTilt * position 0 ω u + s) *
              Real.exp (criticalBinaryTilt * position 0 ω u + s)) u) ∧
      Tendsto (fun s : ℝ =>
        (∑' u : Address, (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator (fun u =>
          Real.exp (criticalBinaryTilt * position 0 ω u + s)) u) /
          (criticalStoppedLineCount (s / criticalBinaryTilt) ω).toReal) atTop
        (𝓝 ((Real.sqrt 2 - 1) / Real.sqrt 2)) ∧
      Tendsto (fun s : ℝ =>
        (∑' u : Address, (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator (fun u =>
          -(criticalBinaryTilt * position 0 ω u + s) *
            Real.exp (criticalBinaryTilt * position 0 ω u + s)) u) /
          (criticalStoppedLineCount (s / criticalBinaryTilt) ω).toReal) atTop
        (𝓝 ((Real.sqrt 2 - 1) / 2)) := by
  filter_upwards [ae_addressedCritical_joint_acceptance, BranchingProcess.ae_ladderChildren_finite] with
    ω h hfinite
  exact ⟨fun u _ => hfinite u, h.2⟩
/-- Direct numerical comparison: no inverse-tilt or derivative-factor rescaling occurs. -/
private theorem addressedCritical_exponential_tilt_check :
    (Real.sqrt 2 - 1) / Real.sqrt 2 = criticalBinaryTilt / Real.sqrt 2 := by
  rw [criticalBinaryTilt_eq]
/-- Direct numerical comparison for the remainder ratio. -/
private theorem addressedCritical_remainder_tilt_check :
    (Real.sqrt 2 - 1) / 2 = criticalBinaryTilt / 2 := by
  rw [criticalBinaryTilt_eq]
end AddressedNermanRatio
end BGW.BranchingRandomWalk
