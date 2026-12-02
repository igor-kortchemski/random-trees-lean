/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.ParameterTwoAuxBranches
import BGW.Looptrees.ParameterTwoAuxBridge
import BGW.StableTrees.HeightContinuityTail
import BGW.StableTrees.StableJumpCompensationAux
public import BGW.StableTrees.HeightBridgesCompact
public import BGW.StableTrees.LadderJumpEstimate
import BGW.Probability.IndependentPartialSums
import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Probability.Moments.Variance
import all BGW.Looptrees.ParameterTwoRecordPrefixAuxLevy
import all BGW.Looptrees.ParameterTwoRecordPrefixAuxSummability
import BGW.Looptrees.ParameterTwoRecordPrefixAuxMoments
import BGW.Looptrees.ParameterTwoRecordPrefixAuxWeighted
import BGW.Looptrees.ParameterTwoRecordPrefixAuxSplit
import all BGW.Looptrees.ParameterTwoRecordPrefixAuxSimple
import all BGW.Looptrees.ParameterTwoRecordPrefixAuxIntegrals
import all BGW.Looptrees.ParameterTwoRecordPrefixAuxLimit
import all BGW.Looptrees.ParameterTwoRecordPrefixAuxReverse

/-!
# Record-prefix scores before the Brownian limit

This prerequisite controls the full centered score of every chronological record prefix of the
unconditioned stable process, proves deterministic-label-window moment bounds, and transfers the
all-prefix estimate to the normalized excursion for the remaining ancestral-line input.
The Poisson intensity and weighted law of large numbers follow
[CurienKortchemski2014], arXiv:1304.1044, lines 520 and 860--866.
-/

public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open BGW.Skorokhod BGW.StableTrees

namespace BGW.Looptrees.LooptreeBrownianLimit

/-- Centered score of a record mark `(x,r)`, without clamping its coordinates. -/
@[expose] noncomputable def centeredRecordMark (x r : ℝ) : ℝ :=
  x * (min r (1 - r) - r / 2)

/-- Auxiliary mark restriction to amplitudes `(δ,b]` and split ratios in `[0,1]`. -/
private noncomputable def truncatedRecordMark (δ b : ℝ) (p : ℝ≥0 × (ℝ × ℝ)) : ℝ :=
  (Ioc δ b ×ˢ Icc 0 1).indicator (fun q => centeredRecordMark q.1 q.2) p.2

/-- Auxiliary signed real integral, with the documented `toReal` fallback. -/
private noncomputable def integratedRecordMarks (δ b : ℝ)
    (μ : Measure (ℝ≥0 × (ℝ × ℝ))) : ℝ :=
  (∫⁻ p, ENNReal.ofReal (truncatedRecordMark δ b p) ∂μ).toReal -
    (∫⁻ p, ENNReal.ofReal (-truncatedRecordMark δ b p) ∂μ).toReal

private theorem measurable_truncatedRecordMark (δ b : ℝ) :
    Measurable (truncatedRecordMark δ b) := by
  have hm : Measurable (fun q : ℝ × ℝ => centeredRecordMark q.1 q.2) := by
    unfold centeredRecordMark
    fun_prop
  exact (hm.indicator (measurableSet_Ioc.prod measurableSet_Icc)).comp measurable_snd

private theorem measurable_integratedRecordMarks (δ b : ℝ) :
    Measurable (integratedRecordMarks δ b) :=
  (Measure.measurable_lintegral (measurable_truncatedRecordMark δ b).ennreal_ofReal)
    |>.ennreal_toReal.sub (Measure.measurable_lintegral
      (measurable_truncatedRecordMark δ b).neg.ennreal_ofReal).ennreal_toReal

private theorem integratedRecordMarks_eq_integral {δ b : ℝ}
    {μ : Measure (ℝ≥0 × (ℝ × ℝ))} (hint : Integrable (truncatedRecordMark δ b) μ) :
    integratedRecordMarks δ b μ = ∫ p, truncatedRecordMark δ b p ∂μ :=
  (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint).symm

section

/-- Two nonzero marks with opposite centered scores and distinct deterministic labels. -/
private noncomputable def twoMarkMeasure : Measure (ℝ≥0 × (ℝ × ℝ)) :=
  (Measure.dirac ((⟨1 / 4, by norm_num⟩ : ℝ≥0), ((2 : ℝ), (1 / 4 : ℝ))) :
      Measure (ℝ≥0 × (ℝ × ℝ))) +
    (Measure.dirac ((⟨3 / 4, by norm_num⟩ : ℝ≥0), ((2 : ℝ), (3 / 4 : ℝ))) :
      Measure (ℝ≥0 × (ℝ × ℝ)))

/-- Full-window cancellation, genuine label restriction, and the empty-cutoff zero value. -/
example :
    integratedRecordMarks (1 / 8) 3
        (BGW.Probability.windowRestrict 0 1 twoMarkMeasure) = 0 ∧
      integratedRecordMarks (1 / 8) 3
        (BGW.Probability.windowRestrict 0 (1 / 2) twoMarkMeasure) = 1 / 4 ∧
      integratedRecordMarks 3 3
        (BGW.Probability.windowRestrict 0 1 twoMarkMeasure) = 0 := by
  classical
  have h14pos : (0 : ℝ≥0) < ⟨1 / 4, by norm_num⟩ := by
    exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 4)
  have h14le : (⟨1 / 4, by norm_num⟩ : ℝ≥0) ≤ 1 := by
    exact_mod_cast (by norm_num : (1 : ℝ) / 4 ≤ 1)
  have h14le' : (⟨1 / 4, by norm_num⟩ : ℝ≥0) ≤ 1 / 2 := by
    exact_mod_cast (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)
  have h34pos : (0 : ℝ≥0) < ⟨3 / 4, by norm_num⟩ := by
    exact_mod_cast (by norm_num : (0 : ℝ) < 3 / 4)
  have h34le : (⟨3 / 4, by norm_num⟩ : ℝ≥0) ≤ 1 := by
    exact_mod_cast (by norm_num : (3 : ℝ) / 4 ≤ 1)
  have h14 : (⟨1 / 4, by norm_num⟩ : ℝ≥0) ∈ Ioc 0 1 := ⟨h14pos, h14le⟩
  have h14' : (⟨1 / 4, by norm_num⟩ : ℝ≥0) ∈ Ioc 0 (1 / 2) := ⟨h14pos, h14le'⟩
  have h34 : (⟨3 / 4, by norm_num⟩ : ℝ≥0) ∈ Ioc 0 1 := ⟨h34pos, h34le⟩
  have h34' : (⟨3 / 4, by norm_num⟩ : ℝ≥0) ∉ Ioc 0 (1 / 2) := by
    intro h
    have hle : (3 : ℝ) / 4 ≤ 1 / 2 := by exact_mod_cast h.2
    norm_num at hle
  norm_num [integratedRecordMarks, truncatedRecordMark, centeredRecordMark, twoMarkMeasure,
    BGW.Probability.windowRestrict, setLIntegral_dirac, lintegral_dirac]
  split_ifs <;> try contradiction
  simp only [ENNReal.ofReal_of_nonpos (by norm_num : (-(1 / 4 : ℝ)) ≤ 0),
    zero_add, add_zero, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  norm_num

end

/-- Centered score in the deterministic label window `(s,t]`, restricted to marks in
`(δ,b] × [0,1]`. It is zero for an empty label window or when `b ≤ δ`; on arbitrary inputs, each
signed lintegral uses the `ENNReal.toReal ⊤ = 0` fallback. The moment hypotheses below give
almost-sure absolute integrability, and for `1 < θ < 2` the point-process law almost surely excludes
label-zero atoms. -/
@[expose] noncomputable def recordWindowScore (θ : ℝ) (s t : ℝ≥0)
    (δ b : ℝ) (f : DLoc) : ℝ :=
  let μ := BGW.Probability.windowRestrict s t (supremumJumpPointMeasure θ f)
  (∫⁻ p, ENNReal.ofReal ((Ioc δ b ×ˢ Icc 0 1).indicator
    (fun q => centeredRecordMark q.1 q.2) p.2) ∂μ).toReal -
    (∫⁻ p, ENNReal.ofReal (-(Ioc δ b ×ˢ Icc 0 1).indicator
      (fun q => centeredRecordMark q.1 q.2) p.2) ∂μ).toReal

private theorem recordWindowScore_eq_integrated (θ : ℝ) (s t : ℝ≥0)
    (δ b : ℝ) (f : DLoc) :
    recordWindowScore θ s t δ b f = integratedRecordMarks δ b
      (BGW.Probability.windowRestrict s t (supremumJumpPointMeasure θ f)) := rfl

private theorem abs_centeredRecordMark_le {f : DLoc} {s : ℝ≥0}
    (hs : s ∈ recordJumpSet f) :
    |centeredRecordMark (supremumJumpMark f s).1 (supremumJumpMark f s).2| ≤
      supremumRecordIncrement f s / 2 := by
  obtain ⟨hd, hdx⟩ := supremumRecordIncrement_pos_le_jump hs
  have hx : 0 < supremumJumpSize f s := hd.trans_le hdx
  rw [supremumJumpMark, ite_eq_left hs]
  dsimp only
  let x := supremumJumpSize f s
  let d := supremumRecordIncrement f s
  let r := d / x
  have hr0 : 0 < r := div_pos hd hx
  have hr1 : r ≤ 1 := (div_le_one hx).mpr hdx
  have hxr : x * r = d := by
    dsimp [r]
    exact mul_div_cancel₀ d hx.ne'
  change |x * (min r (1 - r) - r / 2)| ≤ d / 2
  rw [abs_mul, abs_of_pos hx]
  have hmin0 : 0 ≤ min r (1 - r) := le_min hr0.le (sub_nonneg.mpr hr1)
  have hminr : min r (1 - r) ≤ r := min_le_left _ _
  have habs : |min r (1 - r) - r / 2| ≤ r / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    x * |min r (1 - r) - r / 2| ≤ x * (r / 2) := mul_le_mul_of_nonneg_left habs hx.le
    _ = d / 2 := by rw [← mul_div_assoc, hxr]

/-- The full centered score of the chronological record prefix strictly before `u`, using the
constant terminal-value extension of the path. Cutoff zero gives the empty sum, hence score zero. -/
@[expose] noncomputable def recordPrefixScore (T : ℝ≥0) (f : D (T : ℝ) ℝ) (u : ℝ≥0) : ℝ :=
  ∑' s : {s : recordJumpSet (horizonExtension T f) // (s : ℝ≥0) < u},
    centeredRecordMark
      (supremumJumpMark (horizonExtension T f) s.1).1
      (supremumJumpMark (horizonExtension T f) s.1).2

/-- The chronological record scores are absolutely summable by half-increment domination. -/
theorem summable_recordPrefixMarks (T : ℝ≥0) (f : D (T : ℝ) ℝ) (u : ℝ≥0) :
    Summable (fun s : {s : recordJumpSet (horizonExtension T f) // (s : ℝ≥0) < u} =>
      centeredRecordMark
        (supremumJumpMark (horizonExtension T f) s.1).1
        (supremumJumpMark (horizonExtension T f) s.1).2) ∧
    Summable (fun s : {s : recordJumpSet (horizonExtension T f) // (s : ℝ≥0) < u} =>
      |centeredRecordMark
        (supremumJumpMark (horizonExtension T f) s.1).1
        (supremumJumpMark (horizonExtension T f) s.1).2|) := by
  let F := horizonExtension T f
  have hi : Summable (fun s : {s : recordJumpSet F // (s : ℝ≥0) < u} =>
      supremumRecordIncrement F s.1 / 2) := by
    simpa only [div_eq_mul_inv] using
      (RecordPrefixAux.summable_recordIncrements F u).mul_right (2 : ℝ)⁻¹
  have ha : Summable (fun s : {s : recordJumpSet F // (s : ℝ≥0) < u} =>
      |centeredRecordMark (supremumJumpMark F s.1).1 (supremumJumpMark F s.1).2|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun s => abs_centeredRecordMark_le s.1.2) hi
  exact ⟨ha.of_abs, ha⟩

/-- The empty chronological prefix has zero score. -/
theorem recordPrefixScore_zero (T : ℝ≥0) (f : D (T : ℝ) ℝ) :
    recordPrefixScore T f 0 = 0 := by
  let _ : IsEmpty {s : recordJumpSet (horizonExtension T f) // (s : ℝ≥0) < 0} :=
    ⟨fun s => (not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ s.1)) s.2⟩
  exact tsum_empty

/-- Some actual chronological record prefix before `T` has full centered error at least `ε`. -/
@[expose] noncomputable def recordPrefixErrorEvent (T : ℝ≥0) (ε : ℝ) : Set (D (T : ℝ) ℝ) :=
  {f | ∃ u : ℝ≥0, u ≤ T ∧ ε ≤ |recordPrefixScore T f u|}

/-- Deterministic label restrictions give independent truncated-score increments. -/
theorem iIndepFun_recordWindowScore {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) (δ b : ℝ) :
    iIndepFun (fun i : Fin n => recordWindowScore θ (t i.castSucc) (t i.succ) δ b)
      (stableLocalLaw θ : Measure DLoc) := by
  have hi := ((isTimeSimpleLevy_supremumJumpPointMeasure hθ).indep n t ht).comp
    (fun _ => integratedRecordMarks δ b) (fun _ => measurable_integratedRecordMarks δ b)
  apply hi.congr
  intro i
  exact Filter.Eventually.of_forall (fun f =>
    (recordWindowScore_eq_integrated θ (t i.castSucc) (t i.succ) δ b f).symm)

/-- Measurability needed by the independent-increment maximal-inequality client. -/
theorem measurable_recordWindowScore {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (s t : ℝ≥0) (δ b : ℝ) : Measurable (recordWindowScore θ s t δ b) := by
  have hm := (measurable_integratedRecordMarks δ b).comp
    (BGW.Probability.measurable_windowRestrict
      (isTimeSimpleLevy_supremumJumpPointMeasure hθ).measurable s t)
  have heq : recordWindowScore θ s t δ b = (fun f => integratedRecordMarks δ b
      (BGW.Probability.windowRestrict s t (supremumJumpPointMeasure θ f))) := by
    funext f
    exact recordWindowScore_eq_integrated θ s t δ b f
  rw [heq]
  exact hm

/-- On a window of length `h`, the positive-cutoff score is in `L²`, centered, and has the stable
variance bound needed for the nested-grid maximal inequality. -/
theorem recordWindowScore_moments {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (s h : ℝ≥0) {δ b : ℝ} (hδ : 0 < δ) (hδb : δ ≤ b) :
    MemLp (recordWindowScore θ s (s + h) δ b) 2 (stableLocalLaw θ : Measure DLoc) ∧
      (∫ f, recordWindowScore θ s (s + h) δ b f ∂(stableLocalLaw θ : Measure DLoc)) = 0 ∧
      Var[recordWindowScore θ s (s + h) δ b; (stableLocalLaw θ : Measure DLoc)] ≤
        (h : ℝ) * BGW.Probability.Stable.levyConst θ * b ^ (3 - θ) / (3 - θ) := by
  let G := RecordPrefixAux.recordMarkFunction δ b
  have heq : recordWindowScore θ s (s + h) δ b =
      RecordPrefixAux.simpleWindowScore θ s (s + h) G := by
    funext f
    rfl
  rw [heq]
  have hst : s ≤ s + h := by exact le_add_right le_rfl
  have hm := RecordPrefixAux.simpleWindowScore_limit_moments hθ hst G
    (RecordPrefixAux.measurable_recordMarkFunction δ b) (RecordPrefixAux.recordMarkSet δ b)
    (RecordPrefixAux.measurableSet_recordMarkSet δ b)
    (fun z hz => RecordPrefixAux.recordMarkFunction_zero hz)
    (c := b / 2) (C := BGW.Probability.Stable.levyConst θ * b ^ (3 - θ) / (3 - θ))
    (div_nonneg (hδ.trans_le hδb).le (by norm_num))
    (RecordPrefixAux.norm_recordMarkFunction_le hδ hδb)
    (RecordPrefixAux.ladderMeasure_recordMarkSet_lt_top hθ hδ) 0
    (RecordPrefixAux.integral_recordMarkFunction hθ hδ hδb)
    (RecordPrefixAux.integral_recordMarkFunction_sq_le hθ hδ hδb)
  simpa only [add_tsub_cancel_left, mul_div_assoc, mul_assoc, mul_zero] using hm

/-- The `δ = 0` moment interface, obtained by `L²` approximation and absolute summability. -/
theorem recordWindowScore_moments_zero {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (s h : ℝ≥0) {b : ℝ} (hb : 0 < b) :
    MemLp (recordWindowScore θ s (s + h) 0 b) 2 (stableLocalLaw θ : Measure DLoc) ∧
      (∫ f, recordWindowScore θ s (s + h) 0 b f ∂(stableLocalLaw θ : Measure DLoc)) = 0 ∧
      Var[recordWindowScore θ s (s + h) 0 b; (stableLocalLaw θ : Measure DLoc)] ≤
        (h : ℝ) * BGW.Probability.Stable.levyConst θ * b ^ (3 - θ) / (3 - θ) := by
  let P := (stableLocalLaw θ : Measure DLoc)
  let μ := fun f => BGW.Probability.windowRestrict s (s + h) (supremumJumpPointMeasure θ f)
  let A := fun f => ∫⁻ p, ENNReal.ofReal ‖truncatedRecordMark 0 b p‖ ∂μ f
  let X := fun δ => recordWindowScore θ s (s + h) δ b
  let C := (h : ℝ) * BGW.Probability.Stable.levyConst θ * b ^ (3 - θ) / (3 - θ)
  obtain ⟨d, hda, hd, hdl⟩ := RecordPrefixAux.recordMarkCutoffs b hb
  have hst : s ≤ s + h := le_add_right le_rfl
  obtain ⟨hAfin, hAmem⟩ := RecordPrefixAux.recordMark_absWindow hθ hb hst
  have hparts (f : DLoc) (hf : A f < ⊤) (g : ℝ → ℝ≥0∞) (hg : Measurable g)
      (hg0 : g 0 = 0) (hgabs : ∀ x, g x ≤ ENNReal.ofReal ‖x‖) :
      (∀ n, (∫⁻ p, g (truncatedRecordMark (d n) b p) ∂μ f).toReal ≤ (A f).toReal) ∧
        Tendsto (fun n => (∫⁻ p, g (truncatedRecordMark (d n) b p) ∂μ f).toReal)
          atTop (𝓝 ((∫⁻ p, g (truncatedRecordMark 0 b p) ∂μ f).toReal)) := by
    have hle : (∫⁻ p, g (truncatedRecordMark 0 b p) ∂μ f) ≤ A f :=
      lintegral_mono fun _ => hgabs _
    have ht := RecordPrefixAux.lintegral_recordMarkCutoff hda (fun n => (hd n).1) hdl
      b (μ f) g hg hg0
    refine ⟨fun n => ENNReal.toReal_mono hf.ne ((ge_of_tendsto ht.2 ?_).trans hle),
      (ENNReal.continuousAt_toReal (hle.trans_lt hf).ne).tendsto.comp ht.2⟩
    exact (eventually_ge_atTop n).mono fun _ hm => ht.1 hm
  have hpath : ∀ᵐ f ∂P, (∀ n, ‖X (d n) f‖ ≤ (A f).toReal) ∧
      Tendsto (fun n => X (d n) f) atTop (𝓝 (X 0 f)) := by
    filter_upwards [hAfin] with f hf
    have hp := hparts f hf ENNReal.ofReal measurable_id.ennreal_ofReal (by simp)
      (fun x => ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact le_abs_self x))
    have hn := hparts f hf (fun x => ENNReal.ofReal (-x)) measurable_id.neg.ennreal_ofReal
      (by simp)
      (fun x => ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact neg_le_abs x))
    refine ⟨fun n => ?_, hp.2.sub hn.2⟩
    rw [Real.norm_eq_abs, abs_le]
    let pos := (∫⁻ p, ENNReal.ofReal (truncatedRecordMark (d n) b p) ∂μ f).toReal
    let neg := (∫⁻ p, ENNReal.ofReal (-truncatedRecordMark (d n) b p) ∂μ f).toReal
    change - (A f).toReal ≤ pos - neg ∧ pos - neg ≤ (A f).toReal
    have hp0 : 0 ≤ pos := ENNReal.toReal_nonneg
    have hn0 : 0 ≤ neg := ENNReal.toReal_nonneg
    have hpA : pos ≤ (A f).toReal := hp.1 n
    have hnA : neg ≤ (A f).toReal := hn.1 n
    constructor <;> linarith only [hp0, hn0, hpA, hnA]
  have hdom (n : ℕ) : ∀ᵐ f ∂P, ‖X (d n) f‖ ≤ (A f).toReal :=
    hpath.mono fun _ hf => hf.1 n
  have hX (δ : ℝ) : AEStronglyMeasurable (X δ) P :=
    (measurable_recordWindowScore hθ s (s + h) δ b).aestronglyMeasurable
  have hmean : (∫ f, X 0 f ∂P) = 0 := by
    apply tendsto_nhds_unique
      (tendsto_integral_of_dominated_convergence _ (fun n => hX (d n))
        (hAmem.integrable (by norm_num)) hdom (hpath.mono fun _ hf => hf.2))
    exact tendsto_const_nhds.congr fun n =>
      (recordWindowScore_moments hθ s h (hd n).1 (hd n).2).2.1.symm
  have hdomsq (n : ℕ) : ∀ᵐ f ∂P, ‖X (d n) f ^ 2‖ ≤ (A f).toReal ^ 2 := by
    filter_upwards [hdom n] with f hf
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hf 2
  have hconv : ∀ᵐ f ∂P, Tendsto (fun n => X (d n) f ^ 2) atTop (𝓝 (X 0 f ^ 2)) :=
    hpath.mono fun _ hf => hf.2.pow 2
  have hmem : MemLp (X 0) 2 P := (memLp_two_iff_integrable_sq (hX 0)).2
    ⟨(hX 0).pow 2, hasFiniteIntegral_of_dominated_convergence hAmem.integrable_sq.2 hdomsq hconv⟩
  refine ⟨hmem, hmean, ?_⟩
  change Var[X 0; P] ≤ C
  rw [variance_eq_sub hmem, hmean, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  apply le_of_tendsto
    (tendsto_integral_of_dominated_convergence _ (fun n => (hX (d n)).pow 2)
      hAmem.integrable_sq hdomsq hconv)
  filter_upwards [] with n
  obtain ⟨hm, hmn, hv⟩ := recordWindowScore_moments hθ s h (hd n).1 (hd n).2
  rw [variance_eq_sub hm, hmn, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hv
  exact hv

private theorem iIndepFun_recordWindow_nat {θ b : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (t : ℕ → ℝ≥0) (ht : Monotone t) :
    iIndepFun (fun i : ℕ => recordWindowScore θ (t i) (t (i + 1)) 0 b)
      (stableLocalLaw θ : Measure DLoc) := by
  rw [iIndepFun_iff_finset]
  intro s
  let N := s.sup id + 1
  let e : s → Fin N := fun i => ⟨i.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (Fin.ext_iff.mp h)
  have hi := iIndepFun_recordWindowScore hθ (fun i : Fin (N + 1) => t i)
    (fun _ _ h => ht h) 0 b
  exact hi.precomp (g := e) he

private theorem measure_grid_recordWindow {θ b r : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hb : 0 < b) (hr : 0 < r) {L : ℝ≥0} (t : ℕ → ℝ≥0) (ht : Monotone t)
    (h0 : t 0 = 0) (hL : ∀ i, t i ≤ L) (m : ℕ) :
    (stableLocalLaw θ : Measure DLoc)
        {f | ∃ N ≤ m, r < |recordWindowScore θ 0 (t N) 0 b f|} ≤
      ENNReal.ofReal (4 * ((L : ℝ) *
        (BGW.Probability.Stable.levyConst θ * b ^ (3 - θ) / (3 - θ))) / r ^ 2) := by
  let P := (stableLocalLaw θ : Measure DLoc)
  let X := fun i => recordWindowScore θ (t i) (t (i + 1)) 0 b
  let C := BGW.Probability.Stable.levyConst θ * b ^ (3 - θ) / (3 - θ)
  have hC : 0 ≤ C := div_nonneg
    (mul_nonneg (BGW.Probability.Stable.levyConst_pos hθ.1 hθ.2).le
      (Real.rpow_nonneg hb.le _)) (by linarith [hθ.2])
  have hmom (i : ℕ) :
      MemLp (X i) 2 P ∧ (∫ f, X i f ∂P) = 0 ∧
        Var[X i; P] ≤ ((t (i + 1) - t i : ℝ≥0) : ℝ) * C := by
    have hv := recordWindowScore_moments_zero hθ (t i) (t (i + 1) - t i) hb
    change MemLp (recordWindowScore θ (t i) (t (i + 1)) 0 b) 2 P ∧
      (∫ f, recordWindowScore θ (t i) (t (i + 1)) 0 b f ∂P) = 0 ∧
        Var[recordWindowScore θ (t i) (t (i + 1)) 0 b; P] ≤ _
    simpa only [add_tsub_cancel_of_le (ht (Nat.le_succ i)), C, mul_assoc, mul_div_assoc]
      using hv
  calc
    _ ≤ P {f | ∃ N ∈ Finset.range (m + 1), r < |∑ i ∈ Finset.range N, X i f|} := by
      apply measure_mono_ae
      filter_upwards [(RecordPrefixAux.recordMark_absWindow hθ hb (zero_le : 0 ≤ L)).1]
        with f hf hbad
      have he (i : ℕ) : (∑ j ∈ Finset.range i, X j f) = recordWindowScore θ 0 (t i) 0 b f := by
        induction i with
        | zero =>
          rw [h0]
          simp [recordWindowScore_eq_integrated, integratedRecordMarks,
            BGW.Probability.windowRestrict]
        | succ i ih =>
          rw [Finset.sum_range_succ, ih]
          exact RecordPrefixAux.add_recordWindowScore hf (ht (Nat.le_succ i)) (hL (i + 1))
      obtain ⟨N, hN, hscore⟩ := hbad
      exact ⟨N, Finset.mem_range.2 (Nat.lt_succ_of_le hN), (he N).symm ▸ hscore⟩
    _ ≤ _ := (BGW.Probability.measure_partialSum_maximal_le
      (fun i => (measurable_recordWindowScore hθ (t i) (t (i + 1)) 0 b).stronglyMeasurable)
      (iIndepFun_recordWindow_nat hθ t ht) (fun i => (hmom i).1)
      (fun i => (hmom i).2.1) m hr).trans (by
        apply ENNReal.ofReal_le_ofReal
        apply div_le_div_of_nonneg_right ?_ (sq_nonneg r)
        apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc
          _ ≤ ∑ i ∈ Finset.range (m + 1), ((t (i + 1) - t i : ℝ≥0) : ℝ) * C := by
            apply Finset.sum_le_sum
            intro i _
            have hv := (hmom i).2.2
            rwa [variance_eq_sub (hmom i).1, (hmom i).2.1,
              zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hv
          _ ≤ (L : ℝ) * C := by
            rw [← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_range_tsub ht, h0, tsub_zero]
            exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hL (m + 1))) hC)

private noncomputable def recordGrid (L : ℝ≥0) (n j : ℕ) : ℝ≥0 :=
  min ((j : ℝ≥0) / (2 : ℝ≥0) ^ n) L

private theorem recordGrid_mono (L : ℝ≥0) (n : ℕ) : Monotone (recordGrid L n) := by
  intro i j hij
  exact min_le_min_right _ (div_le_div_of_nonneg_right (Nat.cast_le.2 hij) (by positivity))

private theorem measure_gridUnion_recordWindow {θ b r : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hb : 0 < b) (hr : 0 < r) (L : ℝ≥0) :
    (stableLocalLaw θ : Measure DLoc)
        {f | ∃ n j : ℕ, j ≤ (⌈(L : ℝ) * 2 ^ n⌉₊ + 1) ∧
          r < |recordWindowScore θ 0 (recordGrid L n j) 0 b f|} ≤
      ENNReal.ofReal (4 * ((L : ℝ) *
        (BGW.Probability.Stable.levyConst θ * b ^ (3 - θ) / (3 - θ))) / r ^ 2) := by
  let P := (stableLocalLaw θ : Measure DLoc)
  let E := fun n => {f | ∃ j : ℕ, r < |recordWindowScore θ 0 (recordGrid L n j) 0 b f|}
  have hs (n : ℕ) : E n = {f | ∃ j ≤ (⌈(L : ℝ) * 2 ^ n⌉₊ + 1),
      r < |recordWindowScore θ 0 (recordGrid L n j) 0 b f|} := by
    ext f
    constructor
    · rintro ⟨j, hj⟩
      let m := ⌈(L : ℝ) * 2 ^ n⌉₊ + 1
      by_cases hm : j ≤ m
      · exact ⟨j, hm, hj⟩
      have hcap (k : ℕ) (hk : m ≤ k) : recordGrid L n k = L := by
        apply min_eq_right
        rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
          NNReal.coe_ofNat, le_div_iff₀ (by positivity)]
        exact (Nat.le_ceil _).trans (Nat.cast_le.2 (by dsimp [m] at hk; omega))
      exact ⟨m, le_rfl, by rwa [hcap m le_rfl, ← hcap j (le_of_not_ge hm)]⟩
    · rintro ⟨j, _, hj⟩
      exact ⟨j, hj⟩
  have hmono : Monotone E := monotone_nat_of_le_succ fun n f hf => by
    obtain ⟨j, hj⟩ := hf
    refine ⟨j * 2, ?_⟩
    have he : recordGrid L (n + 1) (j * 2) = recordGrid L n j := by
      simp only [recordGrid, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
      rw [mul_div_mul_right _ _ (by norm_num : (2 : ℝ≥0) ≠ 0)]
    rwa [he]
  have hEq : {f | ∃ n j : ℕ, j ≤ (⌈(L : ℝ) * 2 ^ n⌉₊ + 1) ∧
      r < |recordWindowScore θ 0 (recordGrid L n j) 0 b f|} = ⋃ n, E n := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hs]
  rw [hEq]
  apply le_of_tendsto (tendsto_measure_iUnion_atTop (μ := P) hmono)
  filter_upwards [] with n
  change P (E n) ≤ _
  rw [hs]
  exact measure_grid_recordWindow hθ hb hr (recordGrid L n) (recordGrid_mono L n)
    (by simp [recordGrid]) (fun _ => min_le_right _ _) _

open scoped Classical in
private noncomputable def physicalRecordTerm (u : ℝ≥0) (f : DLoc) (s : ℝ≥0) : ℝ :=
  if s ∈ recordJumpSet f ∧ s < u then
    centeredRecordMark (supremumJumpMark f s).1 (supremumJumpMark f s).2 else 0

private theorem recordPrefixScore_eq_physical (T : ℝ≥0) (f : D (T : ℝ) ℝ) (u : ℝ≥0) :
    recordPrefixScore T f u = ∑' s, physicalRecordTerm u (horizonExtension T f) s := by
  let F := horizonExtension T f
  let S := {s : ℝ≥0 | s ∈ recordJumpSet F ∧ s < u}
  let e : {s : recordJumpSet F // (s : ℝ≥0) < u} ≃ S :=
    ⟨fun s => ⟨s.1, s.1.2, s.2⟩, fun s => ⟨⟨s.1, s.2.1⟩, s.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  unfold recordPrefixScore
  rw [← e.symm.tsum_eq]
  let g (s : ℝ≥0) := centeredRecordMark (supremumJumpMark F s).1 (supremumJumpMark F s).2
  calc
    _ = ∑' s, S.indicator g s := tsum_subtype S g
    _ = _ := by
      apply tsum_congr
      intro s
      by_cases hs : s ∈ S
      · have hh : s ∈ recordJumpSet (horizonExtension T f) ∧ s < u := hs
        rw [Set.indicator_of_mem hs, physicalRecordTerm, ite_eq_left hh]
      · have hh : ¬(s ∈ recordJumpSet (horizonExtension T f) ∧ s < u) := hs
        rw [Set.indicator_of_notMem hs, physicalRecordTerm, ite_eq_right hh]

private theorem recordPrefixScore_restrict_eq_physical (T : ℝ≥0) (f : DLoc)
    {u : ℝ≥0} (hu : u ≤ T) :
    recordPrefixScore T (DLoc.restrict T f) u = ∑' s, physicalRecordTerm u f s := by
  rw [recordPrefixScore_eq_physical]
  apply tsum_congr
  intro s
  let F := horizonExtension T (DLoc.restrict T f)
  have hval (v : ℝ≥0) (hv : v ≤ T) : F.1 v = f.1 v :=
    congrArg (fun d : D (T : ℝ) ℝ => d ⟨v, v.2, hv⟩)
      (restrict_horizonExtension T (DLoc.restrict T f))
  have hsup (v : ℝ≥0) (hv : v ≤ T) : supRunning F v = supRunning f v :=
    iSup_congr fun t : Iic v => hval t (t.2.trans hv)
  by_cases hs : s < u
  · have hsT := hs.le.trans hu
    have hJ : supremumJumpSize F s = supremumJumpSize f s := by
      rw [supremumJumpSize, supremumJumpSize, hval s hsT,
        leftLim_eq_of_prefix F.2 f.2 hsT hval]
    have hD : supremumRecordIncrement F s = supremumRecordIncrement f s := by
      rw [supremumRecordIncrement, supremumRecordIncrement, hsup s hsT,
        leftLim_eq_of_prefix (isCadlag_supRunning F) (isCadlag_supRunning f) hsT hsup]
    have hR : s ∈ recordJumpSet F ↔ s ∈ recordJumpSet f := by
      change 0 < supremumRecordIncrement F s ↔ 0 < supremumRecordIncrement f s
      rw [hD]
    change physicalRecordTerm u F s = physicalRecordTerm u f s
    by_cases hr : s ∈ recordJumpSet F
    · have hr' := hR.1 hr
      rw [physicalRecordTerm, physicalRecordTerm, ite_eq_left ⟨hr, hs⟩,
        ite_eq_left ⟨hr', hs⟩, supremumJumpMark, supremumJumpMark, ite_eq_left hr,
        ite_eq_left hr', hJ, hD]
    · rw [physicalRecordTerm, physicalRecordTerm,
        ite_eq_right (fun h => hr h.1), ite_eq_right (fun h => hr (hR.2 h.1))]
  · simp [physicalRecordTerm, hs]

private theorem recordPrefixScore_left (T : ℝ≥0) (f : D (T : ℝ) ℝ) (u : ℝ≥0) :
    ContinuousWithinAt (recordPrefixScore T f) (Iio u) u := by
  let F := horizonExtension T f
  unfold ContinuousWithinAt
  rw [show recordPrefixScore T f = fun v => ∑' s, physicalRecordTerm v F s from
    funext (recordPrefixScore_eq_physical T f)]
  have hsum : Summable (fun s => ‖physicalRecordTerm u F s‖) := by
    have h := (RecordPrefixAux.summable_supJump F u).mul_right ((2 : ℝ)⁻¹)
    apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro s
    by_cases hs : s ∈ recordJumpSet F ∧ s < u
    · have hs0 : 0 < s := by
        refine pos_iff_ne_zero.mpr ?_
        rintro rfl
        have hr := hs.1
        simp [recordJumpSet, supremumRecordIncrement, leftLim_eq_of_isBot isBot_zero] at hr
      have hw : 0 < s ∧ s ≤ u := ⟨hs0, hs.2.le⟩
      simpa only [physicalRecordTerm, ite_eq_left hs, Real.norm_eq_abs,
        RecordPrefixAux.supJump, ite_eq_left hw, div_eq_mul_inv,
        supremumRecordIncrement] using abs_centeredRecordMark_le hs.1
    · simp only [physicalRecordTerm, ite_eq_right hs, norm_zero]
      have hnonneg : 0 ≤ RecordPrefixAux.supJump F u s := by
        unfold RecordPrefixAux.supJump
        split_ifs
        · exact sub_nonneg.2 ((monotone_supRunning F).leftLim_le le_rfl)
        · exact le_rfl
      exact mul_nonneg hnonneg (by norm_num)
  apply tendsto_tsum_of_dominated_convergence (f := fun v s => physicalRecordTerm v F s) hsum
  · intro s
    apply tendsto_const_nhds.congr'
    by_cases hsu : s < u
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hsu)] with v hv
      by_cases hr : s ∈ recordJumpSet F
      · rw [physicalRecordTerm, physicalRecordTerm, ite_eq_left ⟨hr, hsu⟩, ite_eq_left ⟨hr, hv⟩]
      · simp [physicalRecordTerm, hr]
    · filter_upwards [self_mem_nhdsWithin] with v hv
      have h : ¬s < v := fun h => hsu (h.trans hv)
      simp [physicalRecordTerm, hsu, h]
  · filter_upwards [self_mem_nhdsWithin] with v hv s
    by_cases hs : s ∈ recordJumpSet F ∧ s < v
    · rw [physicalRecordTerm, physicalRecordTerm, ite_eq_left hs,
        ite_eq_left ⟨hs.1, hs.2.trans hv⟩]
    · rw [physicalRecordTerm, ite_eq_right hs, norm_zero]
      exact norm_nonneg _

private theorem measurable_physicalRecordTerm (u : ℝ≥0) :
    Measurable (fun p : DLoc × ℝ≥0 => physicalRecordTerm u p.1 p.2) := by
  have hR : MeasurableSet {p : DLoc × ℝ≥0 | p.2 ∈ recordJumpSet p.1} :=
    measurableSet_lt measurable_const measurable_ladder_increments.2
  have hcut : MeasurableSet {p : DLoc × ℝ≥0 | p.2 ∈ recordJumpSet p.1 ∧ p.2 < u} :=
    hR.inter (measurableSet_lt (f := Prod.snd) measurable_snd (measurable_const (a := u)))
  have heq (p : DLoc × ℝ≥0) (hp : p ∈ {p | p.2 ∈ recordJumpSet p.1 ∧ p.2 < u}) :
      (supremumJumpMark p.1 p.2) =
        (supremumJumpSize p.1 p.2, supremumRecordIncrement p.1 p.2 /
          supremumJumpSize p.1 p.2) := by
    rw [supremumJumpMark, ite_eq_left hp.1]
  have hm : Measurable (fun p : DLoc × ℝ≥0 => centeredRecordMark
      (supremumJumpSize p.1 p.2) (supremumRecordIncrement p.1 p.2 /
        supremumJumpSize p.1 p.2)) := by
    unfold centeredRecordMark
    have hJ := measurable_ladder_increments.1
    have hR' := measurable_ladder_increments.2
    change Measurable fun p : DLoc × ℝ≥0 => supremumJumpSize p.1 p.2 at hJ
    change Measurable fun p : DLoc × ℝ≥0 => supremumRecordIncrement p.1 p.2 at hR'
    fun_prop
  convert hm.indicator hcut using 1
  funext p
  by_cases hp : p.2 ∈ recordJumpSet p.1 ∧ p.2 < u
  · have hp' : p ∈ {p : DLoc × ℝ≥0 | p.2 ∈ recordJumpSet p.1 ∧ p.2 < u} := hp
    rw [physicalRecordTerm, ite_eq_left hp, Set.indicator_of_mem hp', heq p hp]
  · have hp' : p ∉ {p : DLoc × ℝ≥0 | p.2 ∈ recordJumpSet p.1 ∧ p.2 < u} := hp
    rw [physicalRecordTerm, ite_eq_right hp, Set.indicator_of_notMem hp']

private theorem measurable_tsum_physicalRecordTerm (u : ℝ≥0) :
    Measurable fun f => ∑' s, physicalRecordTerm u f s := by
  apply RecordPrefixAux.measurable_tsum_of_support_on_jumps (measurable_physicalRecordTerm u)
  intro f s hs
  have hrec : s ∈ recordJumpSet f := by
    by_contra h
    exact hs (ite_eq_right fun h' => h h'.1)
  have hj := supremumRecordIncrement_pos_le_jump hrec
  have hs0 : 0 < s := by
    refine pos_iff_ne_zero.mpr ?_
    rintro rfl
    simp [recordJumpSet, supremumRecordIncrement, leftLim_eq_of_isBot isBot_zero] at hrec
  exact ⟨hs0, (sub_pos.mp (hj.1.trans_le hj.2)).ne'⟩

private theorem recordGrid_controls_window {θ b r : ℝ} {L v : ℝ≥0} (hv : v ≤ L) {f : DLoc}
    (hf : (∫⁻ p, ENNReal.ofReal ‖truncatedRecordMark 0 b p‖
      ∂(BGW.Probability.windowRestrict 0 L (supremumJumpPointMeasure θ f))) < ⊤)
    (hgrid : ∀ n j : ℕ, j ≤ (⌈(L : ℝ) * 2 ^ n⌉₊ + 1) →
      |recordWindowScore θ 0 (recordGrid L n j) 0 b f| ≤ r) :
    |recordWindowScore θ 0 v 0 b f| ≤ r := by
  let w : Icc (0 : ℝ) (L : ℝ) := ⟨v, v.2, hv⟩
  let j (n : ℕ) := ⌈(2 : ℝ) ^ n * (v : ℝ)⌉₊ + 1
  have hj (n : ℕ) : j n ≤ ⌈(L : ℝ) * 2 ^ n⌉₊ + 1 := by
    apply Nat.succ_le_succ (Nat.ceil_mono _)
    rw [mul_comm (L : ℝ)]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hv) (by positivity)
  have hcast (n : ℕ) :
      (recordGrid L n (j n) : ℝ) = (dyadicRightTime L.2 n w : ℝ) := by
    simp [recordGrid, dyadicRightTime, w, j]
  have hvle (n : ℕ) : v ≤ recordGrid L n (j n) := by
    rw [← NNReal.coe_le_coe, hcast]
    exact le_dyadicRightTime L.2 n w
  have hlim : Tendsto (fun n => recordGrid L n (j n)) atTop (𝓝 v) := by
    apply NNReal.tendsto_coe.mp
    have heq : (fun n => (recordGrid L n (j n) : ℝ)) =
        Subtype.val ∘ (fun n => dyadicRightTime L.2 n w) := funext hcast
    rw [heq]
    exact (continuous_subtype_val.tendsto w).comp (tendsto_dyadicRightTime L.2 w)
  have hl : Tendsto (fun n => recordGrid L n (j n)) atTop (𝓝[Icc v L] v) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n =>
      ⟨hvle n, min_le_right _ _⟩⟩
  exact le_of_tendsto (((RecordPrefixAux.recordWindowScore_right hv hf).tendsto.comp hl).abs)
    (Eventually.of_forall fun n => hgrid n (j n) (hj n))

private theorem abs_recordPrefixScore_le_window {θ b : ℝ} {f : DLoc} {T u v : ℝ≥0}
    (hu : u ≤ T) (hv : v = (supLocalTime θ f u).toNNReal)
    (hclock : Monotone (supLocalTime θ f))
    (hlabels : ∀ s : recordJumpSet f, 0 < (supLocalTime θ f s).toNNReal)
    (hinj : Function.Injective
      (fun s : recordJumpSet f => (supLocalTime θ f s).toNNReal))
    (hjump : maxJump (DLoc.restrict T f) ≤ b)
    (hi : Integrable (truncatedRecordMark 0 b)
      (BGW.Probability.windowRestrict 0 v (supremumJumpPointMeasure θ f))) (hb : 0 < b) :
    |recordPrefixScore T (DLoc.restrict T f) u| ≤ |recordWindowScore θ 0 v 0 b f| + b / 2 := by
  classical
  let l (s : recordJumpSet f) := (supLocalTime θ f s).toNNReal
  let g (s : recordJumpSet f) := centeredRecordMark (supremumJumpMark f s).1
    (supremumJumpMark f s).2
  let A (s : recordJumpSet f) := if l s ∈ Ioc (0 : ℝ≥0) v then
    truncatedRecordMark 0 b (l s, supremumJumpMark f s) else 0
  let B (s : recordJumpSet f) := if (s : ℝ≥0) < u then g s else 0
  have hA : recordWindowScore θ 0 v 0 b f = ∑' s, A s :=
    (RecordPrefixAux.recordWindowScore_tsum v hi).1
  have hAs : Summable (fun s => ‖A s‖) := (RecordPrefixAux.recordWindowScore_tsum v hi).2
  have hB : recordPrefixScore T (DLoc.restrict T f) u = ∑' s, B s := by
    let g' (s : ℝ≥0) := if s < u then
      centeredRecordMark (supremumJumpMark f s).1 (supremumJumpMark f s).2 else 0
    rw [recordPrefixScore_restrict_eq_physical T f hu]
    change _ = ∑' s : recordJumpSet f, g' s
    rw [tsum_subtype]
    apply tsum_congr
    intro s
    by_cases hs : s ∈ recordJumpSet f <;> simp [physicalRecordTerm, g', hs]
  have hG (s : recordJumpSet f) : (supremumJumpMark f s).1 = supremumJumpSize f s ∧
      (supremumJumpMark f s).2 ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨hd, hdx⟩ := supremumRecordIncrement_pos_le_jump s.2
    have hx := hd.trans_le hdx
    simp only [supremumJumpMark, ite_eq_left s.2, mem_Icc, true_and]
    exact ⟨(div_pos hd hx).le, (div_le_one hx).2 hdx⟩
  have hBA (s : recordJumpSet f) (hs : (s : ℝ≥0) < u) : B s = A s := by
    have hsl : l s ≤ v := hv ▸ Real.toNNReal_mono (hclock hs.le)
    have hsT : (s : ℝ≥0) ≤ T := hs.le.trans hu
    let s' : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.1.2, hsT⟩
    have hsize : supremumJumpSize f s ≤ b := by
      calc
        _ = (DLoc.restrict T f) s' - Function.leftLim (DLoc.restrict T f) s' := by
          rw [leftLim_restrict_ladder]
          rfl
        _ ≤ max ((DLoc.restrict T f) s' - Function.leftLim (DLoc.restrict T f) s') 0 :=
          le_max_left _ _
        _ ≤ _ := (le_ciSup (bddAbove_maxJump (DLoc.restrict T f)) s').trans hjump
    have hmem : supremumJumpMark f s ∈ Ioc (0 : ℝ) b ×ˢ Icc 0 1 := by
      refine ⟨?_, (hG s).2⟩
      rw [(hG s).1]
      obtain ⟨h₁, h₂⟩ := supremumRecordIncrement_pos_le_jump s.2
      exact ⟨h₁.trans_le h₂, hsize⟩
    simp only [B, ite_eq_left hs, A, ite_eq_left (show l s ∈ Ioc 0 v from ⟨hlabels s, hsl⟩),
      truncatedRecordMark, Set.indicator_of_mem hmem, g]
  have hBs : Summable B := hAs.of_norm_bounded fun s => by
    by_cases hs : (s : ℝ≥0) < u
    · rw [hBA s hs]
    · simp [B, hs]
  have hsupp (s : recordJumpSet f) (hs : B s - A s ≠ 0) : l s = v := by
    have hsu : u ≤ (s : ℝ≥0) := le_of_not_gt fun h => hs (sub_eq_zero.2 (hBA s h))
    have hl : v ≤ l s := hv ▸ Real.toNNReal_mono (hclock hsu)
    by_contra hne
    have hnot : l s ∉ Ioc (0 : ℝ≥0) v := fun h => hne (h.2.antisymm hl)
    apply hs
    simp only [A, B, ite_eq_right hnot, ite_eq_right hsu.not_gt, sub_zero]
  have hsmall (s : recordJumpSet f) : |B s - A s| ≤ b / 2 := by
    by_cases hs : (s : ℝ≥0) < u
    · rw [hBA s hs, sub_self, abs_zero]
      positivity
    unfold A B
    rw [ite_eq_right hs, zero_sub, abs_neg]
    split_ifs with hl
    · unfold truncatedRecordMark
      by_cases hm : supremumJumpMark f s ∈ Ioc (0 : ℝ) b ×ˢ Icc 0 1
      · rw [Set.indicator_of_mem hm]
        exact (abs_centeredRecordMark_le s.2).trans (div_le_div_of_nonneg_right
          ((supremumRecordIncrement_pos_le_jump s.2).2.trans ((hG s).1 ▸ hm.1.2)) (by norm_num))
      · rw [Set.indicator_of_notMem hm, abs_zero]
        positivity
    · rw [abs_zero]
      positivity
  have hdiff : |(∑' s, B s) - ∑' s, A s| ≤ b / 2 := by
    rw [← hBs.tsum_sub hAs.of_norm]
    by_cases he : ∃ s, B s - A s ≠ 0
    · obtain ⟨s, hs⟩ := he
      rw [tsum_eq_single s]
      · exact hsmall s
      · intro t ht
        by_contra ht'
        exact ht (hinj ((hsupp t ht').trans (hsupp s hs).symm))
    · push Not at he
      simp only [he, tsum_zero, abs_zero]
      positivity
  rw [hB, hA]
  exact sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub _ _).trans hdiff)

private def recordPrefixCover (T : ℝ≥0) (r : ℝ) : Set (D (T : ℝ) ℝ) :=
  {f | ∃ q : ℚ, (q : ℝ).toNNReal ≤ T ∧
    r < |recordPrefixScore T f (q : ℝ).toNNReal|}

private theorem measurableSet_recordPrefixCover (T : ℝ≥0) (r : ℝ) :
    MeasurableSet (recordPrefixCover T r) := by
  have hq (q : ℚ) : Measurable (fun f => recordPrefixScore T f (q : ℝ).toNNReal) := by
    rw [show (fun f => recordPrefixScore T f (q : ℝ).toNNReal) = (fun f =>
        ∑' s, physicalRecordTerm (q : ℝ).toNNReal (horizonExtension T f) s) from
      funext fun f => recordPrefixScore_eq_physical T f _]
    exact (measurable_tsum_physicalRecordTerm _).comp (measurable_horizonExtension T)
  rw [show recordPrefixCover T r = ⋃ q : ℚ, ⋃ (_ : (q : ℝ).toNNReal ≤ T),
      {f | r < |recordPrefixScore T f (q : ℝ).toNNReal|} by
    ext f
    simp [recordPrefixCover]]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const (by simpa only [Real.norm_eq_abs] using (hq q).norm)

private theorem recordPrefixError_subset_cover {T : ℝ≥0} {ε r : ℝ}
    (hr : 0 ≤ r) (hrε : r < ε) :
    recordPrefixErrorEvent T ε ⊆ recordPrefixCover T r := by
  rintro f ⟨u, hu, hscore⟩
  have hu0 : 0 < u := by
    by_contra! h
    have he : u = 0 := h.antisymm zero_le
    rw [he, recordPrefixScore_zero, abs_zero] at hscore
    exact (not_le_of_gt (hr.trans_lt hrε)) hscore
  have he : {v | r < |recordPrefixScore T f v|} ∈ 𝓝[Iio u] u :=
    ((recordPrefixScore_left T f u).tendsto.abs).eventually
      (eventually_gt_nhds (hrε.trans_le hscore))
  obtain ⟨S, hS, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 he
  obtain ⟨d, hd, hdS⟩ := Metric.mem_nhds_iff.1 hS
  obtain ⟨q, hq, hqu⟩ := exists_rat_btwn
    (show max 0 ((u : ℝ) - d) < u from max_lt (by exact_mod_cast hu0) (by linarith))
  have hq0 : 0 ≤ (q : ℝ) := (le_max_left _ _).trans hq.le
  have hqc := Real.coe_toNNReal _ hq0
  have hqu' : (q : ℝ).toNNReal < u := by rwa [← NNReal.coe_lt_coe, hqc]
  refine ⟨q, hqu'.le.trans hu, hsub ⟨hdS ?_, hqu'⟩⟩
  rw [Metric.mem_ball, NNReal.dist_eq, hqc, abs_of_neg (sub_neg.mpr hqu)]
  have hh := (le_max_right (0 : ℝ) ((u : ℝ) - d)).trans_lt hq
  linarith

/-- Every full chronological record prefix before `T` is controlled
simultaneously as `θ ↑ 2`. The upper bound on `T` is used by the reverse-bridge transfer. -/
theorem tendsto_recordPrefixErrorEvent_at_two {T : ℝ≥0} (hT : 0 < T)
    (hT1 : (T : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun θ => (stableProcessLaw θ (T : ℝ) : Measure (D (T : ℝ) ℝ))
      (recordPrefixErrorEvent T ε)) (𝓝[<] 2) (𝓝 0) := by
  let b := ε / 4
  let r := ε / 4
  have hb : 0 < b := by dsimp [b]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  let J : Set (D (T : ℝ) ℝ) := {f | b < maxJump f}
  let Q (θ : ℝ) (L : ℝ≥0) : Set DLoc := {f | (L : ℝ) < supLocalTime θ f T}
  let G (θ : ℝ) (L : ℝ≥0) : Set DLoc :=
    {f | ∃ n j : ℕ, j ≤ ⌈(L : ℝ) * 2 ^ n⌉₊ + 1 ∧
      r < |recordWindowScore θ 0 (recordGrid L n j) 0 b f|}
  have hJ : MeasurableSet J :=
    measurableSet_lt measurable_const lipschitzWith_two_maxJump.continuous.measurable
  have hθevent : ∀ᶠ θ : ℝ in 𝓝[<] 2, 1 < θ ∧ θ < 2 := by
    have hgt : ∀ᶠ θ : ℝ in 𝓝[<] 2, 1 < θ :=
      (eventually_gt_nhds one_lt_two).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hgt] with θ h₂ h₁
    exact ⟨h₁, h₂⟩
  have hlarge : Tendsto (fun θ => (stableProcessLaw θ (T : ℝ) : Measure _) J)
      (𝓝[<] 2) (𝓝 0) := by
    have ht : Tendsto (fun θ : ℝ => b ^ (-θ) / θ) (𝓝[<] 2) (𝓝 (b ^ (-2 : ℝ) / 2)) :=
      ((continuousAt_const.rpow continuousAt_neg (Or.inl hb.ne')).div continuousAt_id
        (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds
    have hf := ((tendsto_levyConst_at_two.mul ht).const_mul (T : ℝ)).neg
    have hF : Tendsto (fun θ : ℝ => ENNReal.ofReal (Real.exp
        (-((T : ℝ) * (BGW.Probability.Stable.levyConst θ * b ^ (-θ) / θ)))))
        (𝓝[<] 2) (𝓝 1) := by
      simpa only [Function.comp_apply, mul_div_assoc, zero_mul, mul_zero, neg_zero,
        Real.exp_zero, ENNReal.ofReal_one] using ENNReal.tendsto_ofReal
          (Real.continuous_exp.continuousAt.tendsto.comp hf)
    have hclip : Tendsto (fun θ : ℝ => min 1 (ENNReal.ofReal (Real.exp
        (-((T : ℝ) * (BGW.Probability.Stable.levyConst θ * b ^ (-θ) / θ))))))
        (𝓝[<] 2) (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ≥0∞))).min hF
    apply ((ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top
      (fun _ => min_le_left _ _)).2 hclip).congr'
    filter_upwards [hθevent] with θ hθ
    have hEq : J = {f : D (T : ℝ) ℝ | maxJump f ≤ b}ᶜ := by
      ext f
      change b < maxJump f ↔ ¬maxJump f ≤ b
      exact not_le.symm
    have hm : MeasurableSet {f : D (T : ℝ) ℝ | maxJump f ≤ b} :=
      measurableSet_le lipschitzWith_two_maxJump.continuous.measurable measurable_const
    have he := stableProcessLaw_maxJump_le hθ (NNReal.coe_pos.2 hT) hb
    have hle : ENNReal.ofReal (Real.exp
        (-((T : ℝ) * (BGW.Probability.Stable.levyConst θ * b ^ (-θ) / θ)))) ≤ 1 := by
      rw [← he]
      exact prob_le_one
    rw [min_eq_right hle, hEq, measure_compl hm (measure_ne_top _ _), measure_univ, he]
  have htail (L : ℝ≥0) : Tendsto (fun θ => ENNReal.ofReal (4 * ((L : ℝ) *
      (BGW.Probability.Stable.levyConst θ * b ^ (3 - θ) / (3 - θ))) / r ^ 2))
      (𝓝[<] 2) (𝓝 0) := by
    have ht : Tendsto (fun θ : ℝ => b ^ (3 - θ) / (3 - θ)) (𝓝[<] 2)
        (𝓝 (b ^ (3 - 2 : ℝ) / (3 - 2))) :=
      ((continuousAt_const.rpow (by fun_prop) (Or.inl hb.ne')).div (by fun_prop)
        (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds
    have hmul := ((tendsto_levyConst_at_two.mul ht).const_mul (L : ℝ)).const_mul (4 : ℝ)
    simpa only [mul_div_assoc, zero_mul, mul_zero, zero_div, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hmul.div_const (r ^ 2))
  have hbound (θ : ℝ) (hθ : 1 < θ ∧ θ < 2) (L : ℝ≥0) :
      (stableProcessLaw θ (T : ℝ) : Measure _) (recordPrefixErrorEvent T ε) ≤
        (stableProcessLaw θ (T : ℝ) : Measure _) J +
          ((stableLocalLaw θ : Measure DLoc) (Q θ L) +
            (stableLocalLaw θ : Measure DLoc) (G θ L)) := by
    let P : Measure DLoc := stableLocalLaw θ
    let R := DLoc.restrict T
    let X : Measure (D (T : ℝ) ℝ) := stableProcessLaw θ (T : ℝ)
    have hmap : P.map R = X := map_restrict_stableLocalLaw ⟨hθ.1, hθ.2.le⟩ hT
    have hm := DLoc.measurable_restrict T
    have hξ := isTimeSimpleLevy_supremumJumpPointMeasure hθ
    calc
      _ ≤ X (recordPrefixCover T (ε / 2)) :=
        measure_mono (recordPrefixError_subset_cover (by positivity) (by linarith))
      _ = P (R ⁻¹' recordPrefixCover T (ε / 2)) := by
        rw [← hmap, Measure.map_apply hm (measurableSet_recordPrefixCover _ _)]
      _ ≤ P ((R ⁻¹' J) ∪ (Q θ L ∪ G θ L)) := by
        apply measure_mono_ae
        filter_upwards [hξ.atZero, hξ.timeSimple,
          ae_supLocalTime_spec ⟨hθ.1, hθ.2.le⟩,
          (RecordPrefixAux.recordMark_absWindow hθ hb (zero_le : 0 ≤ L)).1]
          with f hzero hsimple hclock habs hf
        by_contra! hbad
        have hmax : maxJump (R f) ≤ b := le_of_not_gt fun hh => hbad (Or.inl hh)
        have hL : supLocalTime θ f T ≤ (L : ℝ) := le_of_not_gt fun hh => hbad (Or.inr (Or.inl hh))
        have hgrid (n j : ℕ) (hj : j ≤ ⌈(L : ℝ) * 2 ^ n⌉₊ + 1) :
            |recordWindowScore θ 0 (recordGrid L n j) 0 b f| ≤ r :=
          le_of_not_gt fun hh => hbad (Or.inr (Or.inr ⟨n, j, hj, hh⟩))
        obtain ⟨q, hq, hscore⟩ := hf
        let u := (q : ℝ).toNNReal
        let v := (supLocalTime θ f u).toNNReal
        have hv : v ≤ L := Real.toNNReal_le_iff_le_coe.2 ((hclock.2.1 hq).trans hL)
        obtain ⟨hpos, hinj⟩ := RecordPrefixAux.recordLabel_atoms hzero hsimple
        have hs := abs_recordPrefixScore_le_window hq (show v = _ from rfl) hclock.2.1
          hpos hinj hmax (RecordPrefixAux.integrable_recordMark_window habs hv) hb
        have hgridv := recordGrid_controls_window hv habs hgrid
        change ε / 2 < |recordPrefixScore T (R f) u| at hscore
        dsimp [b, r] at hs hgridv
        linarith only [hs, hgridv, hscore, hε]
      _ ≤ P (R ⁻¹' J) + (P (Q θ L) + P (G θ L)) :=
        (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
      _ = _ := by rw [← Measure.map_apply hm hJ, hmap]
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
  have hexp : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (1 - (n : ℝ)))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    have hlim := Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ (1 : ℝ) hneg)
    simpa only [sub_eq_add_neg, Function.comp_apply, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal hlim
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 hexp _ hη3).exists
  let L : ℝ≥0 := n
  filter_upwards [hθevent, ENNReal.tendsto_nhds_zero.1 hlarge _ hη3,
    ENNReal.tendsto_nhds_zero.1 (htail L) _ hη3] with θ hθ hJθ hGθ
  have hQθ : (stableLocalLaw θ : Measure DLoc) (Q θ L) ≤ η / 3 := by
    have hq := measure_supLocalTime_gt_le_exp ⟨hθ.1, hθ.2.le⟩ T L (q := 1) (by norm_num)
    have hq' : (stableLocalLaw θ : Measure DLoc) (Q θ L) ≤
        ENNReal.ofReal (Real.exp ((T : ℝ) - L)) := by
      simpa only [one_mul, Real.one_rpow, mul_one] using hq
    exact hq'.trans ((ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (by simpa only [L, NNReal.coe_natCast] using sub_le_sub_right hT1.le (n : ℝ)))).trans hn)
  have hGθ' := (measure_gridUnion_recordWindow hθ hb hr L).trans hGθ
  calc
    _ ≤ η / 3 + (η / 3 + η / 3) := (hbound θ hθ L).trans
      (add_le_add hJθ (add_le_add hQθ hGθ'))
    _ = η := by
      rw [← two_mul, ← one_add_mul]
      rw [show (1 + 2 : ℝ≥0∞) = 3 by norm_num]
      exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

/-- The exact remaining ancestral-line estimate used in the ancestral-line argument, with
explicit threshold. -/
theorem tendsto_ancestral_branch_error_at_two (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun θ => ((levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure unitInterval))
      (branchErrorEvent ε)) (𝓝[<] 2) (𝓝 0) := by
  exact RecordPrefixAux.tendsto_branch_of_prefix ε recordPrefixScore
    (fun T f v => recordPrefixScore_eq_physical T f v)
    (fun hT hT1 => tendsto_recordPrefixErrorEvent_at_two hT hT1 hε)

end BGW.Looptrees.LooptreeBrownianLimit

