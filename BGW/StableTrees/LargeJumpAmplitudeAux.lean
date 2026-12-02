/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.JumpStopping
public import BGW.Skorokhod.DLocBasic
public import BGW.Probability.NNReal
import Mathlib.Data.NNRat.Encodable
import Mathlib.Data.Rat.Encodable

/-! Private signed-jump detection helpers for `BGW.StableTrees.LargeJumpAmplitude`. -/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory Function
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.Probability

namespace BGW.StableTrees
namespace LargeJumpAmplitude

/-- The value of a path at `t` minus its left limit at `t`. -/
noncomputable def signedJumpSize (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  x t - Function.leftLim x t

/-- The strict signed-cutoff infimum after `q`: the first time `s > q` whose signed jump is
strictly greater than `ε`. It is `⊤` when the candidate set is empty. For a càdlàg path with
positive cutoff, every finite answer is attained. -/
private noncomputable def signedFirstJumpTime (q : ℝ≥0) (ε : ℝ) (x : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ⨅ s ∈ {s : ℝ≥0 | q < s ∧ ε < signedJumpSize x s}, (s : ℝ≥0∞)

private lemma signedFirstJumpTime_le_of_mem {x : ℝ≥0 → ℝ} {q s : ℝ≥0} {ε : ℝ}
    (hs : q < s ∧ ε < signedJumpSize x s) : signedFirstJumpTime q ε x ≤ (s : ℝ≥0∞) :=
  iInf_le_of_le s (iInf_le_of_le hs le_rfl)

private lemma not_tendsto_zero_of_abs_lower {u : ℕ → ℝ} {δ : ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hδ : 0 < δ) (hl : ∀ n, δ ≤ |u n|) : False := by
  have h0 : Tendsto (fun n ↦ |u n|) atTop (𝓝 0) := by simpa using hu.abs
  have hev : ∀ᶠ n in atTop, |u n| < δ := (tendsto_order.1 h0).2 δ hδ
  obtain ⟨n, hn⟩ := hev.exists
  exact (not_lt_of_ge (hl n)) hn


private theorem signedFirstJumpTime_lt_iff {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (q : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) (t : ℝ≥0) :
    signedFirstJumpTime q (ε : ℝ) x < (t : ℝ≥0∞) ↔
      ∃ ε' : ℚ, ε < ε' ∧ ∀ n : ℕ, ∃ a b : ℚ≥0,
        q < a ∧ a < b ∧ (b : ℝ≥0) < t ∧ ((b : ℝ) - a < 1 / (n + 1)) ∧
          (ε' : ℝ) ≤ x (b : ℝ≥0) - x (a : ℝ≥0) := by
  classical
  constructor
  · intro h
    rw [signedFirstJumpTime, iInf_lt_iff] at h
    obtain ⟨s, h⟩ := h
    rw [iInf_lt_iff] at h
    obtain ⟨hs, hst⟩ := h
    have hst' : s < t := by exact_mod_cast hst
    obtain ⟨ε', hεε', hε'J⟩ := exists_rat_btwn hs.2
    refine ⟨ε', by exact_mod_cast hεε', fun n ↦ ?_⟩
    let η := (signedJumpSize x s - (ε' : ℝ)) / 3
    let δ := (1 : ℝ) / (n + 1) / 2
    have hη : 0 < η := by dsimp [η]; positivity
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hevL : ∀ᶠ r in 𝓝[<] s,
        dist (x r) (leftLim x s) < η ∧ dist r s < δ :=
      (Metric.tendsto_nhds.1 (hx.tendsto_nhdsLT_leftLim s) η hη).and
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hδ))
    have hevR : ∀ᶠ r in 𝓝[>] s, dist (x r) (x s) < η ∧ dist r s < δ :=
      (Metric.tendsto_nhds.1 (hx.isRightContinuous s).tendsto η hη).and
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hδ))
    obtain ⟨u, hus, hu⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs.1).1 hevL
    obtain ⟨v, hsv, hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hevR
    obtain ⟨a, hmaxa, has⟩ := exists_nnrat_btwn (max_lt hs.1 hus)
    obtain ⟨b, hsb, hbmin⟩ := exists_nnrat_btwn (lt_min hsv hst')
    have hqua : q < (a : ℝ≥0) := (le_max_left _ _).trans_lt hmaxa
    have hua : u < (a : ℝ≥0) := (le_max_right _ _).trans_lt hmaxa
    have hab : (a : ℝ≥0) < (b : ℝ≥0) := has.trans hsb
    have hbt : (b : ℝ≥0) < t := hbmin.trans_le (min_le_right _ _)
    have haL := (hu ⟨hua, has⟩).1
    have hbR := (hv ⟨hsb, hbmin.trans_le (min_le_left _ _)⟩).1
    have haT := (hu ⟨hua, has⟩).2
    have hbT := (hv ⟨hsb, hbmin.trans_le (min_le_left _ _)⟩).2
    rw [NNReal.dist_eq, abs_of_neg (sub_neg.2
      (show ((a : ℝ≥0) : ℝ) < (s : ℝ) by exact_mod_cast has))] at haT
    rw [NNReal.dist_eq, abs_of_pos (sub_pos.2
      (show (s : ℝ) < ((b : ℝ≥0) : ℝ) by exact_mod_cast hsb))] at hbT
    have hwidth : ((b : ℝ≥0) : ℝ) - ((a : ℝ≥0) : ℝ) < 1 / (n + 1) := by
      dsimp [δ] at haT hbT
      linarith
    have hjump : (ε' : ℝ) ≤ x (b : ℝ≥0) - x (a : ℝ≥0) := by
      rw [Real.dist_eq] at haL hbR
      rw [abs_sub_comm (x (b : ℝ≥0)) (x s)] at hbR
      have haL' := (abs_lt.mp haL).2
      have hbR' := (abs_lt.mp hbR).2
      dsimp [η] at haL hbR haL' hbR'
      dsimp [signedJumpSize] at haL hbR haL' hbR' hε'J
      linarith
    exact ⟨a, b, by exact_mod_cast hqua, by exact_mod_cast hab, hbt, hwidth, hjump⟩
  · rintro ⟨ε', hεε', h⟩
    choose a b hqa hab hbt hwidth hdiff using h
    let A : ℕ → ℝ≥0 := fun n ↦ a n
    let B : ℕ → ℝ≥0 := fun n ↦ b n
    have hQA (n : ℕ) : q < A n := by
      change q < (a n : ℝ≥0)
      exact_mod_cast hqa n
    have hAB (n : ℕ) : A n < B n := by
      change (a n : ℝ≥0) < (b n : ℝ≥0)
      exact_mod_cast hab n
    have hBT (n : ℕ) : B n < t := hbt n
    have hwidth' (n : ℕ) : ((B n : ℝ) - (A n : ℝ)) < 1 / (n + 1) := by
      exact_mod_cast hwidth n
    have hdiff' (n : ℕ) : (ε' : ℝ) ≤ x (B n) - x (A n) := hdiff n
    have hε'0 : (0 : ℝ) < (ε' : ℝ) := by
      have : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      have : (0 : ℝ) < (ε' : ℝ) := this.trans (by exact_mod_cast hεε')
      exact this
    have hgap : Tendsto (fun n ↦ (B n : ℝ) - (A n : ℝ)) atTop (𝓝 0) := by
      apply squeeze_zero (fun n ↦ sub_nonneg.2 (by exact_mod_cast (hAB n).le))
        (fun n ↦ (hwidth' n).le)
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨⟨c, d⟩, -, φ, hφ, hlim⟩ :=
      (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
        (x := fun n ↦ (A n, B n)) (fun n ↦
          ⟨⟨bot_le, (hAB n).trans (hBT n) |>.le⟩, ⟨bot_le, (hBT n).le⟩⟩)
    rw [nhds_prod_eq] at hlim
    have hA : Tendsto (A ∘ φ) atTop (𝓝 c) := hlim.fst
    have hB : Tendsto (B ∘ φ) atTop (𝓝 d) := hlim.snd
    have hAR : Tendsto (fun n ↦ ((A (φ n) : ℝ≥0) : ℝ)) atTop (𝓝 (c : ℝ)) := by
      simpa [Function.comp_def] using (NNReal.tendsto_coe.2 hA)
    have hBR : Tendsto (fun n ↦ ((B (φ n) : ℝ≥0) : ℝ)) atTop (𝓝 (d : ℝ)) := by
      simpa [Function.comp_def] using (NNReal.tendsto_coe.2 hB)
    have hgapφ := hgap.comp hφ.tendsto_atTop
    have hcd : d = c := by
      have hz : (d : ℝ) - (c : ℝ) = 0 := tendsto_nhds_unique (hBR.sub hAR) hgapφ
      exact_mod_cast sub_eq_zero.1 hz
    subst d
    have hqc : q ≤ c := ge_of_tendsto' hA (fun n ↦ (hQA (φ n)).le)
    have hct : c ≤ t := le_of_tendsto' hB (fun n ↦ (hBT (φ n)).le)
    have hqclt : q < c := by
      apply lt_of_le_of_ne hqc
      intro hEq
      have hcq : c = q := hEq.symm
      have hA' : Tendsto (A ∘ φ) atTop (𝓝[>] c) :=
        tendsto_nhdsWithin_iff.2 ⟨hA, Eventually.of_forall (fun n ↦ hcq ▸ hQA (φ n))⟩
      have hB' : Tendsto (B ∘ φ) atTop (𝓝[>] c) :=
        tendsto_nhdsWithin_iff.2 ⟨hB, Eventually.of_forall (fun n ↦
          hcq ▸ ((hQA (φ n)).trans (hAB (φ n))))⟩
      have hz := ((hx.isRightContinuous c).tendsto.comp hB').sub
        ((hx.isRightContinuous c).tendsto.comp hA')
      exact not_tendsto_zero_of_abs_lower (by simpa using hz) hε'0
        (fun n ↦ (hdiff' (φ n)).trans (le_abs_self _))
    have hcltt : c < t := by
      apply lt_of_le_of_ne hct
      intro hEq
      have hct' : c = t := hEq
      have hBc (n : ℕ) : B (φ n) < c := hct'.symm ▸ hBT (φ n)
      have hA' : Tendsto (A ∘ φ) atTop (𝓝[<] c) :=
        tendsto_nhdsWithin_iff.2 ⟨hA, Eventually.of_forall
          (fun n ↦ (hAB (φ n)).trans (hBc n))⟩
      have hB' : Tendsto (B ∘ φ) atTop (𝓝[<] c) :=
        tendsto_nhdsWithin_iff.2 ⟨hB, Eventually.of_forall hBc⟩
      have hz := ((hx.tendsto_nhdsLT_leftLim c).comp hB').sub
        ((hx.tendsto_nhdsLT_leftLim c).comp hA')
      exact not_tendsto_zero_of_abs_lower (by simpa using hz) hε'0
        (fun n ↦ (hdiff' (φ n)).trans (le_abs_self _))
    have hcjump : (ε' : ℝ) ≤ signedJumpSize x c := by
      by_cases hleft : ∀ᶠ n in atTop, B (φ n) ≤ c
      · by_cases hleft' : ∀ᶠ n in atTop, B (φ n) < c
        · have hA' : Tendsto (A ∘ φ) atTop (𝓝[<] c) :=
            tendsto_nhdsWithin_iff.2 ⟨hA, hleft'.mono (fun n hn ↦
              (hAB (φ n)).trans hn)⟩
          have hB' : Tendsto (B ∘ φ) atTop (𝓝[<] c) :=
            tendsto_nhdsWithin_iff.2 ⟨hB, hleft'⟩
          have hz := ((hx.tendsto_nhdsLT_leftLim c).comp hB').sub
            ((hx.tendsto_nhdsLT_leftLim c).comp hA')
          exact (not_tendsto_zero_of_abs_lower (by simpa using hz) hε'0
            (fun n ↦ (hdiff' (φ n)).trans (le_abs_self _))).elim
        · have hfreq : ∃ᶠ n in atTop, B (φ n) = c := by
            by_contra hn
            apply hleft'
            filter_upwards [hleft, not_frequently.1 hn] with n hle hne
            exact lt_of_le_of_ne hle hne
          obtain ⟨ψ, hψ, hψc⟩ := extraction_of_frequently_atTop hfreq
          have hA' : Tendsto (A ∘ φ ∘ ψ) atTop (𝓝[<] c) :=
            tendsto_nhdsWithin_iff.2 ⟨hA.comp hψ.tendsto_atTop,
              Eventually.of_forall (fun n ↦ (hAB (φ (ψ n))).trans_eq (hψc n))⟩
          have hlim := (tendsto_const_nhds (x := x c)).sub
            ((hx.tendsto_nhdsLT_leftLim c).comp hA')
          have hlim' : Tendsto (fun n ↦ x (B (φ (ψ n))) - x (A (φ (ψ n)))) atTop
              (𝓝 (signedJumpSize x c)) := by
            simpa [signedJumpSize, Function.comp_def, hψc] using hlim
          exact ge_of_tendsto' hlim' (fun n ↦ hdiff' (φ (ψ n)))
      · rw [not_eventually] at hleft
        have hfreqB : ∃ᶠ n in atTop, c < B (φ n) := by simpa only [not_le] using hleft
        have hAc : ∀ᶠ n in atTop, A (φ n) < c := by
          by_contra hn
          rw [not_eventually] at hn
          have hfreq : ∃ᶠ n in atTop, c ≤ A (φ n) := by simpa only [not_lt] using hn
          obtain ⟨ψ, hψ, hψc⟩ := extraction_of_frequently_atTop hfreq
          have hcont : ContinuousWithinAt x (Ici c) c :=
            continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous c)
          have hA' : Tendsto (A ∘ φ ∘ ψ) atTop (𝓝[≥] c) :=
            tendsto_nhdsWithin_iff.2 ⟨hA.comp hψ.tendsto_atTop,
              Eventually.of_forall hψc⟩
          have hB' : Tendsto (B ∘ φ ∘ ψ) atTop (𝓝[≥] c) :=
            tendsto_nhdsWithin_iff.2 ⟨hB.comp hψ.tendsto_atTop,
              Eventually.of_forall (fun n ↦ (hψc n).trans (hAB (φ (ψ n))).le)⟩
          have hz := (hcont.tendsto.comp hB').sub (hcont.tendsto.comp hA')
          exact not_tendsto_zero_of_abs_lower (by simpa using hz) hε'0
            (fun n ↦ (hdiff' (φ (ψ n))).trans (le_abs_self _))
        obtain ⟨ψ, hψ, hψAB⟩ := extraction_of_frequently_atTop
          (hfreqB.and_eventually hAc)
        have hψA (n : ℕ) : A (φ (ψ n)) < c := (hψAB n).2
        have hψB (n : ℕ) : c < B (φ (ψ n)) := (hψAB n).1
        have hA' : Tendsto (A ∘ φ ∘ ψ) atTop (𝓝[<] c) :=
          tendsto_nhdsWithin_iff.2 ⟨hA.comp hψ.tendsto_atTop,
            Eventually.of_forall hψA⟩
        have hB' : Tendsto (B ∘ φ ∘ ψ) atTop (𝓝[>] c) :=
          tendsto_nhdsWithin_iff.2 ⟨hB.comp hψ.tendsto_atTop,
            Eventually.of_forall hψB⟩
        have hlim := ((hx.isRightContinuous c).tendsto.comp hB').sub
          ((hx.tendsto_nhdsLT_leftLim c).comp hA')
        have hlim' : Tendsto (fun n ↦ x (B (φ (ψ n))) - x (A (φ (ψ n)))) atTop
            (𝓝 (signedJumpSize x c)) := by
          simpa [signedJumpSize, Function.comp_def] using hlim
        exact ge_of_tendsto' hlim' (fun n ↦ hdiff' (φ (ψ n)))
    apply lt_of_le_of_lt (signedFirstJumpTime_le_of_mem (x := x) (q := q)
      ⟨hqclt, lt_of_lt_of_le (by exact_mod_cast hεε') hcjump⟩)
    exact_mod_cast hcltt


/-- The first signed jump after an extended time. -/
noncomputable def signedNextJumpTime (x : ℝ≥0 → ℝ) (ε : ℝ) (q : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ s ∈ {s : ℝ≥0 | q < (s : ℝ≥0∞) ∧ ε < signedJumpSize x s}, (s : ℝ≥0∞)

/-- Restarting the first-jump construction at a stopping time gives another stopping time. -/
theorem isStoppingTime_signedNextJumpTime {τ : DLoc → ℝ≥0∞}
    (hτ : IsStoppingTime DLoc.filtration τ) {ε : ℝ} (hε : 0 < ε) :
    IsStoppingTime DLoc.filtration (fun f => signedNextJumpTime f.1 ε (τ f)) := by
  classical
  apply MeasureTheory.isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  have htime (f : DLoc) (htop : τ f ≠ ⊤) :
      signedNextJumpTime f.1 ε (τ f) < (t : ℝ≥0∞) ↔
      signedFirstJumpTime (τ f).toNNReal ε f.1 < (t : ℝ≥0∞) := by
    have hq : ((τ f).toNNReal : ℝ≥0∞) = τ f := ENNReal.coe_toNNReal htop
    unfold signedNextJumpTime signedFirstJumpTime
    rw [← hq]
    simp only [ENNReal.coe_lt_coe, ENNReal.toNNReal_coe]
  have hset : {f : DLoc | signedNextJumpTime f.1 ε (τ f) < (t : ℝ≥0∞)} =
      ⋃ ε' : {ε' : ℚ // ε < ε'}, ⋂ n : ℕ, ⋃ a : ℚ≥0, ⋃ b : ℚ≥0,
        {f : DLoc | τ f < (a : ℝ≥0∞) ∧ a < b ∧ (b : ℝ≥0) < t ∧
          ((b : ℝ) - a < 1 / (n + 1)) ∧
          (ε' : ℝ) ≤ f.1 (b : ℝ≥0) - f.1 (a : ℝ≥0)} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    by_cases htop : τ f = ⊤
    · have hnext : signedNextJumpTime f.1 ε ⊤ = ⊤ := by
        simp [signedNextJumpTime]
      rw [htop, hnext]
      simp
    rw [htime f htop, signedFirstJumpTime_lt_iff f.2 (τ f).toNNReal hε t]
    constructor
    · rintro ⟨ε', hεε', h⟩
      refine ⟨⟨ε', hεε'⟩, fun n => ?_⟩
      obtain ⟨a, b, hqa, hab, hbt, hn, hjump⟩ := h n
      have hτa : τ f < (a : ℝ≥0∞) := by
        have hq : ((τ f).toNNReal : ℝ≥0∞) = τ f := ENNReal.coe_toNNReal htop
        rw [← hq]
        exact_mod_cast hqa
      exact ⟨a, b, hτa, hab, hbt, hn, hjump⟩
    · rintro ⟨⟨ε', hεε'⟩, h⟩
      refine ⟨ε', hεε', fun n => ?_⟩
      obtain ⟨a, b, hτa, hab, hbt, hn, hjump⟩ := h n
      have hqa : (τ f).toNNReal < (a : ℝ≥0) := by
        have hq : ((τ f).toNNReal : ℝ≥0∞) = τ f := ENNReal.coe_toNNReal htop
        rw [← hq] at hτa
        exact_mod_cast hτa
      exact ⟨a, b, hqa, hab, hbt, hn, hjump⟩
  change MeasurableSet[DLoc.filtration t]
    {f : DLoc | signedNextJumpTime f.1 ε (τ f) < (t : ℝ≥0∞)}
  rw [hset]
  apply MeasurableSet.iUnion
  intro ε'
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro b
  by_cases hcond : a < b ∧ (b : ℝ≥0) < t ∧ ((b : ℝ) - a < 1 / (n + 1))
  · have hbt : (b : ℝ≥0) ≤ t := hcond.2.1.le
    have hab : (a : ℝ≥0) < (b : ℝ≥0) := by exact_mod_cast hcond.1
    have hat : (a : ℝ≥0) ≤ t := hab.le.trans hbt
    have hmeasτ : MeasurableSet[DLoc.filtration t] {f : DLoc | τ f < (a : ℝ≥0∞)} :=
      DLoc.filtration.mono hat _ (hτ.measurableSet_lt (a : ℝ≥0))
    have hmeaseval (s : ℝ≥0) (hs : s ≤ t) : Measurable[DLoc.filtration t] (DLoc.eval s) :=
      (DLoc.adapted_eval s).mono (DLoc.filtration.mono hs) le_rfl
    have hmeas : MeasurableSet[DLoc.filtration t]
        {f : DLoc | (ε' : ℝ) ≤ f.1 (b : ℝ≥0) - f.1 (a : ℝ≥0)} :=
      measurableSet_le measurable_const ((hmeaseval b hbt).sub (hmeaseval a hat))
    have heq : {f : DLoc | τ f < (a : ℝ≥0∞) ∧ a < b ∧ (b : ℝ≥0) < t ∧
        ((b : ℝ) - a < 1 / (n + 1)) ∧
        (ε' : ℝ) ≤ f.1 (b : ℝ≥0) - f.1 (a : ℝ≥0)} =
        {f : DLoc | τ f < (a : ℝ≥0∞) ∧
          (ε' : ℝ) ≤ f.1 (b : ℝ≥0) - f.1 (a : ℝ≥0)} := by
      ext f
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hτ, -, -, -, hjump⟩
        exact ⟨hτ, hjump⟩
      · rintro ⟨hτ, hjump⟩
        exact ⟨hτ, hcond.1, hcond.2.1, hcond.2.2, hjump⟩
    rw [heq]
    exact hmeasτ.inter hmeas
  · have hempty : {f : DLoc | τ f < (a : ℝ≥0∞) ∧ a < b ∧ (b : ℝ≥0) < t ∧
          ((b : ℝ) - a < 1 / (n + 1)) ∧
          (ε' : ℝ) ≤ f.1 (b : ℝ≥0) - f.1 (a : ℝ≥0)} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hf => hcond ⟨hf.2.1, hf.2.2.1, hf.2.2.2.1⟩
    rw [hempty]
    exact @MeasurableSet.empty DLoc (DLoc.filtration t)


/-- Extending a càdlàg image by right limits does not change its diameter. -/
private theorem diam_image_Ico_eq_diam_rat (f : DLoc) (a b : ℝ≥0) :
    Metric.diam (f.1 '' Set.Ico a b) = Metric.diam (f.1 ''
      ((fun q : ℚ≥0 => (q : ℝ≥0)) '' {q | (q : ℝ≥0) ∈ Set.Ico a b})) := by
  let Q : Set ℝ≥0 := (fun q : ℚ≥0 => (q : ℝ≥0)) '' {q | (q : ℝ≥0) ∈ Set.Ico a b}
  have hsub : Q ⊆ Set.Ico a b := by
    rintro s ⟨q, hq, rfl⟩
    exact hq
  have hpoint {s : ℝ≥0} (hs : s ∈ Set.Ico a b) : f.1 s ∈ closure (f.1 '' Q) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hev : ∀ᶠ r in 𝓝[>] s, dist (f.1 r) (f.1 s) < ε :=
      Metric.tendsto_nhds.1 (f.2.isRightContinuous s).tendsto ε hε
    obtain ⟨v, hsv, hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    obtain ⟨q, hsq, hq⟩ := exists_nnrat_btwn (lt_min hs.2 hsv)
    have hqQ : (q : ℝ≥0) ∈ Q := by
      refine ⟨q, ⟨hs.1.trans hsq.le, hq.trans_le (min_le_left _ _)⟩, rfl⟩
    refine ⟨f.1 (q : ℝ≥0), ⟨q, hqQ, rfl⟩, ?_⟩
    simpa [dist_comm] using hv ⟨hsq, hq.trans_le (min_le_right _ _)⟩
  have hclosure : closure (f.1 '' Set.Ico a b) = closure (f.1 '' Q) := by
    apply Subset.antisymm
    · apply closure_minimal _ isClosed_closure
      rintro y ⟨s, hs, rfl⟩
      exact hpoint hs
    · exact closure_mono (Set.image_mono hsub)
  change (Metric.ediam (f.1 '' Set.Ico a b)).toReal = (Metric.ediam (f.1 '' Q)).toReal
  calc
    _ = (Metric.ediam (closure (f.1 '' Set.Ico a b))).toReal := by rw [Metric.ediam_closure]
    _ = (Metric.ediam (closure (f.1 '' Q))).toReal := by rw [hclosure]
    _ = _ := by rw [Metric.ediam_closure]

private theorem ediam_rat_eq (a b : DLoc → ℝ≥0) (f : DLoc) :
    Metric.ediam (f.1 ''
      ((fun q : ℚ≥0 => (q : ℝ≥0)) '' {q | (q : ℝ≥0) ∈ Set.Ico (a f) (b f)})) =
      ⨆ p : ℚ≥0, ⨆ q : ℚ≥0,
        if (p : ℝ≥0) ∈ Set.Ico (a f) (b f) ∧ (q : ℝ≥0) ∈ Set.Ico (a f) (b f) then
          edist (f.1 (p : ℝ≥0)) (f.1 (q : ℝ≥0)) else 0 := by
  classical
  let I : DLoc → Set ℚ≥0 := fun f => {q | (q : ℝ≥0) ∈ Set.Ico (a f) (b f)}
  let Q : DLoc → Set ℝ≥0 := fun f => (fun q : ℚ≥0 => (q : ℝ≥0)) '' I f
  let E : DLoc → ℚ≥0 → ℚ≥0 → ℝ≥0∞ := fun f p q =>
    if (p : ℝ≥0) ∈ Set.Ico (a f) (b f) ∧ (q : ℝ≥0) ∈ Set.Ico (a f) (b f) then
      edist (f.1 (p : ℝ≥0)) (f.1 (q : ℝ≥0)) else 0
  change Metric.ediam (f.1 '' Q f) = ⨆ p, ⨆ q, E f p q
  apply le_antisymm
  · apply Metric.ediam_le
    rintro x ⟨s, ⟨p, hp, rfl⟩, rfl⟩ y ⟨t, ⟨q, hq, rfl⟩, rfl⟩
    change (p : ℝ≥0) ∈ Set.Ico (a f) (b f) at hp
    change (q : ℝ≥0) ∈ Set.Ico (a f) (b f) at hq
    refine le_iSup_of_le p (le_iSup_of_le q ?_)
    change _ ≤ E f p q
    unfold E
    split_ifs with h
    · exact le_rfl
    · exact (h ⟨hp, hq⟩).elim
  · apply iSup_le
    intro p
    apply iSup_le
    intro q
    unfold E
    split_ifs with h
    · apply Metric.edist_le_ediam_of_mem
      · exact ⟨(p : ℝ≥0), ⟨p, h.1, rfl⟩, rfl⟩
      · exact ⟨(q : ℝ≥0), ⟨q, h.2, rfl⟩, rfl⟩
    · exact bot_le

private theorem measurable_ediam_rat (a b : DLoc → ℝ≥0)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun f => Metric.ediam (f.1 ''
      ((fun q : ℚ≥0 => (q : ℝ≥0)) '' {q | (q : ℝ≥0) ∈ Set.Ico (a f) (b f)}))) := by
  classical
  simp_rw [ediam_rat_eq a b]
  apply Measurable.iSup
  intro p
  apply Measurable.iSup
  intro q
  have hp : MeasurableSet {f : DLoc | (p : ℝ≥0) ∈ Set.Ico (a f) (b f)} :=
    (measurableSet_le ha measurable_const).inter
      (measurableSet_lt measurable_const hb.coe_nnreal_real)
  have hq : MeasurableSet {f : DLoc | (q : ℝ≥0) ∈ Set.Ico (a f) (b f)} :=
    (measurableSet_le ha measurable_const).inter
      (measurableSet_lt measurable_const hb.coe_nnreal_real)
  exact Measurable.ite (hp.inter hq)
    ((DLoc.measurable_eval (p : ℝ≥0)).edist (DLoc.measurable_eval (q : ℝ≥0)))
    measurable_const

/-- Local interval diameter is measurable in the path and its endpoints. -/
theorem measurable_intervalDiam (a b : DLoc → ℝ≥0) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun f => Metric.diam (f.1 '' Set.Ico (a f) (b f))) := by
  have hm := ENNReal.measurable_toReal.comp (measurable_ediam_rat a b ha hb)
  rw [show (fun f => Metric.diam (f.1 '' Set.Ico (a f) (b f))) = (fun f =>
    (Metric.ediam (f.1 '' ((fun q : ℚ≥0 => (q : ℝ≥0)) ''
      {q | (q : ℝ≥0) ∈ Set.Ico (a f) (b f)}))).toReal) from funext fun f =>
        diam_image_Ico_eq_diam_rat f (a f) (b f)]
  exact hm


end LargeJumpAmplitude
end BGW.StableTrees
