/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LargeJumpAmplitudeRestartAux
import BGW.StableTrees.StableStrongMarkov
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exponential integrability from strong Markov restart before a large jump. -/

public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology
open BGW.Skorokhod

namespace BGW.StableTrees.LargeJumpAmplitude

private noncomputable def exit (a : ℝ) (f : DLoc) : ℝ≥0∞ :=
  ⨅ s : ℝ≥0, ⨅ (_ : a < |f.1 s - f.1 0|), (s : ℝ≥0∞)

private lemma isStoppingTime_exit (a : ℝ) : IsStoppingTime DLoc.filtration (exit a) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  have he : {f : DLoc | exit a f < (t : ℝ≥0∞)} =
      ⋃ q : {q : ℚ // 0 ≤ q ∧ (q : ℝ) < t},
        {f : DLoc | a < |f.1 (Real.toNNReal q.1) - f.1 0|} := by
    ext f
    have h := DLoc.strictPassageAbove_lt_iff a
      (⟨fun s => |f.1 s - f.1 0|,
        f.2.continuous_comp ((continuous_id.sub continuous_const).abs)⟩ : DLoc) t
    change exit a f < (t : ℝ≥0∞) ↔ _ at h
    simp only [mem_iUnion, mem_ofPred_eq]
    rw [h]
    exact ⟨fun ⟨q, hq₀, hqt, hv⟩ => ⟨⟨q, hq₀, hqt⟩, hv⟩,
      fun ⟨q, hv⟩ => ⟨q, q.2.1, q.2.2, hv⟩⟩
  change MeasurableSet[DLoc.filtration t] {f : DLoc | exit a f < (t : ℝ≥0∞)}
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  have hq : Real.toNNReal (q.1 : ℝ) ≤ t :=
    Real.toNNReal_le_iff_le_coe.mpr q.2.2.le
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp
      (((DLoc.adapted_eval _).mono (DLoc.filtration.mono hq) le_rfl).sub
        ((DLoc.adapted_eval 0).mono (DLoc.filtration.mono bot_le) le_rfl)))

private lemma abs_le_before_exit {a : ℝ} {f : DLoc} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < exit a f) : |f.1 s - f.1 0| ≤ a :=
  le_of_not_gt fun h => hs.not_ge (iInf_le_of_le s (iInf_le _ h))

private lemma abs_at_exit_le {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (f : DLoc) (hn : ∀ s, Function.leftLim f.1 s ≤ f.1 s) {s : ℝ≥0}
    (hs : exit a f = (s : ℝ≥0∞)) (hj : (s : ℝ≥0∞) < restartTime f u 1) :
    |f.1 s - f.1 0| ≤ a + u := by
  by_cases hs₀ : s = 0
  · subst s
    simpa using add_nonneg ha hu
  have hjump : physicalJumpSize f s ≤ u := by
    apply le_of_not_gt
    intro h
    have hle : restartTime f u 1 ≤ (s : ℝ≥0∞) :=
      iInf_le_of_le s (iInf_le _ ⟨ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs₀), h⟩)
    exact hj.not_ge hle
  have : NeBot (𝓝[<] s) := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr hs₀⟩
  have hlim : |Function.leftLim f.1 s - f.1 0| ≤ a := by
    apply le_of_tendsto ((f.2.tendsto_nhdsLT_leftLim s).sub tendsto_const_nhds).abs
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply abs_le_before_exit
    rwa [hs, ENNReal.coe_lt_coe]
  have hnonneg : 0 ≤ physicalJumpSize f s := sub_nonneg.mpr (hn s)
  calc
    |f.1 s - f.1 0| =
        |physicalJumpSize f s + (Function.leftLim f.1 s - f.1 0)| := by
          rw [physicalJumpSize]
          ring_nf
    _ ≤ |physicalJumpSize f s| + |Function.leftLim f.1 s - f.1 0| := abs_add_le _ _
    _ ≤ a + u := by rw [abs_of_nonneg hnonneg, add_comm a u]; exact add_le_add hjump hlim

private lemma restartAmplitude_zero (f : DLoc) (u : ℝ) :
    restartAmplitude f u 0 = Metric.diam (f.1 '' Ico 0 (restartTime f u 1).toNNReal) := by
  simp only [restartAmplitude, restartTime, ENNReal.toNNReal_zero]

private lemma bounded_Ico (f : DLoc) (a b : ℝ≥0) :
    Bornology.IsBounded (f.1 '' Ico a b) := by
  apply Bornology.IsBounded.subset (BGW.Skorokhod.isBounded_range (DLoc.restrict b f))
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨⟨(s : ℝ), s.2, NNReal.coe_le_coe.mpr hs.2.le⟩, rfl⟩

private lemma exit_before_jump_tail {a u : ℝ} (f : DLoc)
    (hJ : restartTime f u 1 < ⊤) (he : exit a f < restartTime f u 1) :
    a < restartAmplitude f u 0 := by
  let b := (restartTime f u 1).toNNReal
  rw [← ENNReal.coe_toNNReal hJ.ne] at he
  obtain ⟨s, hs, hsb⟩ : ∃ s : ℝ≥0, a < |f.1 s - f.1 0| ∧ s < b := by
    simpa only [exit, iInf_lt_iff, ENNReal.coe_lt_coe, exists_prop] using he
  rw [restartAmplitude_zero]
  exact hs.trans_le <| by
    rw [← Real.dist_eq]
    exact Metric.dist_le_diam_of_mem (bounded_Ico f 0 b) ⟨s, ⟨bot_le, hsb⟩, rfl⟩
      ⟨0, ⟨le_rfl, (bot_le : 0 ≤ s).trans_lt hsb⟩, rfl⟩

private lemma amplitude_le_without_exit {a u : ℝ} (ha : 0 ≤ a) (f : DLoc)
    (hJ : restartTime f u 1 < ⊤) (he : restartTime f u 1 ≤ exit a f) :
    restartAmplitude f u 0 ≤ 2 * a := by
  rw [restartAmplitude_zero]
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hbefore (r : ℝ≥0) (hr : r < (restartTime f u 1).toNNReal) :
      dist (f.1 r) (f.1 0) ≤ a := by
    rw [Real.dist_eq]
    apply abs_le_before_exit
    have hr' := ENNReal.coe_lt_coe.mpr hr
    rw [ENNReal.coe_toNNReal hJ.ne] at hr'
    exact hr'.trans_le he
  calc
    _ ≤ dist (f.1 s) (f.1 0) + dist (f.1 t) (f.1 0) := dist_triangle_right _ _ _
    _ ≤ _ := by linarith [hbefore s hs.2, hbefore t ht.2]

private lemma amplitude_le_after_exit {a u : ℝ} (ha : 0 ≤ a) (hu : 0 < u) (f : DLoc)
    (hn : ∀ s, Function.leftLim f.1 s ≤ f.1 s) (hJ : restartTime f u 1 < ⊤)
    (he : exit a f < restartTime f u 1) :
    restartAmplitude f u 0 ≤ 2 * a + u +
      restartAmplitude (DLoc.shiftAt (exit a) f) u 0 := by
  let s := (exit a f).toNNReal
  let b := (restartTime f u 1).toNNReal
  let g := DLoc.shiftAt (exit a) f
  have hs : exit a f = (s : ℝ≥0∞) := (ENNReal.coe_toNNReal (he.trans hJ).ne).symm
  have hb : restartTime f u 1 = (b : ℝ≥0∞) := (ENNReal.coe_toNNReal hJ.ne).symm
  have hsb : s < b := by
    rw [hs, hb, ENNReal.coe_lt_coe] at he
    exact he
  have hat := restartNextTime_attained hu f 0 hJ.ne
  have hnext : restartNextTime f u (s : ℝ≥0∞) = restartTime f u 1 := by
    apply le_antisymm
    · rw [hb]
      exact iInf_le_of_le b (iInf_le_of_le
        ⟨ENNReal.coe_lt_coe.mpr hsb, hat.2⟩ le_rfl)
    · apply le_iInf fun t => le_iInf fun ht => ?_
      exact iInf_le_of_le t (iInf_le_of_le
        ⟨(bot_le : (0 : ℝ≥0∞) ≤ (s : ℝ≥0∞)).trans_lt ht.1, ht.2⟩ le_rfl)
  have hJ' : restartTime g u 1 = ((b - s : ℝ≥0) : ℝ≥0∞) := by
    change restartNextTime (DLoc.shift s f) u 0 = _
    rw [restartNextTime_shift hu f s (hnext.trans_ne hJ.ne), hnext]
  have hbound : dist (f.1 s) (f.1 0) ≤ a + u := by
    rw [Real.dist_eq]
    exact abs_at_exit_le ha hu.le f hn hs (hs ▸ he)
  have hearly (t : ℝ≥0) (ht : t < s) : dist (f.1 t) (f.1 0) ≤ a := by
    rw [Real.dist_eq]
    exact abs_le_before_exit (hs ▸ ENNReal.coe_lt_coe.mpr ht)
  have hlate (t v : ℝ≥0) (ht : t ∈ Ico s b) (hv : v ∈ Ico s b) :
      dist (f.1 t) (f.1 v) ≤ restartAmplitude g u 0 := by
    have hm (w : ℝ≥0) (hw : w ∈ Ico s b) : w - s ∈ Ico 0 (b - s) :=
      ⟨bot_le, tsub_lt_tsub_right_of_le hw.1 hw.2⟩
    have hval (w : ℝ≥0) (hw : w ∈ Ico s b) : g.1 (w - s) = f.1 w - f.1 s := by
      change f.1 (s + (w - s)) - f.1 s = _
      rw [add_tsub_cancel_of_le hw.1]
    rw [restartAmplitude_zero, hJ', ENNReal.toNNReal_coe]
    have hd := Metric.dist_le_diam_of_mem (bounded_Ico g 0 (b - s))
      ⟨t - s, hm t ht, rfl⟩ ⟨v - s, hm v hv, rfl⟩
    rwa [hval t ht, hval v hv, Real.dist_eq, sub_sub_sub_cancel_right, ← Real.dist_eq] at hd
  have hcross (t v : ℝ≥0) (ht : t < s) (hv : v ∈ Ico s b) :
      dist (f.1 t) (f.1 v) ≤ 2 * a + u + restartAmplitude g u 0 := by
    calc
      _ ≤ dist (f.1 t) (f.1 0) + dist (f.1 0) (f.1 v) := dist_triangle _ _ _
      _ ≤ dist (f.1 t) (f.1 0) +
          (dist (f.1 s) (f.1 0) + dist (f.1 s) (f.1 v)) := by
        rw [dist_comm (f.1 s) (f.1 0)]
        exact add_le_add_right (dist_triangle (f.1 0) (f.1 s) (f.1 v)) _
      _ ≤ _ := by linarith [hearly t ht, hbound, hlate s v ⟨le_rfl, hsb⟩ hv]
  have hnonneg : 0 ≤ restartAmplitude g u 0 := Metric.diam_nonneg
  rw [restartAmplitude_zero]
  change Metric.diam (f.1 '' Ico 0 b) ≤ _
  apply Metric.diam_le_of_forall_dist_le (by linarith [hu.le])
  rintro _ ⟨t, ht, rfl⟩ _ ⟨v, hv, rfl⟩
  rcases lt_or_ge t s with hts | hst <;> rcases lt_or_ge v s with hvs | hsv
  · linarith [dist_triangle_right (f.1 t) (f.1 v) (f.1 0), hearly t hts, hearly v hvs, hu.le]
  · exact hcross t v hts ⟨hsv, hv.2⟩
  · rw [dist_comm]
    exact hcross v t hvs ⟨hst, ht.2⟩
  · linarith [hlate t v ⟨hst, ht.2⟩ ⟨hsv, hv.2⟩, hu.le]

private lemma exists_small_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    ∃ n : ℕ, P {f | (n : ℝ) < X f} < 1 := by
  by_contra! h
  have hzero (n : ℕ) : P ({f | (n : ℝ) < X f}ᶜ) = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_lt measurable_const hX)).2
      (le_antisymm prob_le_one (h n))
  have hall : (⋃ n : ℕ, {f | (n : ℝ) < X f}ᶜ) = univ := by
    refine eq_univ_of_forall fun f => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (X f)
    exact mem_iUnion.mpr ⟨n, not_lt_of_ge hn.le⟩
  simpa [hall] using (measure_iUnion_null hzero)

private lemma geometric_tail {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u) :
    ∃ D : ℝ, 0 < D ∧ ∃ p : ℝ≥0∞, p < 1 ∧ ∀ n : ℕ,
      (stableLocalLaw θ : Measure DLoc) {f | (n : ℝ) * D < restartAmplitude f u 0} ≤ p ^ n := by
  let P : Measure DLoc := stableLocalLaw θ
  let X : DLoc → ℝ := fun f => restartAmplitude f u 0
  have hX : Measurable X := measurable_restartAmplitude hu 0
  obtain ⟨k, hk⟩ := exists_small_tail P hX
  let a : ℝ := k
  let D := 2 * a + u
  let E : Set DLoc := {f | exit a f < restartTime f u 1}
  have hτ := isStoppingTime_exit a
  have hJ := isStoppingTime_restartTime hu 1
  have hE : MeasurableSet[hτ.measurableSpace] E := by
    have heq : E = {f | restartTime f u 1 ≤ exit a f}ᶜ := by
      ext f
      change exit a f < restartTime f u 1 ↔ ¬restartTime f u 1 ≤ exit a f
      exact not_le.symm
    rw [heq]
    exact (hJ.measurableSet_stopping_time_le hτ).compl
  have hfin := ae_restartTime_lt_top hθ hu 1
  have hle : P E ≤ P {f | a < X f} := by
    apply measure_mono_ae
    filter_upwards [hfin] with f hf
    exact exit_before_jump_tail f hf
  have hp : P E < 1 := hle.trans_lt hk
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, P E, hp, ?_⟩
  intro n
  induction n with
  | zero => simpa using (prob_le_one (μ := P))
  | succ n ih =>
    let B : Set DLoc := {f | (n : ℝ) * D < X f}
    have hsub : ∀ᵐ f ∂P, f ∈ {f | ((n + 1 : ℕ) : ℝ) * D < X f} →
        f ∈ E ∩ DLoc.shiftAt (exit a) ⁻¹' B := by
      filter_upwards [hfin, ae_leftLim_le_stableLocalLaw ⟨hθ.1, hθ.2.le⟩] with f hf hn
      intro ht
      change ((n + 1 : ℕ) : ℝ) * D < X f at ht
      rw [Nat.cast_succ, add_mul, one_mul] at ht
      have hnonneg : 0 ≤ (n : ℝ) * D := by positivity
      have he : exit a f < restartTime f u 1 := by
        by_contra! hj
        have hb := amplitude_le_without_exit ha f hf hj
        change X f ≤ 2 * a at hb
        dsimp [D] at ht
        linarith
      refine ⟨he, ?_⟩
      have hbound := amplitude_le_after_exit ha hu f hn hf he
      change X f ≤ D + X (DLoc.shiftAt (exit a) f) at hbound
      change (n : ℝ) * D < X (DLoc.shiftAt (exit a) f)
      linarith
    calc
      _ ≤ P (E ∩ DLoc.shiftAt (exit a) ⁻¹' B) := measure_mono_ae hsub
      _ = P E * P B := measure_inter_preimage_shiftAt ⟨hθ.1, hθ.2.le⟩ hτ hE
        (fun f hf => (show exit a f < restartTime f u 1 from hf).trans_le le_top)
        (measurableSet_lt measurable_const hX)
      _ ≤ (P E) ^ (n + 1) := by rw [pow_succ']; gcongr

private lemma integrable_exp_of_geometric_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {D : ℝ} (hD : 0 < D) {p : ℝ≥0∞} (hp : p < 1)
    (htail : ∀ n : ℕ, P {f | (n : ℝ) * D < X f} ≤ p ^ n) :
    ∃ lam : ℝ, 0 < lam ∧ Integrable (fun f => Real.exp (lam * X f)) P := by
  obtain ⟨q, hpq, hq⟩ := exists_between hp
  have hq₀ : 0 < q.toReal := ENNReal.toReal_pos (zero_le.trans_lt hpq).ne'
    (hq.trans ENNReal.one_lt_top).ne
  have hq₁ : q.toReal < 1 := by simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hq
  let lam := -Real.log q.toReal / D
  have hlam : 0 < lam := div_pos (neg_pos.mpr (Real.log_neg hq₀ hq₁)) hD
  let c := ENNReal.ofReal (Real.exp (lam * D))
  have hc : c = q⁻¹ := by
    dsimp only [c, lam]
    rw [div_mul_cancel₀ _ hD.ne', Real.exp_neg, Real.exp_log hq₀,
      ENNReal.ofReal_inv_of_pos hq₀, ENNReal.ofReal_toReal (hq.trans ENNReal.one_lt_top).ne]
  have hcp : c * p < 1 := by
    rw [hc, mul_comm, ← div_eq_mul_inv]
    exact (ENNReal.div_lt_iff (Or.inl (zero_le.trans_lt hpq).ne')
      (Or.inl (hq.trans ENNReal.one_lt_top).ne)).2
      (by simpa using hpq)
  let S (n : ℕ) : Set Ω := {f | X f ≤ ((n + 1 : ℕ) : ℝ) * D ∧
    (n = 0 ∨ (n : ℝ) * D < X f)}
  have hS : ∀ n : ℕ, P (S n) ≤ p ^ n := by
    intro n
    cases n with
    | zero => simpa only [pow_zero] using prob_le_one
    | succ n =>
      have hs : S (n + 1) ⊆ {f | ((n + 1 : ℕ) : ℝ) * D < X f} := by
        intro f hf
        exact hf.2.resolve_left (Nat.succ_ne_zero n)
      exact (measure_mono hs).trans (htail (n + 1))
  have hcover : (⋃ n, S n) = univ := by
    refine eq_univ_of_forall fun f => ?_
    have hex : ∃ n : ℕ, X f ≤ ((n + 1 : ℕ) : ℝ) * D := by
      obtain ⟨n, hn⟩ := exists_nat_gt (X f / D)
      exact ⟨n, (div_le_iff₀ hD).1 (by push_cast; linarith)⟩
    refine mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    by_cases hzero : Nat.find hex = 0
    · exact Or.inl hzero
    · right
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      rw [hn]
      exact lt_of_not_ge (Nat.find_min hex (by omega : n < Nat.find hex))
  refine ⟨lam, hlam, ((measurable_const.mul hX).exp).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  calc
    _ = ∫⁻ f in ⋃ n, S n, ENNReal.ofReal (Real.exp (lam * X f)) ∂P := by
      rw [hcover, Measure.restrict_univ]
    _ ≤ ∑' n, ∫⁻ f in S n, ENNReal.ofReal (Real.exp (lam * X f)) ∂P :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' n, c * (c * p) ^ n := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hs : MeasurableSet (S n) :=
        (measurableSet_le hX measurable_const).inter
          ((MeasurableSet.const _).union (measurableSet_lt measurable_const hX))
      have hbound : ∀ᵐ f ∂P.restrict (S n),
          ENNReal.ofReal (Real.exp (lam * X f)) ≤ c ^ (n + 1) := by
        rw [ae_restrict_iff' hs]
        apply ae_of_all _
        intro f hf
        have he : c ^ (n + 1) = ENNReal.ofReal (Real.exp (lam * (((n + 1 : ℕ) : ℝ) * D))) := by
          dsimp only [c]
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
          exact congrArg (ENNReal.ofReal ∘ Real.exp) (by ring)
        rw [he]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hf.1 hlam.le))
      calc
        _ ≤ ∫⁻ _ in S n, c ^ (n + 1) ∂P := lintegral_mono_ae hbound
        _ = c ^ (n + 1) * P (S n) := setLIntegral_const _ _
        _ ≤ c * (c * p) ^ n := by
          rw [mul_pow, pow_succ', mul_assoc]
          gcongr
          exact hS n
    _ < ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_geometric_lt_top.mpr hcp)

/-- The restarted initial block has an exponential moment at each positive cutoff. -/
theorem exists_restartAmplitude_expMoment {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u) :
    ∃ lam : ℝ, 0 < lam ∧
      Integrable (fun f => Real.exp (lam * restartAmplitude f u 0))
        (stableLocalLaw θ : Measure DLoc) := by
  obtain ⟨D, hD, p, hp, htail⟩ := geometric_tail hθ hu
  exact integrable_exp_of_geometric_tail _ (measurable_restartAmplitude hu 0) hD hp htail

end BGW.StableTrees.LargeJumpAmplitude
