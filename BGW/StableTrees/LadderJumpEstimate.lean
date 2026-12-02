/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.HeightProcessBasic
public import BGW.StableTrees.SupremumLocalTimeIdentInverse
public import BGW.Skorokhod.PathWindowInf
public import BGW.Probability.PoissonCharacterizationBasic
public import BGW.Probability.Stable.Power
public import BGW.StableTrees.StableJumpCompensation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import BGW.StableTrees.LadderJumpEstimateAux
public import BGW.StableTrees.LadderJumpEstimateRate
import BGW.StableTrees.StableProcessReversal
import BGW.StableTrees.SupremumLadderTransformExact
import BGW.StableTrees.SupremumLocalTimeIdent
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import BGW.Probability.PoissonCharacterizationExpectation

/-!
# Ladder record marks and the small-time split estimate

For `1 < θ < 2`, `levyConst_eq` normalizes the stable Lévy measure by
`levyConst θ = θ (θ - 1) / Γ (2 - θ)`. Record marks are pairs `(x, r)`, where `x` is the
total jump of the path and `r` is the record increment divided by `x`. Their intensity is
`x Π(dx) dr` on `0 ≤ r ≤ 1`, with local-time labels.

A split mark at level `a > 0` satisfies both `a ≤ r x` and `a ≤ (1 - r) x`. Its mass is
`(2 a) ^ (1 - θ) / Γ (2 - θ)` (at `a = 0` the marked intensity of the split set is infinite).
The inverse-ladder-time tail has exponent `1 - 1 / θ`.
Finite descents are encoded by restrictions of local càdlàg paths, so reversal uses the
existing stable finite-path law and does not introduce a two-sided process. Dyadic success
has both weak and strict forms; the strict form is proved using a smaller amplitude exponent.
The record-mark result is [CurienKortchemski2014], Proposition `prop:itomeasure`
(lines 511--531), and the split-descent result is Corollary `cor:technique`
(lines 537--553) of the same article. In the split-descent event, `x_s ≥ a_ε` bounds the record
increment.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
open BGW.Skorokhod
open BGW.Probability (IsTimeSimpleLevy IsFiniteRate markRate)

namespace BGW.StableTrees

/-- Marks whose two pieces are both at least `a`: `r x ≥ a` and `(1-r) x ≥ a`. -/
def ladderSplitSet (a : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.2 * p.1 ∧ a ≤ (1 - p.2) * p.1}

/-- The explicit split mass `(2a) ^ (1-θ) / Γ(2-θ)`. It is meaningful for `a > 0` and
`1 < θ < 2`; outside that range the total real formula may be a junk value. -/
noncomputable def ladderSplitMass (θ a : ℝ) : ℝ :=
  (2 * a) ^ (1 - θ) / Real.Gamma (2 - θ)

/-- Split sets are Borel measurable for every amplitude. -/
theorem measurableSet_ladderSplitSet (a : ℝ) : MeasurableSet (ladderSplitSet a) := by
  exact (measurableSet_le measurable_const (measurable_snd.mul measurable_fst)).inter
    (measurableSet_le measurable_const
      ((measurable_const.sub measurable_snd).mul measurable_fst))

/-- For `θ < 2` and positive `a`, the split mass is strictly positive. -/
theorem ladderSplitMass_pos {θ a : ℝ} (hθ : θ < 2) (ha : 0 < a) :
    0 < ladderSplitMass θ a := by
  exact div_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.Gamma_pos_of_pos (sub_pos.mpr hθ))

/-- The marked intensity of the split region is exactly `ENNReal.ofReal (ladderSplitMass θ a)`.
The computation integrates `x ≥ 2a` and `r ∈ [a/x, 1-a/x]`. -/
theorem ladderMarkMeasure_split {θ a : ℝ} (hθ : 1 < θ ∧ θ < 2) (ha : 0 < a) :
    ladderMarkMeasure θ (ladderSplitSet a) = ENNReal.ofReal (ladderSplitMass θ a) := by
  classical
  let c := BGW.Probability.Stable.levyConst θ
  let b := 2 * a
  let G (x : ℝ) := x ^ (-θ) - b * x ^ (-1 - θ)
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := BGW.Probability.Stable.levyConst_pos hθ.1 hθ.2
  have hm := measurableSet_ladderSplitSet a
  let H := (ladderSplitSet a).indicator (fun p => ENNReal.ofReal p.1)
  have hH : Measurable H := (measurable_fst.ennreal_ofReal).indicator hm
  unfold ladderMarkMeasure
  rw [withDensity_apply _ hm, ← lintegral_indicator hm, lintegral_prod H hH.aemeasurable]
  unfold stableLevyMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hH.lintegral_prod_right']
  have hs (x : ℝ) (hx : 0 < x) :
      (∫⁻ r in Icc (0 : ℝ) 1, H (x, r)) = ENNReal.ofReal (x - b) := by
    have he :
        {r : ℝ | (x, r) ∈ ladderSplitSet a} = Icc (a / x) (1 - a / x) := by
      ext r
      change (a ≤ r * x ∧ a ≤ (1 - r) * x) ↔ _
      rw [← div_le_iff₀ hx, ← div_le_iff₀ hx, le_sub_comm]
      rfl
    have hsub : Icc (a / x) (1 - a / x) ⊆ Icc (0 : ℝ) 1 := by
      rintro r ⟨h₁, h₂⟩
      have hax := (div_pos ha hx).le
      exact ⟨hax.trans h₁, h₂.trans (sub_le_self _ hax)⟩
    have hHx : (fun r => H (x, r)) =
        (Icc (a / x) (1 - a / x)).indicator (fun _ => ENNReal.ofReal x) := by
      funext r
      simp only [H, ← he]
      rfl
    rw [hHx, lintegral_indicator_const measurableSet_Icc, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr hsub, Real.volume_Icc, ← ENNReal.ofReal_mul hx.le]
    congr 1
    dsimp [b]
    field_simp
    ring
  have hcalc (x : ℝ) (hx : b < x) :
      c * x ^ (-1 - θ) * (x - b) = c * G x := by
    have hx0 := hb.trans hx
    have hpow : x ^ (-1 - θ) * x = x ^ (-θ) := by
      calc
        x ^ (-1 - θ) * x = x ^ (-1 - θ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hx0, show -1 - θ + 1 = -θ by ring]
    dsimp [G]
    rw [mul_assoc, mul_sub, hpow, mul_comm (x ^ (-1 - θ)) b]
  have houter :
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (c * x ^ (-1 - θ)) *
        ∫⁻ r in Icc (0 : ℝ) 1, H (x, r)) =
        ∫⁻ x in Ioi b, ENNReal.ofReal (c * G x) := by
    calc
      _ = ∫⁻ x in Ioi (0 : ℝ), (Ioi b).indicator (fun x => ENNReal.ofReal (c * G x)) x := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have hx0 : 0 < x := hx
        change ENNReal.ofReal (c * x ^ (-1 - θ)) * (∫⁻ r in Icc (0 : ℝ) 1, H (x, r)) =
          (Ioi b).indicator (fun x => ENNReal.ofReal (c * G x)) x
        rw [hs x hx0]
        by_cases hxb : b < x
        · rw [indicator_of_mem (show x ∈ Ioi b from hxb), ← ENNReal.ofReal_mul
            (mul_nonneg hc.le (Real.rpow_nonneg hx0.le _)), hcalc x hxb]
        · rw [indicator_of_notMem (show x ∉ Ioi b from hxb),
            ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt hxb)), mul_zero]
      _ = _ := by
        rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset]
        exact fun _ hx => hb.trans hx
  change (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (c * x ^ (-1 - θ)) *
    ∫⁻ r in Icc (0 : ℝ) 1, H (x, r)) = _
  rw [houter]
  have hi₁ := integrableOn_Ioi_rpow_of_lt (a := -θ) (by linarith [hθ.1]) hb
  have hi₂ := integrableOn_Ioi_rpow_of_lt (a := -1 - θ) (by linarith [hθ.1]) hb
  have hi : IntegrableOn (fun x => c * G x) (Ioi b) :=
    (hi₁.sub (hi₂.const_mul b)).const_mul c
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · congr 1
    dsimp [G]
    rw [integral_const_mul, integral_sub hi₁ (hi₂.const_mul b), integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith [hθ.1]) hb,
      integral_Ioi_rpow_of_lt (by linarith [hθ.1]) hb]
    have hbpow : b * b ^ (-1 - θ + 1) = b ^ (1 - θ) := by
      calc
        b * b ^ (-1 - θ + 1) = b ^ (1 : ℝ) * b ^ (-1 - θ + 1) := by
          rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hb, show 1 + (-1 - θ + 1) = 1 - θ by ring]
    rw [show -θ + 1 = 1 - θ by ring, show -1 - θ + 1 = -θ by ring] at *
    have hbdiv : b * (-b ^ (-θ) / -θ) = b ^ (1 - θ) / θ := by
      rw [neg_div_neg_eq, ← mul_div_assoc, hbpow]
    rw [hbdiv, ladderSplitMass]
    dsimp [c, b]
    rw [BGW.Probability.Stable.levyConst_eq hθ.1 hθ.2]
    have hΓ := (Real.Gamma_pos_of_pos (sub_pos.mpr hθ.2)).ne'
    field_simp [hΓ, show θ ≠ 0 by linarith [hθ.1], show 1 - θ ≠ 0 by linarith [hθ.1]]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [← hcalc x hx]
    exact mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (hb.trans hx).le _))
      (sub_nonneg.mpr hx.le)

/-- The record point process under `stableLocalLaw` is time simple and stationary, with joint
independence of its marked windows. Restart at inverse-local-time levels supplies these structural
properties. Its `atZero` field rules out label-zero atoms almost surely. The uniform ratio factor
is established separately by `markRate_supremumJumpPointMeasure`. -/
theorem isTimeSimpleLevy_supremumJumpPointMeasure {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    IsTimeSimpleLevy (stableLocalLaw θ : Measure DLoc) (supremumJumpPointMeasure θ) := by
  classical
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  let atom (p : DLoc × ℝ≥0) : ℝ≥0 × (ℝ × ℝ) :=
    ((supLocalTime θ p.1 p.2).toNNReal, supremumJumpMark p.1 p.2)
  have hPoint (f : DLoc) :
      supremumJumpPointMeasure θ f =
        Measure.sum (fun s : recordJumpSet f => Measure.dirac (atom (f, s))) := by
    rw [supremumJumpPointMeasure, ite_eq_left (countable_recordJumpSet f)]
  have hTime {f : DLoc} {s : ℝ≥0} (hs : s ∈ recordJumpSet f) : 0 < s := by
    apply pos_iff_ne_zero.mpr
    rintro rfl
    change 0 < supRunning f 0 - Function.leftLim (supRunning f) 0 at hs
    rw [leftLim_eq_of_isBot isBot_zero, sub_self] at hs
    exact lt_irrefl _ hs
  have hFuture (a : ℝ≥0) :
      ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
        (supremumJumpPointMeasure θ f).restrict (Ioi a ×ˢ univ) =
          (supremumJumpPointMeasure θ (DLoc.shiftAt (supHitting θ a) f)).map
            (fun p => (a + p.1, p.2)) := by
    filter_upwards [ae_supRestart_at_ladderTime hθ' a, ae_supLadder_spec hθ',
      ae_supLocalTime_spec hθ', ae_shiftAt_supHitting_eq hθ' a] with f hr hA hL hshift
    let T := supLadderTime θ a f
    let g := DLoc.shift T f
    have hshift' : DLoc.shiftAt (supHitting θ a) f = g := by
      simpa only [DLoc.shiftAt, ENNReal.toNNReal_coe, g, T] using hshift
    have hlabel (s : ℝ≥0) : (supLocalTime θ f s).toNNReal ≤ a ↔ s ≤ T :=
      ladder_label_le_iff hL.2.1 (hA.2.2.2.2.2 a) (hA.1 a) s
    have hS (u : ℝ≥0) : supRunning f (T + u) = f.1 T + supRunning g u := by
      simpa only [DLoc.shiftAt, ENNReal.toNNReal_coe, g, T, hr.1] using (hr.2 u).2.1
    have hX (u : ℝ≥0) : f.1 (T + u) = f.1 T + g.1 u := by
      change f.1 (T + u) = f.1 T + (f.1 (T + u) - f.1 T)
      ring
    have hrec (u : ℝ≥0) (hu : 0 < u) :
        supremumRecordIncrement f (T + u) = supremumRecordIncrement g u := by
      unfold supremumRecordIncrement
      rw [hS, leftLim_add_time_of_eq (isCadlag_supRunning f) (isCadlag_supRunning g) hu hS]
      ring
    have hatom (u : recordJumpSet g) :
        atom (f, T + u) = (a + (atom (g, u)).1,
          (atom (g, u)).2) := by
      have hu := hTime u.2
      have hJ : supremumJumpSize f (T + u) = supremumJumpSize g u := by
        unfold supremumJumpSize
        rw [hX, leftLim_add_time_of_eq f.2 g.2 hu hX]
        ring
      have hLu : supLocalTime θ f (T + u) = (a : ℝ) + supLocalTime θ g u := by
        simpa only [DLoc.shiftAt, ENNReal.toNNReal_coe, g, T] using (hr.2 u).2.2
      have hx : 0 ≤ supLocalTime θ g u := by rw [supLocalTime_eq_toReal]; positivity
      have hmem : T + (u : ℝ≥0) ∈ recordJumpSet f := by
        change 0 < supremumRecordIncrement f (T + u)
        rw [hrec u hu]
        exact u.2
      simp only [atom, hLu, Real.toNNReal_add a.coe_nonneg hx,
        Real.toNNReal_coe, supremumJumpMark, ite_eq_left hmem, ite_eq_left u.2, hJ, hrec u hu]
    let C : Set (ℝ≥0 × (ℝ × ℝ)) := Ioi a ×ˢ univ
    have hC (s : ℝ≥0) : atom (f, s) ∈ C ↔ T < s := by
      change a < (supLocalTime θ f s).toNNReal ∧ True ↔ T < s
      simp only [and_true, ← not_le, hlabel s]
    let e : recordJumpSet g ≃ {s : recordJumpSet f // atom (f, s) ∈ C} :=
      { toFun := fun u =>
          ⟨⟨T + u, by
            change 0 < supremumRecordIncrement f (T + u)
            rw [hrec u (hTime u.2)]
            exact u.2⟩, (hC _).2 (lt_add_of_pos_right _ (hTime u.2))⟩
        invFun := fun s => ⟨s.1 - T, by
          have hs := (hC _).1 s.2
          change 0 < supremumRecordIncrement g ((s.1 : ℝ≥0) - T)
          rw [← hrec _ (tsub_pos_of_lt hs), add_tsub_cancel_of_le hs.le]
          exact s.1.2⟩
        left_inv := fun u => Subtype.ext (add_tsub_cancel_left T (u : ℝ≥0))
        right_inv := fun s => Subtype.ext (Subtype.ext (add_tsub_cancel_of_le ((hC _).1 s.2).le)) }
    change (supremumJumpPointMeasure θ f).restrict C = _
    have hm : Measurable (fun p : ℝ≥0 × (ℝ × ℝ) => (a + p.1, p.2)) := by fun_prop
    rw [hshift', hPoint f, hPoint g,
      restrict_sum_dirac_subtype _ (measurableSet_Ioi.prod MeasurableSet.univ),
      Measure.map_sum hm.aemeasurable]
    simp_rw [Measure.map_dirac' hm]
    exact (sum_dirac_equiv e (fun u => (hatom u).symm)).symm
  have hPast (a : ℝ≥0) :
      ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
        (supremumJumpPointMeasure θ f).restrict (Iic a ×ˢ univ) =
          supremumJumpPointMeasure θ (stopLocAt (supHitting θ a f) f) := by
    filter_upwards [ae_supLadder_geometry hθ', ae_supLadder_spec hθ',
      ae_supLocalTime_spec hθ'] with f hg hA hL
    let T := supLadderTime θ a f
    let g := stopLoc T f
    have hlabel (s : ℝ≥0) : (supLocalTime θ f s).toNNReal ≤ a ↔ s ≤ T :=
      ladder_label_le_iff hL.2.1 (hA.2.2.2.2.2 a) (hA.1 a) s
    have hX (s : ℝ≥0) (hs : s ≤ T) : g.1 s = f.1 s := by
      change f.1 (min s T) = f.1 s
      rw [min_eq_left hs]
    have hS (s : ℝ≥0) (hs : s ≤ T) : supRunning g s = supRunning f s := by
      rw [show g = stopLoc T f from rfl, supRunning_stopLoc, min_eq_left hs]
    have hrec (s : ℝ≥0) (hs : s ≤ T) :
        supremumRecordIncrement g s = supremumRecordIncrement f s := by
      unfold supremumRecordIncrement
      rw [hS s hs, leftLim_eq_of_prefix (isCadlag_supRunning g) (isCadlag_supRunning f) hs hS]
    have hSafter (u : ℝ≥0) (hu : T ≤ u) : supRunning g u = supRunning f T := by
      rw [show g = stopLoc T f from rfl, supRunning_stopLoc, min_eq_right hu]
    have hp (s : recordJumpSet g) : (s : ℝ≥0) ≤ T := by
      by_contra! hs
      let _ : (𝓝[<] (s : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨T, hs⟩
      have hleft : Function.leftLim (supRunning g) s = supRunning f T := by
        apply leftLim_eq_of_tendsto
        apply tendsto_const_nhds.congr'
        filter_upwards [Ioo_mem_nhdsLT hs] with u hu
        exact (hSafter u hu.1.le).symm
      have hn : 0 < supremumRecordIncrement g s := s.2
      unfold supremumRecordIncrement at hn
      rw [hleft, hSafter s hs.le, sub_self] at hn
      exact lt_irrefl _ hn
    let C : Set (ℝ≥0 × (ℝ × ℝ)) := Iic a ×ˢ univ
    have hC (s : ℝ≥0) : atom (f, s) ∈ C ↔ s ≤ T := by
      change (supLocalTime θ f s).toNNReal ≤ a ∧ True ↔ s ≤ T
      simp only [and_true, hlabel s]
    let e : recordJumpSet g ≃ {s : recordJumpSet f // atom (f, s) ∈ C} :=
      { toFun := fun s =>
          ⟨⟨s, by
            change 0 < supremumRecordIncrement f s
            rw [← hrec s (hp s)]
            exact s.2⟩, (hC _).2 (hp s)⟩
        invFun := fun s => ⟨s.1, by
          change 0 < supremumRecordIncrement g s.1
          rw [hrec s.1 ((hC _).1 s.2)]
          exact s.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    change (supremumJumpPointMeasure θ f).restrict C = _
    rw [hg.2.1 a]
    change (supremumJumpPointMeasure θ f).restrict C = supremumJumpPointMeasure θ g
    rw [hPoint f, hPoint g,
      restrict_sum_dirac_subtype _ (measurableSet_Iic.prod MeasurableSet.univ)]
    apply (sum_dirac_equiv e _).symm
    intro s
    have hJ : supremumJumpSize g s = supremumJumpSize f s := by
      unfold supremumJumpSize
      rw [hX s (hp s), leftLim_eq_of_prefix g.2 f.2 (hp s) hX]
    have hm : (s : ℝ≥0) ∈ recordJumpSet f := (e s).1.2
    change atom (g, s) = atom (f, s)
    apply Prod.ext
    · exact congrArg Real.toNNReal (supLocalTime_stopLoc_prefix θ f (hp s))
    · change supremumJumpMark g s = supremumJumpMark f s
      simp only [supremumJumpMark, ite_eq_left s.2, ite_eq_left hm, hJ, hrec s (hp s)]
  have hjump (f : DLoc) (s : ℝ≥0) (hs : s ∈ recordJumpSet f) :
      0 < s ∧ f.1 s ≠ Function.leftLim f.1 s := by
    have he := supremumRecordIncrement_pos_le_jump hs
    constructor
    · by_contra! h
      have hzero := le_antisymm h (show 0 ≤ s from bot_le)
      subst s
      simp only [supremumRecordIncrement, leftLim_eq_of_isBot isBot_zero, sub_self] at he
      exact lt_irrefl _ he.1
    · intro hj
      have h := he.1.trans_le he.2
      change 0 < f.1 s - Function.leftLim f.1 s at h
      rw [hj, sub_self] at h
      exact lt_irrefl _ h
  have hR : MeasurableSet {p : DLoc × ℝ≥0 | p.2 ∈ recordJumpSet p.1} :=
    measurableSet_lt measurable_const measurable_ladder_increments.2
  have hAtom : Measurable atom := by
    apply (((measurable_supLocalTime_uncurry θ).comp measurable_swap).real_toNNReal).prodMk
    exact (measurable_ladder_increments.1.prodMk
      (measurable_ladder_increments.2.div measurable_ladder_increments.1)).ite hR measurable_const
  have hlabel : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      StrictMonoOn (fun s => (supLocalTime θ f s).toNNReal) (recordJumpSet f) := by
    have hclock : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ q : ℚ,
        DLoc.strictPassageAbove ((q : ℝ).toNNReal : ℝ) f < ⊤ →
        ∀ u : ℝ≥0, 0 < u →
          supLocalTime θ f (ENNReal.toNNReal (DLoc.strictPassageAbove ((q : ℝ).toNNReal : ℝ) f)) <
          supLocalTime θ f
            (ENNReal.toNNReal (DLoc.strictPassageAbove ((q : ℝ).toNNReal : ℝ) f) + u) :=
      ae_all_iff.mpr fun q => ae_clock_increases_after_passage hθ' (q : ℝ).toNNReal
    filter_upwards [hclock, ae_eval_zero_stableLocalLaw hθ', ae_supLocalTime_pos hθ']
      with f hf hf0 hL
    intro s hs t _ hst
    have hs0 := (hjump f s hs).1
    have hrec : Function.leftLim (supRunning f) s < supRunning f s :=
      sub_pos.mp (supremumRecordIncrement_pos_le_jump hs).1
    have hX : Function.leftLim (supRunning f) s < f.1 s := by
      rwa [supRunning_eq_max_leftLim, lt_max_iff, lt_self_iff_false, false_or] at hrec
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hX
    have hS0 : 0 ≤ Function.leftLim (supRunning f) s := by
      rw [← hf0]
      exact (eval_le_supRunning f (u := 0) (t := 0) le_rfl).trans
        ((monotone_supRunning f).le_leftLim hs0)
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := hS0.trans hq.le
    have hco := Real.coe_toNNReal (q : ℝ) hq0
    have hτ : DLoc.strictPassageAbove ((q : ℝ).toNNReal : ℝ) f = (s : ℝ≥0∞) := by
      rw [hco]
      apply le_antisymm
      · exact iInf_le_of_le s (iInf_le _ hq')
      · apply le_iInf
        intro u
        apply le_iInf
        intro hu
        apply ENNReal.coe_le_coe.mpr
        by_contra! hus
        exact (not_lt_of_ge ((eval_le_supRunning f (u := u) (t := u) le_rfl).trans
          (((monotone_supRunning f).le_leftLim hus).trans hq.le))) hu
    have hg := hf q (hτ ▸ ENNReal.coe_lt_top) (t - s) (tsub_pos_of_lt hst)
    rw [hτ, ENNReal.toNNReal_coe, add_tsub_cancel_of_le hst.le] at hg
    exact (Real.toNNReal_lt_toNNReal_iff (hL t (hs0.trans hst))).mpr hg
  have hξ : Measurable (supremumJumpPointMeasure θ) := by
    rw [show supremumJumpPointMeasure θ = _ from funext hPoint]
    exact measurable_sum_dirac_at_jumps (P := fun p => p.2 ∈ recordJumpSet p.1)
      (F := atom) hR hAtom hjump
  refine ⟨hξ, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_supLocalTime_pos hθ'] with f hf
    rw [supremumJumpPointMeasure_apply _ _
      ((measurableSet_singleton 0).prod MeasurableSet.univ), ENNReal.tsum_eq_zero]
    intro s
    exact indicator_of_notMem (fun hs => by
      have hpos := Real.toNNReal_pos.mpr (hf s (hjump f s s.2).1)
      exact (ne_of_gt hpos) hs.1) _
  · filter_upwards [hlabel] with f hf
    let g (s : recordJumpSet f) := atom (f, s)
    have hg : Function.Injective g := by
      intro s t he
      apply Subtype.ext
      rcases lt_trichotomy (s : ℝ≥0) t with h | h | h
      · exact ((hf s.2 t.2 h).ne (congrArg Prod.fst he)).elim
      · exact h
      · exact ((hf t.2 s.2 h).ne (congrArg Prod.fst he).symm).elim
    let _ : Countable (recordJumpSet f) := countable_recordJumpSet f
    let e := Equiv.ofInjective g hg
    refine ⟨range g, countable_range g, ?_⟩
    ext B hB
    rw [supremumJumpPointMeasure, ite_eq_left (countable_recordJumpSet f),
      Measure.sum_apply _ hB, Measure.sum_apply _ hB]
    exact e.tsum_eq (fun p : range g => Measure.dirac p.1 B)
  · filter_upwards [hlabel] with f hf u
    let B : Set (ℝ≥0 × (ℝ × ℝ)) := {u} ×ˢ univ
    have hB : MeasurableSet B := (measurableSet_singleton _).prod MeasurableSet.univ
    rw [supremumJumpPointMeasure_apply _ _ hB]
    by_cases he : ∃ s : recordJumpSet f, (supLocalTime θ f s).toNNReal = u
    · obtain ⟨s, hs⟩ := he
      rw [tsum_eq_single s]
      · rw [indicator_of_mem (show atom (f, s) ∈ B from ⟨hs, mem_univ _⟩)]
        exact le_rfl
      · intro t ht
        apply indicator_of_notMem
        intro ht'
        have hval : (supLocalTime θ f t).toNNReal = (supLocalTime θ f s).toNNReal :=
          ht'.1.trans hs.symm
        exact ht (Subtype.ext (hf.injOn t.2 s.2 hval))
    · change (∑' s : recordJumpSet f, B.indicator (fun _ => (1 : ℝ≥0∞)) (atom (f, s))) ≤ 1
      have hzero : (∑' s : recordJumpSet f,
          B.indicator (fun _ => (1 : ℝ≥0∞)) (atom (f, s))) = 0 := by
        apply ENNReal.tsum_eq_zero.mpr
        exact fun s => indicator_of_notMem (fun hs => he ⟨s, hs.1⟩) _
      rw [hzero]
      exact zero_le_one
  · exact stationary_ladderWindows hθ' hξ hFuture
  · exact iIndepFun_ladderWindows hθ' hξ hFuture
      hPast

/-- Every measurable mark set of finite `ladderMarkMeasure` has finite arrival rate on every
bounded local-time window. -/
theorem isFiniteRate_supremumJumpPointMeasure {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (hfin : ladderMarkMeasure θ B < ⊤) :
    IsFiniteRate (stableLocalLaw θ : Measure DLoc) (supremumJumpPointMeasure θ) B := by
  have hmean := lintegral_ladder_record_count_one hθ hB hfin
  exact isFiniteRate_of_unit_lintegral_lt_top (isTimeSimpleLevy_supremumJumpPointMeasure hθ)
    hB (hmean.trans_lt hfin)

/-- For every measurable mark set of finite intensity, the expected number in `(0,1]` is the
marked measure. The zero-discount limit supplies the independent uniform ratio factor, which the
ladder transform alone does not provide. This is the interface required by `prob_noMark_window`. -/
theorem markRate_supremumJumpPointMeasure {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (hfin : ladderMarkMeasure θ B < ⊤) :
    markRate (stableLocalLaw θ : Measure DLoc) (supremumJumpPointMeasure θ) B =
      ladderMarkMeasure θ B := by
  have hmean := lintegral_ladder_record_count_one hθ hB hfin
  exact hmean

/-- In particular, the split set has finite rate. -/
theorem isFiniteRate_supremumJump_split {θ a : ℝ} (hθ : 1 < θ ∧ θ < 2) (ha : 0 < a) :
    IsFiniteRate (stableLocalLaw θ : Measure DLoc) (supremumJumpPointMeasure θ)
      (ladderSplitSet a) := by
  apply isFiniteRate_supremumJumpPointMeasure hθ (measurableSet_ladderSplitSet a)
  rw [ladderMarkMeasure_split hθ ha]
  exact ENNReal.ofReal_lt_top

/-- The split mark rate is exactly the split mass. -/
theorem markRate_supremumJump_split {θ a : ℝ} (hθ : 1 < θ ∧ θ < 2) (ha : 0 < a) :
    markRate (stableLocalLaw θ : Measure DLoc) (supremumJumpPointMeasure θ)
        (ladderSplitSet a) = ENNReal.ofReal (ladderSplitMass θ a) := by
  have hfin : ladderMarkMeasure θ (ladderSplitSet a) < ⊤ := by
    rw [ladderMarkMeasure_split hθ ha]
    exact ENNReal.ofReal_lt_top
  rw [markRate_supremumJumpPointMeasure hθ (measurableSet_ladderSplitSet a) hfin,
    ladderMarkMeasure_split hθ ha]

/-- No split record in `(0,t]` has probability `exp (-t * ladderSplitMass θ a)`. This holds
for every `t : ℝ≥0`, including `t = 0`, where the window is empty and both sides equal `1`
because `stableLocalLaw θ` is a probability measure. The window is left-open and right-closed,
following `prob_noMark_window`. -/
theorem prob_noMark_supremumJump_split {θ a : ℝ} (hθ : 1 < θ ∧ θ < 2) (ha : 0 < a)
    (t : ℝ≥0) :
    (stableLocalLaw θ : Measure DLoc)
        {f | supremumJumpPointMeasure θ f (Ioc 0 t ×ˢ ladderSplitSet a) = 0} =
      ENNReal.ofReal (Real.exp (-((t : ℝ) * ladderSplitMass θ a))) := by
  rw [BGW.Probability.prob_noMark_window (isTimeSimpleLevy_supremumJumpPointMeasure hθ)
    (isFiniteRate_supremumJump_split hθ ha) t, markRate_supremumJump_split hθ ha,
    ENNReal.toReal_ofReal (ladderSplitMass_pos hθ.2 ha).le]

/-- The explicit inverse-ladder-time tail bound on the domain `1 < θ < 2` and
`y > 0`. At `z = 0`, the bound is zero. -/
noncomputable def ladderTimeTailBound (θ : ℝ) (z : ℝ≥0) (y : ℝ) : ℝ :=
  (z : ℝ) * y ^ (-(1 - 1 / θ)) / (1 - Real.exp (-1))

/-- For `y > 0`, `P(A_z > y) ≤ z y ^ (-(1-1/θ)) / (1-e⁻¹)`. The finite representative
`supLadderTime` has junk value zero at infinite inverse time, controlled by the existing a.s.
finiteness interface. -/
theorem measure_supLadderTime_gt_le {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (z : ℝ≥0)
    {y : ℝ} (hy : 0 < y) :
    (stableLocalLaw θ : Measure DLoc).real {f | y < (supLadderTime θ z f : ℝ)} ≤
      ladderTimeTailBound θ z y := by
  let P : Measure DLoc := stableLocalLaw θ
  let Z (f : DLoc) : ℝ := supLadderTime θ z f
  let F (f : DLoc) : ℝ := 1 - Real.exp (-y⁻¹ * Z f)
  let c : ℝ := 1 - Real.exp (-1)
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hZ : Measurable Z := (((measurable_supLadder_uncurry θ).1).comp
    (measurable_const.prodMk measurable_id)).coe_nnreal_real
  have hE (f : DLoc) : Real.exp (-y⁻¹ * Z f) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (inv_nonneg.mpr hy.le)) (supLadderTime θ z f).2)
  have hexp : Integrable (fun f => Real.exp (-y⁻¹ * Z f)) P := by
    apply (integrable_const (1 : ℝ)).mono' ((hZ.const_mul _).exp).aestronglyMeasurable
    exact ae_of_all _ fun f => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hE f
  have hF : Integrable F P := (integrable_const 1).sub hexp
  have hF0 : 0 ≤ᵐ[P] F := ae_of_all _ fun f => sub_nonneg.mpr (hE f)
  have hincl : {f | y < Z f} ⊆ {f | c ≤ F f} := by
    intro f hf
    change 1 - Real.exp (-1) ≤ 1 - Real.exp (-y⁻¹ * Z f)
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    have hp : 1 < y⁻¹ * Z f := by
      rw [← div_eq_inv_mul]
      exact (one_lt_div hy).mpr hf
    linarith
  change P.real {f | y < Z f} ≤ (z : ℝ) * y ^ (-(1 - 1 / θ)) / c
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm]
  calc
    _ ≤ c * P.real {f | c ≤ F f} :=
      mul_le_mul_of_nonneg_left (measureReal_mono hincl) hc.le
    _ ≤ ∫ f, F f ∂P := mul_meas_ge_le_integral_of_nonneg hF0 hF c
    _ = 1 - Real.exp (-(z : ℝ) * y ^ (-(1 - 1 / θ))) := by
      have hlap := (integral_exp_neg_supLadder ⟨hθ.1, hθ.2.le⟩ z
        (inv_nonneg.mpr hy.le) (lam := 0) le_rfl).2.1
      rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le] at hlap
      rw [show F = fun f => 1 - Real.exp (-y⁻¹ * Z f) from rfl,
        integral_sub (integrable_const 1) hexp, integral_const, hlap]
      simp [P]
    _ ≤ _ := by linarith only [Real.add_one_le_exp (-(z : ℝ) * y ^ (-(1 - 1 / θ)))]

/-- `s` is ancestral to the right endpoint for a finite path: its left value is below every
later value. -/
private def finiteDescentAncestral {T : ℝ≥0} (f : D (T : ℝ) ℝ)
    (s : Set.Icc (0 : ℝ) (T : ℝ)) : Prop :=
  Function.leftLim f s ≤ suffixInf f s

/-- The descent increment from `s` to the right endpoint of a finite path. -/
private noncomputable def finiteDescentIncrement {T : ℝ≥0} (f : D (T : ℝ) ℝ)
    (s : Set.Icc (0 : ℝ) (T : ℝ)) : ℝ :=
  suffixInf f s - Function.leftLim f s

/-- The ordinary signed jump of a finite path at `s`. -/
private noncomputable def finiteDescentJump {T : ℝ≥0} (f : D (T : ℝ) ℝ)
    (s : Set.Icc (0 : ℝ) (T : ℝ)) : ℝ :=
  f s - Function.leftLim f s

/-- The finite-prefix split-descent event with weak thresholds. -/
private def finiteDescentSplitEvent {T : ℝ≥0} (a : ℝ) : Set (D (T : ℝ) ℝ) :=
  {f | ∃ s : Set.Icc (0 : ℝ) (T : ℝ), finiteDescentAncestral f s ∧
    a ≤ finiteDescentIncrement f s ∧
    a ≤ finiteDescentJump f s - finiteDescentIncrement f s}

/-- The finite-prefix split-descent event with strict thresholds. -/
private def finiteStrictDescentSplitEvent {T : ℝ≥0} (a : ℝ) : Set (D (T : ℝ) ℝ) :=
  {f | ∃ s : Set.Icc (0 : ℝ) (T : ℝ), finiteDescentAncestral f s ∧
    a < finiteDescentIncrement f s ∧
    a < finiteDescentJump f s - finiteDescentIncrement f s}

/-- The weak finite descent event is measurable at positive amplitude. -/
private theorem measurableSet_finiteDescentSplitEvent {T : ℝ≥0} (a : ℝ) (ha : 0 < a) :
    MeasurableSet (finiteDescentSplitEvent (T := T) a) := by
  simpa only [finiteDescentSplitEvent, finiteDescentAncestral, finiteDescentIncrement,
    finiteDescentJump, descentEvent, sub_sub_sub_cancel_right] using
    (measurableSet_descentEvent (T := T) (R := (a ≤ ·)) measurableSet_Ici
      (fun _ hx => ha.trans_le hx))

/-- The strict finite descent event is measurable at positive amplitude. -/
private theorem measurableSet_finiteStrictDescentSplitEvent {T : ℝ≥0} (a : ℝ) (ha : 0 < a) :
    MeasurableSet (finiteStrictDescentSplitEvent (T := T) a) := by
  simpa only [finiteStrictDescentSplitEvent, finiteDescentAncestral, finiteDescentIncrement,
    finiteDescentJump, descentEvent, sub_sub_sub_cancel_right] using
    (measurableSet_descentEvent (T := T) (R := (a < ·)) measurableSet_Ioi
      (fun _ hx => ha.trans hx))

/-- The weak descent event on the length-`T` prefix of a local path. -/
def localDescentSplitEvent (T : ℝ≥0) (a : ℝ) : Set DLoc :=
  DLoc.restrict T ⁻¹' {f | ∃ s : Set.Icc (0 : ℝ) (T : ℝ),
    Function.leftLim f s ≤ suffixInf f s ∧
      a ≤ suffixInf f s - Function.leftLim f s ∧
      a ≤ (f s - Function.leftLim f s) - (suffixInf f s - Function.leftLim f s)}

/-- The strict descent event on the length-`T` prefix of a local path. -/
def localStrictDescentSplitEvent (T : ℝ≥0) (a : ℝ) : Set DLoc :=
  DLoc.restrict T ⁻¹' {f | ∃ s : Set.Icc (0 : ℝ) (T : ℝ),
    Function.leftLim f s ≤ suffixInf f s ∧
      a < suffixInf f s - Function.leftLim f s ∧
      a < (f s - Function.leftLim f s) - (suffixInf f s - Function.leftLim f s)}

/-- Membership extracts one ancestral witness through `futureInf` and the signed jump. -/
theorem mem_localDescentSplitEvent (T : ℝ≥0) (a : ℝ) (f : DLoc) :
    f ∈ localDescentSplitEvent T a ↔
      ∃ s : ℝ≥0, s ≤ T ∧ Function.leftLim f.1 s ≤ futureInf f T s ∧
        a ≤ futureInf f T s - Function.leftLim f.1 s ∧
        a ≤ (f.1 s - Function.leftLim f.1 s) -
          (futureInf f T s - Function.leftLim f.1 s) := by
  simpa only [localDescentSplitEvent, descentEvent, mem_preimage,
    sub_sub_sub_cancel_right] using
    (mem_descentEvent_iff (R := (a ≤ ·)) T f)

/-- Strict-threshold membership extracts the same ancestral witness with strict margins. -/
theorem mem_localStrictDescentSplitEvent (T : ℝ≥0) (a : ℝ) (f : DLoc) :
    f ∈ localStrictDescentSplitEvent T a ↔
      ∃ s : ℝ≥0, s ≤ T ∧ Function.leftLim f.1 s ≤ futureInf f T s ∧
        a < futureInf f T s - Function.leftLim f.1 s ∧
        a < (f.1 s - Function.leftLim f.1 s) -
          (futureInf f T s - Function.leftLim f.1 s) := by
  simpa only [localStrictDescentSplitEvent, descentEvent, mem_preimage,
    sub_sub_sub_cancel_right] using
    (mem_descentEvent_iff (R := (a < ·)) T f)

/-- Measurable finite-prefix weak descent event on `DLoc`, at positive amplitude. -/
theorem measurableSet_localDescentSplitEvent (T : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    MeasurableSet (localDescentSplitEvent T a) := by
  exact (measurableSet_finiteDescentSplitEvent a ha).preimage (DLoc.measurable_restrict T)

/-- Measurable finite-prefix strict descent event on `DLoc`, at positive amplitude. -/
theorem measurableSet_localStrictDescentSplitEvent (T : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    MeasurableSet (localStrictDescentSplitEvent T a) := by
  exact (measurableSet_finiteStrictDescentSplitEvent a ha).preimage
    (DLoc.measurable_restrict T)

/-- At time `s`, the record increment and its complementary part of the total jump both reach
`a`, and the record is genuine. -/
def recordSplitAt (a : ℝ) (f : DLoc) (s : ℝ≥0) : Prop :=
  0 < supremumRecordIncrement f s ∧ a ≤ supremumRecordIncrement f s ∧
    a ≤ supremumJumpSize f s - supremumRecordIncrement f s

/-- Strict-threshold version of `recordSplitAt`. -/
def strictRecordSplitAt (a : ℝ) (f : DLoc) (s : ℝ≥0) : Prop :=
  0 < supremumRecordIncrement f s ∧ a < supremumRecordIncrement f s ∧
    a < supremumJumpSize f s - supremumRecordIncrement f s

/-- There is a split record at physical time at most `T`. -/
def ladderTimeSplitEvent (T : ℝ≥0) (a : ℝ) : Set DLoc :=
  {f | ∃ s : ℝ≥0, s ≤ T ∧ recordSplitAt a f s}

/-- There is a strict split record at physical time at most `T`. -/
def ladderStrictTimeSplitEvent (T : ℝ≥0) (a : ℝ) : Set DLoc :=
  {f | ∃ s : ℝ≥0, s ≤ T ∧ strictRecordSplitAt a f s}

/-- The physical-prefix record event is measurable. -/
theorem measurableSet_ladderTimeSplitEvent (T : ℝ≥0) (a : ℝ) :
    MeasurableSet (ladderTimeSplitEvent T a) := by
  simpa only [ladderTimeSplitEvent, recordEvent, recordSplitAt,
    supremumRecordIncrement, supremumJumpSize] using
    (measurableSet_recordEvent (T := T) (R := (a ≤ ·)) measurableSet_Ici)

/-- The strict physical-prefix record event is measurable. -/
theorem measurableSet_ladderStrictTimeSplitEvent (T : ℝ≥0) (a : ℝ) :
    MeasurableSet (ladderStrictTimeSplitEvent T a) := by
  simpa only [ladderStrictTimeSplitEvent, recordEvent, strictRecordSplitAt,
    supremumRecordIncrement, supremumJumpSize] using
    (measurableSet_recordEvent (T := T) (R := (a < ·)) measurableSet_Ioi)

/-- A split atom in `(0,t]`, together with `A_t ≤ T`, produces a record by physical time
`T` almost surely. -/
theorem ae_mem_ladderTimeSplitEvent_of_ne_zero {θ a : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (ha : 0 < a) (t T : ℝ≥0) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), supLadderTime θ t f ≤ T →
      supremumJumpPointMeasure θ f (Ioc 0 t ×ˢ ladderSplitSet a) ≠ 0 →
        f ∈ ladderTimeSplitEvent T a := by
  filter_upwards [ae_supLocalTime_spec ⟨hθ.1, hθ.2.le⟩,
    ae_supLadder_spec ⟨hθ.1, hθ.2.le⟩] with f hL hA hT hnonzero
  classical
  let H (s : recordJumpSet f) : ℝ≥0∞ := (Ioc 0 t ×ˢ ladderSplitSet a).indicator 1
    ((supLocalTime θ f s).toNNReal, supremumJumpMark f s)
  have hsum : (∑' s, H s) ≠ 0 :=
    (supremumJumpPointMeasure_apply _ _ (measurableSet_Ioc.prod
      (measurableSet_ladderSplitSet a))) ▸ hnonzero
  obtain ⟨s, hs⟩ : ∃ s, H s ≠ 0 := not_forall.mp (fun h =>
    hsum (ENNReal.tsum_eq_zero.mpr h))
  have hs' : ((supLocalTime θ f s).toNNReal, supremumJumpMark f s) ∈
      Ioc 0 t ×ˢ ladderSplitSet a := by
    by_contra h
    exact hs (indicator_of_notMem h _)
  obtain ⟨hst, hmark⟩ := hs'
  have hj := supremumRecordIncrement_pos_le_jump s.2
  have hx : 0 < supremumJumpSize f s := hj.1.trans_le hj.2
  have htime : (s : ℝ≥0) ≤ T := by
    by_contra! h
    have hLle : supLocalTime θ f s ≤ (t : ℝ) := (Real.toNNReal_le_iff_le_coe).mp hst.2
    have hsA : (s : WithTop ℝ≥0) ≤ supLocalTimeInverse θ f t := by
      apply le_sInf
      rintro _ ⟨u, rfl, hu⟩
      exact WithTop.coe_le_coe.mpr (le_of_not_gt fun hl =>
        (not_lt_of_ge ((hL.2.1 hl.le).trans hLle)) hu)
    rw [hA.1] at hsA
    exact (not_lt_of_ge ((WithTop.coe_le_coe.mp hsA).trans hT)) h
  simp only [supremumJumpMark, ite_eq_left s.2, ladderSplitSet, mem_ofPred_eq] at hmark
  have he : supremumRecordIncrement f s / supremumJumpSize f s *
      supremumJumpSize f s = supremumRecordIncrement f s := div_mul_cancel₀ _ hx.ne'
  rw [he, sub_mul, one_mul, he] at hmark
  exact ⟨s, htime, ha.trans_le hmark.1, hmark⟩

/-- Reversal gives equal failure probabilities: the complement of the finite descent split
event and the complement of the physical-prefix record split event have the same
`stableLocalLaw` measure (the events themselves are not claimed equal as sets). No global
two-sided carrier is used. -/
theorem measure_descentSplit_compl_eq_ladder {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (T : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    (stableLocalLaw θ : Measure DLoc) (localDescentSplitEvent T a)ᶜ =
      (stableLocalLaw θ : Measure DLoc) (ladderTimeSplitEvent T a)ᶜ := by
  simpa only [descentEvent, recordEvent, localDescentSplitEvent,
    ladderTimeSplitEvent, recordSplitAt, supremumJumpSize, supremumRecordIncrement,
    sub_sub_sub_cancel_right] using
    (measure_descent_compl_eq_record ⟨hθ.1, hθ.2.le⟩ T (R := (a ≤ ·))
      measurableSet_Ici (fun _ hx => ha.trans_le hx))

/-- Strict-threshold version of the equality of complement measures, on the same finite
prefix. -/
theorem measure_strictDescentSplit_compl_eq_ladder {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (T : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    (stableLocalLaw θ : Measure DLoc) (localStrictDescentSplitEvent T a)ᶜ =
      (stableLocalLaw θ : Measure DLoc) (ladderStrictTimeSplitEvent T a)ᶜ := by
  simpa only [descentEvent, recordEvent, localStrictDescentSplitEvent,
    ladderStrictTimeSplitEvent, strictRecordSplitAt, supremumJumpSize, supremumRecordIncrement,
    sub_sub_sub_cancel_right] using
    (measure_descent_compl_eq_record ⟨hθ.1, hθ.2.le⟩ T (R := (a < ·))
      measurableSet_Ioi (fun _ hx => ha.trans hx))

/-- The admissible polynomial exponent `η(θ-1)/2` from [CurienKortchemski2014]. -/
noncomputable def descentSplitExponent (θ η : ℝ) : ℝ :=
  η * (θ - 1) / 2

/-- The small-prefix split-descent failure has the polynomial bound of [CurienKortchemski2014].
For each `η > 0`, a positive constant works uniformly for `0 < ε ≤ 1`; the amplitude is
`ε ^ (1/θ + η)`. -/
theorem measure_descentSplit_compl_le {θ η : ℝ} (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 →
      (stableLocalLaw θ : Measure DLoc).real
          (localDescentSplitEvent ε ((ε : ℝ) ^ (1 / θ + η)))ᶜ ≤
        C * (ε : ℝ) ^ descentSplitExponent θ η := by
  let β : ℝ := 1 - 1 / θ
  let γ : ℝ := descentSplitExponent θ η
  let m := ladderSplitMass θ 1
  let c : ℝ := 1 - Real.exp (-1)
  have hm : 0 < m := ladderSplitMass_pos hθ.2 zero_lt_one
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨1 / c + 1 / m, add_pos (one_div_pos.mpr hc) (one_div_pos.mpr hm), ?_⟩
  intro ε hε hε₁
  have hε' : 0 < (ε : ℝ) := hε
  have hγ : 0 < γ := div_pos (mul_pos hη (sub_pos.mpr hθ.1)) (by norm_num)
  let a : ℝ := (ε : ℝ) ^ (1 / θ + η)
  let t : ℝ≥0 := ⟨(ε : ℝ) ^ (β + γ), Real.rpow_nonneg ε.2 _⟩
  have ha : 0 < a := Real.rpow_pos_of_pos hε' _
  let P : Measure DLoc := stableLocalLaw θ
  let E := {f | (ε : ℝ) < (supLadderTime θ t f : ℝ)}
  let N := {f | supremumJumpPointMeasure θ f (Ioc 0 t ×ˢ ladderSplitSet a) = 0}
  have hincl : (ladderTimeSplitEvent ε a)ᶜ ≤ᵐ[P] E ∪ N := by
    filter_upwards [ae_mem_ladderTimeSplitEvent_of_ne_zero hθ ha t ε] with f hf hfail
    by_cases hA : supLadderTime θ t f ≤ ε
    · right
      by_contra hN
      exact hfail (hf hA hN)
    · exact Or.inl (lt_of_not_ge hA)
  have htail : P.real E ≤ (ε : ℝ) ^ γ / c := by
    refine (measure_supLadderTime_gt_le hθ t hε').trans_eq ?_
    change (ε : ℝ) ^ (β + γ) * (ε : ℝ) ^ (-β) / c = _
    rw [← Real.rpow_add hε', show β + γ + -β = γ by ring]
  have hr : (t : ℝ) * ladderSplitMass θ a = m * ((ε : ℝ) ^ γ)⁻¹ := by
    have hpow : β + γ + (1 / θ + η) * (1 - θ) = -γ := by
      dsimp [β, γ, descentSplitExponent]
      have hθ0 : θ ≠ 0 := by linarith [hθ.1]
      field_simp
      ring
    change (ε : ℝ) ^ (β + γ) * ladderSplitMass θ a = _
    rw [ladderSplitMass, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha.le]
    dsimp [a]
    rw [← Real.rpow_mul hε'.le (1 / θ + η) (1 - θ), ← mul_div_assoc,
      mul_left_comm ((ε : ℝ) ^ (β + γ)), ← Real.rpow_add hε', hpow, Real.rpow_neg hε'.le]
    simp only [m, ladderSplitMass, mul_one]
    ring
  have hvoid : P.real N ≤ (ε : ℝ) ^ γ / m := by
    unfold N P
    rw [measureReal_def, prob_noMark_supremumJump_split hθ ha t, hr,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    let x := (ε : ℝ) ^ γ
    have hx : 0 < x := Real.rpow_pos_of_pos hε' _
    have hx_le : x ≤ 1 := Real.rpow_le_one ε.2 hε₁ hγ.le
    have hz : 0 < m * x⁻¹ :=
      hm.trans_le (le_mul_of_one_le_right hm.le ((one_le_inv₀ hx).mpr hx_le))
    rw [Real.exp_neg]
    calc
      (Real.exp (m * x⁻¹))⁻¹ ≤ (m * x⁻¹)⁻¹ := inv_anti₀ hz (by
        linarith [Real.add_one_le_exp (m * x⁻¹)])
      _ = x / m := by field_simp
  calc
    _ = P.real (ladderTimeSplitEvent ε a)ᶜ :=
      congrArg ENNReal.toReal (measure_descentSplit_compl_eq_ladder hθ ε a ha)
    _ ≤ P.real (E ∪ N) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hincl)
    _ ≤ P.real E + P.real N := measureReal_union_le E N
    _ ≤ (1 / c + 1 / m) * (ε : ℝ) ^ γ := by
      convert add_le_add htail hvoid using 1
      ring

/-- Almost surely, every sufficiently large dyadic prefix contains a weak-threshold split
descent. This is the Borel--Cantelli consequence of `measure_descentSplit_compl_le`. -/
theorem ae_eventually_dyadic_descentSplit {θ η : ℝ} (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ᶠ k : ℕ in atTop,
      f ∈ localDescentSplitEvent ((2⁻¹ : ℝ≥0) ^ k)
        (((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ)) ^ (1 / θ + η)) := by
  obtain ⟨C, hC, hbound⟩ := measure_descentSplit_compl_le hθ hη
  let γ := descentSplitExponent θ η
  have hγ : 0 < γ := div_pos (mul_pos hη (sub_pos.mpr hθ.1)) (by norm_num)
  let q : ℝ := (2⁻¹ : ℝ) ^ γ
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  let E (k : ℕ) := (localDescentSplitEvent ((2⁻¹ : ℝ≥0) ^ k)
    (((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ)) ^ (1 / θ + η)))ᶜ
  have hle (k : ℕ) : (stableLocalLaw θ : Measure DLoc) (E k) ≤
      ENNReal.ofReal (C * q ^ k) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    have he : q ^ k = (((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ)) ^ γ) := by
      simp only [q, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_comm γ]
    rw [he]
    exact hbound ((2⁻¹ : ℝ≥0) ^ k) (by positivity)
      (pow_le_one₀ (by positivity) (by norm_num))
  have hsum : (∑' k, (stableLocalLaw θ : Measure DLoc) (E k)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hC.le (pow_nonneg hq k))
      ((summable_geometric_of_lt_one hq hq').mul_left C)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with f hf
  exact hf.mono fun _ hk => not_not.mp hk

/-- Strict eventual dyadic success at the same amplitude. Its proof applies the weak theorem
with a smaller positive `η`, giving `ε ^ (1/θ+η) < ε ^ (1/θ+η')` for `0 < ε < 1`. -/
theorem ae_eventually_dyadic_strictDescentSplit {θ η : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ᶠ k : ℕ in atTop,
      f ∈ localStrictDescentSplitEvent ((2⁻¹ : ℝ≥0) ^ k)
        (((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ)) ^ (1 / θ + η)) := by
  filter_upwards [ae_eventually_dyadic_descentSplit hθ (show 0 < η / 2 by positivity)] with f hf
  filter_upwards [hf, eventually_ge_atTop (1 : ℕ)] with k hk hk1
  let ε : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ k
  have hε : 0 < (ε : ℝ) := by dsimp [ε]; positivity
  have hε' : (ε : ℝ) < 1 := by
    simp only [ε, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hm : (ε : ℝ) ^ (1 / θ + η) < (ε : ℝ) ^ (1 / θ + η / 2) :=
    Real.rpow_lt_rpow_of_exponent_gt hε hε' (by linarith)
  obtain ⟨s, hs, hanc, hleft, hright⟩ := (mem_localDescentSplitEvent _ _ _).mp hk
  exact (mem_localStrictDescentSplitEvent _ _ _).mpr
    ⟨s, hs, hanc, hm.trans_le hleft, hm.trans_le hright⟩

end BGW.StableTrees
