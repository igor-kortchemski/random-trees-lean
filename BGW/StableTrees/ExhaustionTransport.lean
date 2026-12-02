/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.ExhaustionBasic
public import BGW.StableTrees.HeightProcessRoot
public import BGW.StableTrees.StraddlingExcursionLaw
public import BGW.Skorokhod.JumpStopping
import BGW.Probability.Stieltjes
import Mathlib.Data.NNRat.Encodable

/-!
# Transport of deterministic exhaustion properties

Measurable enumeration of ancestral residuals, prefix reversal, and preservation of countable
concentration under excursion cuts and positive scalings.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
open BGW.Skorokhod BGW.StableTrees

namespace BGW.StableTrees.Exhaustion

/-- Choice of the existing jump-stopping-time covering family; repeats are allowed.
Used only for measurability ([CurienKortchemski2014], l. 557; JumpStopping.lean:99). -/
def jumpCover (n : ℕ) (f : DLoc) : WithTop ℝ≥0 :=
  (Classical.choose exists_jumpStoppingTimes) n f

/-- Ambient measurability and coverage of positive jumps; this explicitly
bridges the right-continuous filtration to DLoc's ambient sigma algebra
([CurienKortchemski2014], l. 557). -/
theorem jumpCover_spec :
    (∀ n, Measurable (jumpCover n)) ∧
    (∀ n, IsStoppingTime DLoc.filtration (jumpCover n)) ∧
    ∀ (f : DLoc) (s : ℝ≥0), 0 < s → f.1 s ≠ Function.leftLim f.1 s →
      ∃ n, jumpCover n f = (s : WithTop ℝ≥0) := by
  obtain ⟨hstop, hcover⟩ := Classical.choose_spec exists_jumpStoppingTimes
  exact ⟨fun n => (hstop n).measurable', hstop, hcover⟩

private theorem measurable_leftLim_uncurry_transport :
    Measurable (fun p : DLoc × ℝ≥0 => Function.leftLim p.1.1 p.2) := by
  have hlim (f : DLoc) (t : ℝ≥0) :
      Tendsto (fun n : ℕ => f.1 (t - 1 / (n + 1 : ℝ≥0))) atTop
        (𝓝 (Function.leftLim f.1 t)) := by
    by_cases ht : t = 0
    · simp only [ht, zero_tsub, leftLim_eq_of_isBot isBot_zero]
      exact tendsto_const_nhds
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
      apply (f.2.tendsto_nhdsLT_leftLim t).comp
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Eventually.of_forall fun n => tsub_lt_self htpos (by positivity)⟩
      simpa only [tsub_zero] using (tendsto_const_nhds (x := t)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  apply measurable_of_tendsto_metrizable
    (fun n : ℕ => DLoc.measurable_eval₂.comp
      (measurable_fst.prodMk (measurable_snd.sub measurable_const)))
  exact tendsto_pi_nhds.mpr fun p => hlim p.1 p.2

private theorem measurable_ancestralResidual_joint (t : ℝ≥0) :
    Measurable (fun p : DLoc × ℝ≥0 =>
      ancestralResidual p.1 t (p.2 : ℝ)) := by
  have hs : Measurable (fun p : DLoc × ℝ≥0 => (p.2 : ℝ)) :=
    measurable_coe_nnreal_real.comp measurable_snd
  have hpair : Measurable (fun p : DLoc × ℝ≥0 => ((t, p.2), p.1)) :=
    (measurable_const.prodMk measurable_snd).prodMk measurable_fst
  have hfi : Measurable ((fun p : (ℝ≥0 × ℝ≥0) × DLoc =>
      futureInf p.2 p.1.1 p.1.2) ∘
      (fun p : DLoc × ℝ≥0 => ((t, p.2), p.1))) :=
    measurable_futureInf_uncurry.comp hpair
  change Measurable (fun p : DLoc × ℝ≥0 => futureInf p.1 t p.2) at hfi
  have hwin : MeasurableSet {p : DLoc × ℝ≥0 |
      0 < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ (t : ℝ)} :=
    (measurableSet_lt measurable_const hs).inter
      (measurableSet_le hs measurable_const)
  have hanc : MeasurableSet {p : DLoc × ℝ≥0 | Ancestral p.1 p.2 t} := by
    change MeasurableSet ({p : DLoc × ℝ≥0 | p.2 ≤ t} ∩
      {p : DLoc × ℝ≥0 | Function.leftLim p.1.1 p.2 ≤ futureInf p.1 t p.2})
    apply MeasurableSet.inter (measurableSet_le measurable_snd measurable_const)
    exact measurableSet_le measurable_leftLim_uncurry_transport hfi
  have hnum : Measurable (fun p : DLoc × ℝ≥0 =>
      futureInf p.1 t p.2 - Function.leftLim p.1.1 p.2) :=
    hfi.sub measurable_leftLim_uncurry_transport
  have hset : MeasurableSet {p : DLoc × ℝ≥0 |
      0 < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ (t : ℝ) ∧ Ancestral p.1 p.2 t} := by
    rw [show {p : DLoc × ℝ≥0 |
      0 < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ (t : ℝ) ∧ Ancestral p.1 p.2 t} =
      {p : DLoc × ℝ≥0 | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ (t : ℝ)} ∩
        {p : DLoc × ℝ≥0 | Ancestral p.1 p.2 t} by
      ext p
      simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]]
    exact hwin.inter hanc
  simpa only [ancestralResidual, Real.toNNReal_coe] using
    Measurable.ite hset hnum
      (measurable_const : Measurable (fun _ : DLoc × ℝ≥0 => (0 : ℝ)))

/-- Only the first occurrence of a finite covering time contributes; top
and all repeated times are discarded before summation ([CurienKortchemski2014], l. 557). -/
def enumeratedResidual (t : ℝ≥0) (n : ℕ) (f : DLoc) : ℝ :=
  if jumpCover n f ≠ ⊤ ∧ ∀ k < n, jumpCover k f ≠ jumpCover n f then
    ancestralResidual f t (((jumpCover n f).untopD 0 : ℝ≥0) : ℝ) else 0

private theorem measurable_jumpCover_untop (n : ℕ) :
    Measurable (fun f : DLoc => ((jumpCover n f).untopD 0 : ℝ≥0)) :=
  (Measurable.untopD 0 (jumpCover_spec.1 n))

/-- Measurable evaluation at the random covering time, after removing
repeats ([CurienKortchemski2014], l. 557). -/
theorem measurable_enumeratedResidual (t : ℝ≥0) (n : ℕ) :
    Measurable (enumeratedResidual t n) := by
  have hval : Measurable (fun f : DLoc =>
      ancestralResidual f t (((jumpCover n f).untopD 0 : ℝ≥0) : ℝ)) := by
    exact measurable_ancestralResidual_joint t |>.comp
      (measurable_id.prodMk (measurable_jumpCover_untop n))
  have hfirst : MeasurableSet {f : DLoc | jumpCover n f ≠ ⊤ ∧
      ∀ k < n, jumpCover k f ≠ jumpCover n f} := by
    have hne : MeasurableSet {f : DLoc | jumpCover n f ≠ ⊤} :=
      (jumpCover_spec.1 n (measurableSet_singleton ⊤)).compl
    have hprev : ∀ k < n, MeasurableSet {f : DLoc | jumpCover k f ≠ jumpCover n f} := by
      intro k hk
      exact (measurableSet_eq_fun (jumpCover_spec.1 k) (jumpCover_spec.1 n)).compl
    have hi : {f : DLoc | ∀ k < n, jumpCover k f ≠ jumpCover n f} =
        ⋂ k, ⋂ (_ : k < n), {f : DLoc | jumpCover k f ≠ jumpCover n f} := by
      ext f
      simp
    change MeasurableSet ({f : DLoc | jumpCover n f ≠ ⊤} ∩
      {f : DLoc | ∀ k < n, jumpCover k f ≠ jumpCover n f})
    rw [hi]
    exact hne.inter (MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun hk => hprev k hk)
  exact Measurable.ite hfirst hval measurable_const

/-- Countable series equals the geometric arbitrary-index sum, without
multiplicity or loss of the terminal atom ([CurienKortchemski2014], l. 557). -/
theorem enumeratedResidual_hasSum (f : DLoc) (t : ℝ≥0) :
    HasSum (fun n => enumeratedResidual t n f)
      (∑' s : ℝ, ancestralResidual f t s) := by
  let F : ℝ → ℝ := ancestralResidual f t
  let E : ℕ → ℝ := fun n => enumeratedResidual t n f
  let τ : ℕ → ℝ≥0 := fun n => (jumpCover n f).untopD 0
  let φ : Function.support E → ℝ := fun n => (τ n : ℝ)
  have hfirst {n : ℕ} (hn : E n ≠ 0) : jumpCover n f ≠ ⊤ ∧
      ∀ k < n, jumpCover k f ≠ jumpCover n f := by
    by_contra h
    apply hn
    simp only [E, enumeratedResidual, ite_eq_right h]
  have hval {n : ℕ} (hn : E n ≠ 0) : E n = F (τ n : ℝ) := by
    exact ite_eq_left (hfirst hn)
  have hinj : Function.Injective φ := by
    intro n m heq
    have hn := hfirst n.2
    have hm := hfirst m.2
    have hreal : ((τ n : ℝ≥0) : ℝ) = ((τ m : ℝ≥0) : ℝ) := heq
    have hnn : τ n = τ m := by exact_mod_cast hreal
    have hcast (k : ℕ) (hk : jumpCover k f ≠ ⊤) :
        jumpCover k f = ((τ k : ℝ≥0) : WithTop ℝ≥0) := by
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hk
      have ht : (jumpCover k f).untopD 0 = u := by rw [← hu]; rfl
      change jumpCover k f = (((jumpCover k f).untopD 0 : ℝ≥0) : WithTop ℝ≥0)
      rw [ht]
      exact hu.symm
    have hnt : jumpCover n f = jumpCover m f :=
      (hcast n hn.1).trans ((congrArg (fun u : ℝ≥0 => (u : WithTop ℝ≥0)) hnn).trans
        (hcast m hm.1).symm)
    by_contra hnm
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · exact hm.2 n hlt hnt
    · exact hn.2 m hgt hnt.symm
  have hcover : Function.support F ⊆ Set.range φ := by
    intro s hs
    have hwin : 0 < s ∧ s ≤ (t : ℝ) := by
      by_contra h
      exact hs (ancestralResidual_off_window f t s h)
    have hsco : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hwin.1.le
    have hspos : 0 < s.toNNReal := Real.toNNReal_pos.mpr hwin.1
    have hjump : f.1 s.toNNReal ≠ Function.leftLim f.1 s.toNNReal := by
      intro h
      exact hs (ancestralResidual_zero_of_no_jump f t s h.symm)
    obtain ⟨n₀, hn₀⟩ := jumpCover_spec.2.2 f s.toNNReal hspos hjump
    have hex : ∃ k, jumpCover k f = (s.toNNReal : WithTop ℝ≥0) := ⟨n₀, hn₀⟩
    let n := Nat.find hex
    have hn : jumpCover n f = (s.toNNReal : WithTop ℝ≥0) := Nat.find_spec hex
    have hδ : jumpCover n f ≠ ⊤ := by rw [hn]; exact WithTop.coe_ne_top
    have hτ : τ n = s.toNNReal := by simp only [τ, hn, WithTop.untopD_coe]
    have hfirstn : ∀ k < n, jumpCover k f ≠ jumpCover n f := by
      intro k hk heq
      exact Nat.find_min hex hk (heq.trans hn)
    have hEn : E n = F s := by
      calc
        E n = ancestralResidual f t (((jumpCover n f).untopD 0 : ℝ≥0) : ℝ) :=
          ite_eq_left ⟨hδ, hfirstn⟩
        _ = F s := by rw [show ((jumpCover n f).untopD 0 : ℝ≥0) = s.toNNReal from hτ,
          hsco]
    refine ⟨⟨n, ?_⟩, ?_⟩
    · intro hzero
      exact hs (hEn ▸ hzero)
    · simp only [φ, hτ, hsco]
  apply (hasSum_iff_hasSum_of_ne_zero_bij φ hinj hcover (fun n => (hval n.2).symm)).mp
  exact (ancestralResidual_summable f t).hasSum

/-- Fixed-horizon defect measurability, via the deduplicated covering family,
not an uncountable measurable-section argument ([CurienKortchemski2014], l. 557). -/
theorem measurable_exhaustionDefect (t : ℝ≥0) :
    Measurable (fun f : DLoc => exhaustionDefect f t) := by
  have hfun : (fun f : DLoc => exhaustionDefect f t) = fun f =>
      (f.1 t - futureInf f t 0) - ∑' n : ℕ, enumeratedResidual t n f := by
    funext f
    simp only [exhaustionDefect]
    rw [← (enumeratedResidual_hasSum f t).tsum_eq]
  rw [hfun]
  exact ((DLoc.measurable_eval t).sub (measurable_futureInf_uncurry.comp
    ((measurable_const.prodMk measurable_const).prodMk measurable_id))).sub
    (Measurable.tsum fun n : ℕ => measurable_enumeratedResidual t n)

/-- The simultaneous event is ambient measurable, by rational horizons
([CurienKortchemski2014], l. 557–562). -/
theorem measurableSet_forall_defect_eq_zero :
    MeasurableSet {f : DLoc | ∀ t : ℝ≥0, exhaustionDefect f t = 0} := by
  have heq : {f : DLoc | ∀ t : ℝ≥0, exhaustionDefect f t = 0} =
      ⋂ q : ℚ≥0, {f : DLoc | exhaustionDefect f (q : ℝ≥0) = 0} := by
    ext f
    simpa only [mem_iInter, mem_ofPred_eq] using forall_defect_eq_zero_iff_rat f
  rw [heq]
  exact MeasurableSet.iInter fun q =>
    measurableSet_eq_fun (measurable_exhaustionDefect (q : ℝ≥0)) measurable_const

/-- Structural and HasSum simultaneous events are measurable too
([CurienKortchemski2014], l. 557–562). -/
theorem measurableSet_exhausts : MeasurableSet {f : DLoc | Exhausts f} ∧
    MeasurableSet {f : DLoc | ∀ t, IsCountablySupported (futureInfSource f t)} := by
  have he : {f : DLoc | Exhausts f} =
      {f : DLoc | ∀ t : ℝ≥0, exhaustionDefect f t = 0} := by
    ext f
    simp only [Exhausts, mem_ofPred_eq]
    exact forall_congr' fun t => exhaustsAt_iff_defect_eq_zero f t
  have ha : {f : DLoc | ∀ t, IsCountablySupported (futureInfSource f t)} =
      {f : DLoc | ∀ t : ℝ≥0, exhaustionDefect f t = 0} := by
    ext f
    simp only [mem_ofPred_eq]
    exact forall_congr' fun t => (exhaustionDefect_eq_zero_iff f t).symm
  exact ⟨he ▸ measurableSet_forall_defect_eq_zero,
    ha ▸ measurableSet_forall_defect_eq_zero⟩

/-- Unit-interval times embedded explicitly in `ℝ≥0` ([CurienKortchemski2014], l. 576). -/
def unitTime (r : unitInterval) : ℝ≥0 := ⟨(r : ℝ), r.2.1⟩

/-- Restriction preserves left limits even at zero (bottom convention) and
at one (terminal left limit) ([CurienKortchemski2014], l. 557,576). -/
theorem leftLim_restrict_unit (f : DLoc) (r : unitInterval) :
    Function.leftLim (DLoc.restrict 1 f) r = Function.leftLim f.1 (unitTime r) := by
  by_cases hr : (r : ℝ) = 0
  · have hbot : IsBot r := fun u => by
      change (r : ℝ) ≤ (u : ℝ)
      simpa [hr] using u.2.1
    have ht0 : unitTime r = 0 := Subtype.ext hr
    erw [leftLim_eq_of_isBot hbot, ht0, leftLim_eq_of_isBot isBot_zero]
    change f.1 ⟨r, r.2.1⟩ = f.1 0
    exact congrArg f.1 ht0
  · let inc : unitInterval → ℝ≥0 := unitTime
    have hi : Continuous inc := Continuous.subtype_mk continuous_subtype_val _
    have hpos : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm hr)
    have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt
      ⟨⟨0, le_rfl, zero_le_one⟩, hpos⟩
    refine @leftLim_eq_of_tendsto unitInterval ℝ _ _ _ _ _
      (DLoc.restrict 1 f) r _ this ?_
    apply (f.2.tendsto_nhdsLT_leftLim (inc r)).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hi.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hu

/-- Real HasSum reindexes to unitInterval with zero extension; this statement
does not assume excursion normalization ([CurienKortchemski2014], l. 557–576). -/
theorem hasSum_residual_reindex_unit (f : DLoc) (t : unitInterval) (v : ℝ) :
    HasSum (ancestralResidual f (unitTime t)) v ↔
      HasSum (fun r : unitInterval => ancestralResidual f (unitTime t) (r : ℝ)) v := by
  symm
  apply Subtype.val_injective.hasSum_iff
    (f := ancestralResidual f (unitTime t)) (a := v)
  intro s hs
  apply ancestralResidual_off_window
  intro hwin
  apply hs
  by_cases hs0 : 0 ≤ s
  · by_cases hs1 : s ≤ 1
    · exact ⟨⟨s, hs0, hs1⟩, rfl⟩
    · have hut : (unitTime t : ℝ) ≤ 1 := t.2.2
      linarith only [hwin.2, hut, hs1]
  · linarith only [hwin.1, hs0]

/-- The zero term is excluded and the terminal term is included, without a sign assumption.
Positive terminal jumps are never reset to zero ([CurienKortchemski2014], l. 557–576). -/
theorem ancestralResidual_endpoints (f : DLoc) (t : ℝ≥0) (ht : 0 < t) :
    ancestralResidual f t 0 = 0 ∧
    ancestralResidual f t (t : ℝ) = max (f.1 t - Function.leftLim f.1 t) 0 := by
  constructor
  · exact ancestralResidual_off_window f t 0 (fun h => lt_irrefl _ h.1)
  · classical
    rw [ancestralResidual]
    have hwin : 0 < (t : ℝ) ∧ (t : ℝ) ≤ (t : ℝ) := ⟨by exact_mod_cast ht, le_rfl⟩
    rw [Real.toNNReal_coe, futureInf_self]
    by_cases hle : Function.leftLim f.1 t ≤ f.1 t
    · have hanc : Ancestral f t t := ⟨le_rfl, by simpa [futureInf_self] using hle⟩
      rw [ite_eq_left ⟨hwin.1, hwin.2, hanc⟩, max_eq_left (sub_nonneg.mpr hle)]
    · have hnanc : ¬Ancestral f t t := by
        intro ha
        exact hle (by simpa [futureInf_self] using ha.2)
      rw [ite_eq_right (fun h => hnanc h.2.2), max_eq_right (sub_nonpos.mpr (le_of_not_ge hle))]


/-- Prefix running supremum expressed using only the compact restricted
path; the clock is clamped at T ([CurienKortchemski2014], l. 563–570). -/
def prefixSup (T : ℝ≥0) (x : D (T : ℝ) ℝ) (u : ℝ≥0) : ℝ :=
  sSup (x '' {v | (v : ℝ) ≤ (min u T : ℝ≥0)})

/-- Prefix-only no-creeping event ([CurienKortchemski2014], l. 563–570). -/
def PrefixPureJump (T : ℝ≥0) (x : D (T : ℝ) ℝ) : Prop :=
  PureJumpOn (prefixSup T x) T

private theorem prefixSup_bddAbove (T : ℝ≥0) (x : D (T : ℝ) ℝ) (u : ℝ≥0) :
    BddAbove (Set.range (fun v : {v : Set.Icc (0 : ℝ) (T : ℝ) //
        (v : ℝ) ≤ (min u T : ℝ≥0)} => x v)) := by
  apply (isBounded_range x).bddAbove.mono
  rintro _ ⟨v, rfl⟩
  exact ⟨⟨v.1, v.1.2⟩, rfl⟩

private theorem prefixSup_eq_iSup (T : ℝ≥0) (x : D (T : ℝ) ℝ) (u : ℝ≥0) :
    prefixSup T x u = ⨆ v : {v : Set.Icc (0 : ℝ) (T : ℝ) //
        (v : ℝ) ≤ (min u T : ℝ≥0)}, x v := by
  rw [prefixSup]
  exact sSup_image'

private theorem prefixSup_restrict (f : DLoc) (t u : ℝ≥0) (hu : u ≤ t) :
    prefixSup t (DLoc.restrict t f) u = supRunning f u := by
  rw [prefixSup_eq_iSup]
  have : Nonempty {v : Set.Icc (0 : ℝ) (t : ℝ) //
      (v : ℝ) ≤ (min u t : ℝ≥0)} :=
    ⟨⟨⟨0, le_rfl, t.2⟩, by simp⟩⟩
  have hb := prefixSup_bddAbove t (DLoc.restrict t f) u
  apply le_antisymm
  · apply ciSup_le
    rintro ⟨⟨v, hv0, hvt⟩, hv⟩
    have hvR : v ≤ (u : ℝ) := by simpa only [min_eq_left hu] using hv
    have hvNN : (⟨v, hv0⟩ : ℝ≥0) ≤ u := by exact_mod_cast hvR
    exact eval_le_supRunning f hvNN
  · apply supRunning_le f u
    rintro ⟨v, hvu⟩
    let w : {w : Set.Icc (0 : ℝ) (t : ℝ) //
        (w : ℝ) ≤ (min u t : ℝ≥0)} :=
      ⟨⟨v, v.2, by exact_mod_cast hvu.trans hu⟩, by
        change (v : ℝ) ≤ ((min u t : ℝ≥0) : ℝ)
        rw [min_eq_left hu]
        change v ≤ u at hvu
        exact_mod_cast hvu⟩
    exact le_ciSup hb w

private theorem leftLim_prefixSup_restrict (f : DLoc) {t s : ℝ≥0} (hs : s ≤ t) :
    Function.leftLim (prefixSup t (DLoc.restrict t f)) s =
      Function.leftLim (supRunning f) s := by
  by_cases hs0 : s = 0
  · subst s
    rw [leftLim_eq_of_isBot isBot_zero, leftLim_eq_of_isBot isBot_zero,
      prefixSup_restrict f t 0 bot_le]
  have hspos : 0 < s := pos_iff_ne_zero.mpr hs0
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hspos⟩
  apply leftLim_eq_of_tendsto
  have hlim := (isCadlag_supRunning f).tendsto_nhdsLT_leftLim s
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (prefixSup_restrict f t u (hu.le.trans hs)).symm

/-- Exact locality of the supremum jump sum under restriction
([CurienKortchemski2014], l. 563–570). -/
theorem prefixPureJump_restrict_iff (f : DLoc) (t : ℝ≥0) :
    PrefixPureJump t (DLoc.restrict t f) ↔ PureJumpOn (supRunning f) t := by
  have hfun : (fun s : ℝ≥0 => if 0 < s ∧ s ≤ t then
      prefixSup t (DLoc.restrict t f) s -
        Function.leftLim (prefixSup t (DLoc.restrict t f)) s else 0) =
      (fun s : ℝ≥0 => if 0 < s ∧ s ≤ t then
        supRunning f s - Function.leftLim (supRunning f) s else 0) := by
    funext s
    by_cases hs : 0 < s ∧ s ≤ t
    · rw [ite_eq_left hs, ite_eq_left hs, prefixSup_restrict f t s hs.2,
        leftLim_prefixSup_restrict f hs.2]
    · rw [ite_eq_right hs, ite_eq_right hs]
  unfold PrefixPureJump PureJumpOn
  rw [hfun, prefixSup_restrict f t t le_rfl, prefixSup_restrict f t 0 bot_le]



private theorem measurable_leftLim_supRunning_uncurry :
    Measurable (fun p : DLoc × ℝ≥0 => Function.leftLim (supRunning p.1) p.2) := by
  have hlim (f : DLoc) (t : ℝ≥0) :
      Tendsto (fun n : ℕ => supRunning f (t - 1 / (n + 1 : ℝ≥0))) atTop
        (𝓝 (Function.leftLim (supRunning f) t)) := by
    by_cases ht : t = 0
    · simp only [ht, zero_tsub, leftLim_eq_of_isBot isBot_zero]
      exact tendsto_const_nhds
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
      apply ((isCadlag_supRunning f).tendsto_nhdsLT_leftLim t).comp
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Eventually.of_forall fun n => tsub_lt_self htpos (by positivity)⟩
      simpa only [tsub_zero] using (tendsto_const_nhds (x := t)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  apply measurable_of_tendsto_metrizable
    (fun n : ℕ => measurable_supRunning_uncurry.comp
      ((measurable_snd.sub measurable_const).prodMk measurable_fst))
  exact tendsto_pi_nhds.mpr fun p => hlim p.1 p.2

private noncomputable def supJump (f : DLoc) (T s : ℝ≥0) : ℝ :=
  if 0 < s ∧ s ≤ T then supRunning f s - Function.leftLim (supRunning f) s else 0

private theorem supJump_summable (f : DLoc) (T : ℝ≥0) : Summable (supJump f T) := by
  let F : StieltjesFunction ℝ≥0 := ⟨supRunning f, monotone_supRunning f, fun t =>
    continuousWithinAt_Ioi_iff_Ici.mp ((isCadlag_supRunning f).isRightContinuous t)⟩
  let μ := F.measure.restrict (Ioc 0 T)
  have hnonneg (s : ℝ≥0) : 0 ≤ supJump f T s := by
    by_cases hs : 0 < s ∧ s ≤ T
    · rw [supJump, ite_eq_left hs]
      exact sub_nonneg.mpr ((monotone_supRunning f).leftLim_le le_rfl)
    · rw [supJump, ite_eq_right hs]
  have hatom (s : ℝ≥0) : μ {s} = ENNReal.ofReal (supJump f T s) := by
    change F.measure.restrict (Ioc 0 T) {s} = _
    rw [Measure.restrict_apply (measurableSet_singleton s)]
    by_cases hs : 0 < s ∧ s ≤ T
    · rw [inter_eq_left.mpr (show ({s} : Set ℝ≥0) ⊆ Ioc 0 T from
        singleton_subset_iff.mpr hs), StieltjesFunction.measure_singleton,
        supJump, ite_eq_left hs]
    · have he : ({s} : Set ℝ≥0) ∩ Ioc 0 T = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_singleton_iff, mem_Ioc, mem_empty_iff_false,
          iff_false, not_and]
        rintro rfl
        exact fun h0 hT => hs ⟨h0, hT⟩
      rw [he, measure_empty, supJump, ite_eq_right hs, ENNReal.ofReal_zero]
  have hbound : (∑' s : ℝ≥0, ENNReal.ofReal (supJump f T s)) ≤
      ENNReal.ofReal (supRunning f T - supRunning f 0) := by
    have h := tsum_meas_le_meas_iUnion_of_disjoint μ (fun s : ℝ≥0 => measurableSet_singleton s)
      (fun i j hij => Set.disjoint_singleton.mpr hij)
    have htotal : μ univ = ENNReal.ofReal (supRunning f T - supRunning f 0) := by
      change F.measure.restrict (Ioc 0 T) univ = _
      rw [Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
    calc
      _ = ∑' s : ℝ≥0, μ {s} := by simp only [hatom]
      _ ≤ μ (⋃ s : ℝ≥0, {s}) := h
      _ ≤ μ univ := measure_mono (subset_univ _)
      _ = _ := htotal
  have hfin : (∑' s : ℝ≥0, ENNReal.ofReal (supJump f T s)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  simpa only [ENNReal.toReal_ofReal (hnonneg _)] using ENNReal.summable_toReal hfin


private theorem leftLim_supRunning_of_no_jump (f : DLoc) (s : ℝ≥0)
    (hs : Function.leftLim f.1 s = f.1 s) :
    Function.leftLim (supRunning f) s = supRunning f s := by
  by_cases hs0 : s = 0
  · subst s
    rw [leftLim_eq_of_isBot isBot_zero, supRunning_zero]
  have hspos : 0 < s := pos_iff_ne_zero.mpr hs0
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hspos⟩
  apply le_antisymm ((monotone_supRunning f).leftLim_le le_rfl)
  apply supRunning_le f s
  intro u
  by_cases hus : (u : ℝ≥0) = s
  · rw [show (u : ℝ≥0) = s from hus, ← hs]
    apply le_of_tendsto (f.2.tendsto_nhdsLT_leftLim s)
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (eval_le_supRunning f (u := v) (t := v) le_rfl).trans
      ((monotone_supRunning f).le_leftLim hv)
  · have hus' : (u : ℝ≥0) < s := lt_of_le_of_ne u.2 hus
    exact (eval_le_supRunning f (u := u) (t := u) le_rfl).trans
      ((monotone_supRunning f).le_leftLim hus')

private theorem measurable_supJump_uncurry (T : ℝ≥0) :
    Measurable (fun p : DLoc × ℝ≥0 => supJump p.1 T p.2) := by
  have hs : Measurable (fun p : DLoc × ℝ≥0 => (p.2 : ℝ)) :=
    measurable_coe_nnreal_real.comp measurable_snd
  have hset : MeasurableSet {p : DLoc × ℝ≥0 |
      0 < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ (T : ℝ)} :=
    (measurableSet_lt measurable_const hs).inter (measurableSet_le hs measurable_const)
  apply Measurable.ite hset
  · exact (measurable_supRunning_uncurry.comp
      (measurable_snd.prodMk measurable_fst)).sub measurable_leftLim_supRunning_uncurry
  · exact measurable_const

private def enumeratedSupJump (T : ℝ≥0) (n : ℕ) (f : DLoc) : ℝ :=
  if jumpCover n f ≠ ⊤ ∧ ∀ k < n, jumpCover k f ≠ jumpCover n f then
    supJump f T ((jumpCover n f).untopD 0) else 0

private theorem measurable_enumeratedSupJump (T : ℝ≥0) (n : ℕ) :
    Measurable (enumeratedSupJump T n) := by
  have hval : Measurable (fun f : DLoc => supJump f T ((jumpCover n f).untopD 0)) :=
    (measurable_supJump_uncurry T).comp
      (measurable_id.prodMk (measurable_jumpCover_untop n))
  have hfirst : MeasurableSet {f : DLoc | jumpCover n f ≠ ⊤ ∧
      ∀ k < n, jumpCover k f ≠ jumpCover n f} := by
    have hi : {f : DLoc | jumpCover n f ≠ ⊤ ∧
        ∀ k < n, jumpCover k f ≠ jumpCover n f} =
        {f : DLoc | jumpCover n f ≠ ⊤} ∩
          ⋂ k, ⋂ (_ : k < n), {f : DLoc | jumpCover k f ≠ jumpCover n f} := by
      ext f
      simp
    rw [hi]
    apply MeasurableSet.inter
    · exact (jumpCover_spec.1 n (measurableSet_singleton ⊤)).compl
    · exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (jumpCover_spec.1 k) (jumpCover_spec.1 n)).compl
  exact Measurable.ite hfirst hval measurable_const

private theorem enumeratedSupJump_hasSum (f : DLoc) (T : ℝ≥0) :
    HasSum (fun n => enumeratedSupJump T n f) (∑' s : ℝ≥0, supJump f T s) := by
  let F : ℝ≥0 → ℝ := supJump f T
  let E : ℕ → ℝ := fun n => enumeratedSupJump T n f
  let τ : ℕ → ℝ≥0 := fun n => (jumpCover n f).untopD 0
  let φ : Function.support E → ℝ≥0 := fun n => τ n
  have hfirst {n : ℕ} (hn : E n ≠ 0) : jumpCover n f ≠ ⊤ ∧
      ∀ k < n, jumpCover k f ≠ jumpCover n f := by
    by_contra h
    apply hn
    simp only [E, enumeratedSupJump, ite_eq_right h]
  have hval {n : ℕ} (hn : E n ≠ 0) : E n = F (τ n) := by
    exact ite_eq_left (hfirst hn)
  have hinj : Function.Injective φ := by
    intro n m heq
    have hn := hfirst n.2
    have hm := hfirst m.2
    have hnn : τ n = τ m := heq
    have hcast (k : ℕ) (hk : jumpCover k f ≠ ⊤) :
        jumpCover k f = ((τ k : ℝ≥0) : WithTop ℝ≥0) := by
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hk
      have ht : (jumpCover k f).untopD 0 = u := by rw [← hu]; rfl
      change jumpCover k f = (((jumpCover k f).untopD 0 : ℝ≥0) : WithTop ℝ≥0)
      rw [ht]
      exact hu.symm
    have hnt : jumpCover n f = jumpCover m f :=
      (hcast n hn.1).trans ((congrArg (fun u : ℝ≥0 => (u : WithTop ℝ≥0)) hnn).trans
        (hcast m hm.1).symm)
    by_contra hnm
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · exact hm.2 n hlt hnt
    · exact hn.2 m hgt hnt.symm
  have hcover : Function.support F ⊆ Set.range φ := by
    intro s hs
    have hwin : 0 < s ∧ s ≤ T := by
      by_contra h
      exact hs (by simp only [F, supJump, ite_eq_right h])
    have hjump : f.1 s ≠ Function.leftLim f.1 s := by
      intro h
      apply hs
      change supJump f T s = 0
      rw [supJump, ite_eq_left hwin, leftLim_supRunning_of_no_jump f s h.symm, sub_self]
    obtain ⟨n₀, hn₀⟩ := jumpCover_spec.2.2 f s hwin.1 hjump
    have hex : ∃ k, jumpCover k f = (s : WithTop ℝ≥0) := ⟨n₀, hn₀⟩
    let n := Nat.find hex
    have hn : jumpCover n f = (s : WithTop ℝ≥0) := Nat.find_spec hex
    have hδ : jumpCover n f ≠ ⊤ := by rw [hn]; exact WithTop.coe_ne_top
    have hτ : τ n = s := by simp only [τ, hn, WithTop.untopD_coe]
    have hfirstn : ∀ k < n, jumpCover k f ≠ jumpCover n f := by
      intro k hk heq
      exact Nat.find_min hex hk (heq.trans hn)
    have hEn : E n = F s := by
      calc
        E n = supJump f T ((jumpCover n f).untopD 0) := ite_eq_left ⟨hδ, hfirstn⟩
        _ = F s := by rw [show (jumpCover n f).untopD 0 = s from hτ]
    refine ⟨⟨n, ?_⟩, ?_⟩
    · intro hzero
      exact hs (hEn ▸ hzero)
    · exact hτ
  apply (hasSum_iff_hasSum_of_ne_zero_bij φ hinj hcover (fun n => (hval n.2).symm)).mp
  exact (supJump_summable f T).hasSum

private theorem measurableSet_pureJump_supRunning (T : ℝ≥0) :
    MeasurableSet {f : DLoc | PureJumpOn (supRunning f) T} := by
  have heq : {f : DLoc | PureJumpOn (supRunning f) T} =
      {f : DLoc | (∑' n : ℕ, enumeratedSupJump T n f) =
        supRunning f T - supRunning f 0} := by
    have hsum (f : DLoc) : (∑' n : ℕ, enumeratedSupJump T n f) =
        ∑' s : ℝ≥0, supJump f T s := (enumeratedSupJump_hasSum f T).tsum_eq
    ext f
    change PureJumpOn (supRunning f) T ↔
      (∑' n : ℕ, enumeratedSupJump T n f) = supRunning f T - supRunning f 0
    rw [hsum f]
    change HasSum (supJump f T) _ ↔ _
    exact (supJump_summable f T).hasSum_iff
  rw [heq]
  apply measurableSet_eq_fun
  · exact Measurable.tsum fun n => measurable_enumeratedSupJump T n
  · exact (measurable_supRunning T).sub (measurable_supRunning 0)

private noncomputable def extendPathTransport (T : ℝ≥0) (f : D (T : ℝ) ℝ) : DLoc := by
  let κ : ℝ≥0 → Set.Icc (0 : ℝ) (T : ℝ) := fun u =>
    ⟨min (u : ℝ) T, le_min u.2 T.2, min_le_right _ _⟩
  have hκ : Continuous κ := Continuous.subtype_mk
    (continuous_subtype_val.min continuous_const) fun u => ⟨le_min u.2 T.2, min_le_right _ _⟩
  refine ⟨fun u => f (κ u), ?_⟩
  constructor
  · intro t
    by_cases ht : (t : ℝ) < T
    · have hmap : MapsTo κ (Set.Ioi t) (Set.Ioi (κ t)) := by
        intro u hu
        change (t : ℝ) < (u : ℝ) at hu
        change (κ t : ℝ) < (κ u : ℝ)
        simp only [κ, min_eq_left ht.le]
        exact (lt_min_iff.mpr ⟨hu, ht⟩)
      exact f.2.isRightContinuous (κ t) |>.comp
        hκ.continuousAt.continuousWithinAt hmap
    · have htT : T ≤ (t : ℝ) := le_of_not_gt ht
      have hconst : ∀ u ∈ Set.Ioi t, κ u = κ t := by
        intro u hu
        change (t : ℝ) < (u : ℝ) at hu
        apply Subtype.ext
        simp [κ, min_eq_right htT, min_eq_right (htT.trans hu.le)]
      exact tendsto_nhdsWithin_congr (fun u hu => congrArg f (hconst u hu).symm)
        tendsto_const_nhds
  · intro t
    by_cases ht : (t : ℝ) ≤ T
    · have hmap : MapsTo κ (Set.Iio t) (Set.Iio (κ t)) := by
        intro u hu
        change (u : ℝ) < (t : ℝ) at hu
        have huT : (u : ℝ) ≤ T := hu.le.trans ht
        change (κ u : ℝ) < (κ t : ℝ)
        simp only [κ, min_eq_left huT, min_eq_left ht]
        exact hu
      obtain ⟨l, hl⟩ := f.2.tendsto_nhdsLT (κ t)
      have hκleft : Tendsto κ (𝓝[Set.Iio t] t) (𝓝[Set.Iio (κ t)] (κ t)) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨tendsto_nhdsWithin_of_tendsto_nhds hκ.continuousAt, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact hmap hu
      exact ⟨l, hl.comp hκleft⟩
    · have htT : T < t := by exact_mod_cast (lt_of_not_ge ht)
      have hev : ∀ᶠ u in 𝓝[Set.Iio t] t, T < u :=
        (eventually_gt_nhds htT).filter_mono nhdsWithin_le_nhds
      have hconst : ∀ u : ℝ≥0, T < u → κ u = κ t := by
        intro u hu
        apply Subtype.ext
        have hu' : (T : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.le
        simp [κ, min_eq_right hu', min_eq_right (show (T : ℝ) ≤ (t : ℝ) from htT.le)]
      have hfg : (fun u : ℝ≥0 => f (κ u)) =ᶠ[𝓝[Set.Iio t] t]
          fun _ => f (κ t) := by
        filter_upwards [hev] with u hu
        exact congrArg f (hconst u hu)
      exact ⟨f (κ t), (tendsto_congr' hfg).2 tendsto_const_nhds⟩

private theorem restrict_extendPathTransport (T : ℝ≥0) (x : D (T : ℝ) ℝ) :
    DLoc.restrict T (extendPathTransport T x) = x := by
  ext v
  change x ⟨min (v : ℝ) T, le_min v.2.1 T.2, min_le_right _ _⟩ = x v
  congr 1
  apply Subtype.ext
  exact min_eq_left v.2.2

private theorem measurable_extendPathTransport (T : ℝ≥0) :
    Measurable (extendPathTransport T) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap _ (⨆ u : ℝ≥0,
    MeasurableSpace.comap (DLoc.eval u) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro u
  rw [MeasurableSpace.comap_comp]
  exact (measurable_eval (T := (T : ℝ))
    ⟨min (u : ℝ) T, le_min u.2 T.2, min_le_right _ _⟩).comap_le

/-- Measurability of the prefix event needed for law transport
([CurienKortchemski2014], l. 563–570). -/
theorem measurableSet_prefixPureJump (t : ℝ≥0) :
    MeasurableSet {x : D (t : ℝ) ℝ | PrefixPureJump t x} := by
  have heq : {x : D (t : ℝ) ℝ | PrefixPureJump t x} =
      extendPathTransport t ⁻¹' {f : DLoc | PureJumpOn (supRunning f) t} := by
    ext x
    change PrefixPureJump t x ↔ PureJumpOn (supRunning (extendPathTransport t x)) t
    calc
      _ ↔ PrefixPureJump t (DLoc.restrict t (extendPathTransport t x)) := by
        rw [restrict_extendPathTransport]
      _ ↔ _ := prefixPureJump_restrict_iff _ t
  rw [heq]
  exact measurable_extendPathTransport t (measurableSet_pureJump_supRunning t)

private theorem ancestralResidual_eq_reversed_jump (f : DLoc) {t u : ℝ≥0}
    (ht : 0 < t) (hu : 0 < u) (hut : u ≤ t)
    (hf : ∀ r, Function.leftLim f.1 r ≤ f.1 r) :
    ancestralResidual f t (((t - u : ℝ≥0) : ℝ)) =
      supRunning (reversedAt t f) u -
        Function.leftLim (supRunning (reversedAt t f)) u := by
  by_cases heq : u = t
  · subst u
    rw [tsub_self]
    have hz : ancestralResidual f t 0 = 0 := ancestralResidual_off_window f t 0
      (fun h => lt_irrefl _ h.1)
    have hsleft := leftLim_supRunning_reversedAt f (s := 0) ht hf
    have hsval := supRunning_reversedAt_window f (s := 0) (show 0 ≤ t from bot_le) hf
      (leftLim_eq_of_isBot (a := (0 : ℝ≥0)) isBot_zero)
    simp only [tsub_zero] at hsleft hsval
    rw [NNReal.coe_zero, hz, hsval, hsleft]
    ring
  have hut' : u < t := lt_of_le_of_ne hut heq
  have hst : t - u < t := tsub_lt_self ht hu
  have hstle : t - u ≤ t := tsub_le_self
  have hspos : 0 < t - u := tsub_pos_iff_lt.mpr hut' 
  have hsval := supRunning_reversedAt_window_left f (s := t - u) hstle hf
  have hsleft := leftLim_supRunning_reversedAt f hst hf
  simp only [tsub_tsub_cancel_of_le hut] at hsval hsleft
  classical
  rw [ancestralResidual, Real.toNNReal_coe]
  by_cases ha : Ancestral f (t - u) t
  · rw [ite_eq_left ⟨show 0 < ((t - u : ℝ≥0) : ℝ) by exact_mod_cast hspos,
      show ((t - u : ℝ≥0) : ℝ) ≤ (t : ℝ) by exact_mod_cast hstle, ha⟩,
      hsval, hsleft, min_eq_left ha.2]
    ring
  · have hlt : futureInf f t (t - u) < Function.leftLim f.1 (t - u) :=
      lt_of_not_ge (fun hle => ha ⟨hstle, hle⟩)
    rw [ite_eq_right (fun h => ha h.2.2), hsval, hsleft, min_eq_right hlt.le]
    ring

/-- Deterministic reversal bridge, with possible initial reversed value
Δf(t) handled separately; no continuity-at-t premise ([CurienKortchemski2014], l. 563–570). -/
theorem countablySupported_of_reversed_pureJump (f : DLoc) (t : ℝ≥0)
    (hf : ∀ s, Function.leftLim f.1 s ≤ f.1 s)
    (hp : PureJumpOn (supRunning (reversedAt t f)) t) :
    IsCountablySupported (futureInfSource f t) := by
  by_cases ht0 : t = 0
  · subst t
    exact ⟨∅, Set.countable_empty, by simp [futureInfSource]⟩
  have ht : 0 < t := pos_iff_ne_zero.mpr ht0
  let g : ℝ≥0 → ℝ := supRunning (reversedAt t f)
  let J : ℝ≥0 → ℝ := fun u =>
    if 0 < u ∧ u ≤ t then g u - Function.leftLim g u else 0
  let R : ℝ≥0 → ℝ := fun s => ancestralResidual f t (s : ℝ)
  let R' : ℝ≥0 → ℝ := fun s => if s < t then R s else 0
  have hpJ : HasSum J (g t - g 0) := hp
  have hJ {u : ℝ≥0} (hu : J u ≠ 0) : 0 < u ∧ u ≤ t := by
    by_contra h
    exact hu (by simp only [J, ite_eq_right h])
  let φ : Function.support J → ℝ≥0 := fun u => t - u
  have hinj : Function.Injective φ := by
    intro u v heq
    apply Subtype.ext
    change t - (u : ℝ≥0) = t - (v : ℝ≥0) at heq
    calc
      (u : ℝ≥0) = t - (t - u) := (tsub_tsub_cancel_of_le (hJ u.2).2).symm
      _ = t - (t - v) := by rw [heq]
      _ = v := tsub_tsub_cancel_of_le (hJ v.2).2
  have hgeom (u : ℝ≥0) (hu : 0 < u) (hut : u ≤ t) :
      R' (t - u) = J u := by
    rw [show R' (t - u) = R (t - u) from
      ite_eq_left (tsub_lt_self ht hu)]
    change ancestralResidual f t (((t - u : ℝ≥0) : ℝ)) = J u
    rw [ancestralResidual_eq_reversed_jump f ht hu hut hf]
    dsimp only [J, g]
    exact (ite_eq_left (show 0 < u ∧ u ≤ t from ⟨hu, hut⟩)).symm
  have hcover : Function.support R' ⊆ Set.range φ := by
    intro s hs
    have hslt : s < t := by
      by_contra h
      exact hs (by simp only [R', ite_eq_right h])
    have hstle : s ≤ t := hslt.le
    have hu : 0 < t - s := tsub_pos_iff_lt.mpr hslt
    have hJnz : J (t - s) ≠ 0 := by
      rw [← hgeom (t - s) hu tsub_le_self, tsub_tsub_cancel_of_le hstle]
      exact hs
    refine ⟨⟨t - s, hJnz⟩, ?_⟩
    dsimp only [φ]
    exact tsub_tsub_cancel_of_le hstle
  have hpre : HasSum R' (g t - g 0) := by
    apply (hasSum_iff_hasSum_of_ne_zero_bij φ hinj hcover
      (fun u => hgeom u (hJ u.2).1 (hJ u.2).2)).mpr
    exact hpJ
  have hterm : HasSum (fun s : ℝ≥0 => if s = t then R s else 0) (R t) := by
    apply (hasSum_ite_eq t (R t)).congr_fun
    intro s
    split_ifs with h
    · rw [h]
    · rfl
  have hsum : HasSum R ((g t - g 0) + R t) := by
    apply (hpre.add hterm).congr_fun
    intro s
    rcases lt_trichotomy s t with h | h | h
    · simp only [R', ite_eq_left h, ite_eq_right h.ne, add_zero]
    · subst s
      simp [R']
    · have hs : R s = 0 := by
        apply ancestralResidual_off_window
        intro hwin
        have : (t : ℝ) < (s : ℝ) := by exact_mod_cast h
        exact (not_le_of_gt this) hwin.2
      simp only [R', ite_eq_right (not_lt_of_ge h.le), ite_eq_right h.ne',
        zero_add, hs]
  have hg0 : g 0 = f.1 t - Function.leftLim f.1 t := by
    change supRunning (reversedAt t f) 0 = _
    rw [supRunning_zero, reversedAt_apply]
    simp [reversedPath]
  have hgt : g t = f.1 t - futureInf f t 0 := by
    change supRunning (reversedAt t f) t = _
    have hs0 : Function.leftLim f.1 0 = f.1 0 := leftLim_eq_of_isBot isBot_zero
    simpa only [tsub_zero] using supRunning_reversedAt_window f (show 0 ≤ t from bot_le) hf hs0
  have hrt : R t = f.1 t - Function.leftLim f.1 t := by
    rw [show R t = max (f.1 t - Function.leftLim f.1 t) 0 from
      (ancestralResidual_endpoints f t ht).2, max_eq_left (sub_nonneg.mpr (hf t))]
  have hfinal : (g t - g 0) + R t = f.1 t - futureInf f t 0 := by
    rw [hg0, hgt, hrt]
    ring
  rw [hfinal] at hsum
  have hreal : HasSum (ancestralResidual f t) (f.1 t - futureInf f t 0) := by
    apply (Subtype.val_injective.hasSum_iff
      (f := ancestralResidual f t) (a := f.1 t - futureInf f t 0) ?_).mp hsum
    intro s hs
    apply ancestralResidual_off_window
    intro hwin
    apply hs
    exact ⟨⟨s, hwin.1.le⟩, rfl⟩
  exact (exhaustionDefect_eq_zero_iff f t).mp
    ((exhaustsAt_iff_defect_eq_zero f t).mp hreal)



/-- General positive affine change of clock and space, based at f(a).
No law is chosen here ([CurienKortchemski2014], l. 576–582). -/
def affinePath (f : DLoc) (a b : ℝ≥0) (hb : 0 < b) (c : ℝ) : DLoc :=
  ⟨fun u => c * (f.1 (a + b * u) - f.1 a), by
  let q : ℝ≥0 → ℝ≥0 := fun u => a + b * u
  have hq : Continuous q := by fun_prop
  have hqmono : StrictMono q := fun u v huv => by
    simpa only [q, add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left huv hb) a
  have hspace : Continuous (fun x : ℝ => c * (x - f.1 a)) := by fun_prop
  constructor
  · intro u
    have hqu : Tendsto q (𝓝[>] u) (𝓝[>] (q u)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hq.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact hqmono hv
    exact hspace.continuousAt.comp_continuousWithinAt
      (f.2.isRightContinuous (q u) |>.comp hq.continuousAt.continuousWithinAt
        (fun v hv => hqmono hv))
  · intro u
    have hqu : Tendsto q (𝓝[<] u) (𝓝[<] (q u)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hq.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact hqmono hv
    obtain ⟨l, hl⟩ := f.2.tendsto_nhdsLT (q u)
    exact ⟨c * (l - f.1 a), hspace.continuousAt.tendsto.comp (hl.comp hqu)⟩⟩

private theorem futureInf_affinePath (f : DLoc) (a b : ℝ≥0) (hb : 0 < b)
    (c : ℝ) (hc : 0 < c) {u t : ℝ≥0} (hut : u ≤ t) :
    futureInf (affinePath f a b hb c) t u =
      c * (futureInf f (a + b * t) (a + b * u) - f.1 a) := by
  have hqmono : Monotone (fun w : ℝ≥0 => a + b * w) := fun _ _ h => by
    simpa only [add_comm] using add_le_add_left (mul_le_mul_of_nonneg_left h hb.le) a
  have hqt : a + b * u ≤ a + b * t := hqmono hut
  have hlow : c * (futureInf f (a + b * t) (a + b * u) - f.1 a) ≤
      futureInf (affinePath f a b hb c) t u := by
    let : Nonempty (Icc (min u t) t) := ⟨⟨t, min_le_right _ _, le_rfl⟩⟩
    apply le_ciInf
    intro w
    have hwlo : u ≤ (w : ℝ≥0) := by simpa only [min_eq_left hut] using w.2.1
    have hw : a + b * (w : ℝ≥0) ∈ Icc (min (a + b * u) (a + b * t)) (a + b * t) := by
      rw [min_eq_left hqt]
      exact ⟨hqmono hwlo, hqmono w.2.2⟩
    have hineq := futureInf_le_eval f (a + b * t) (a + b * u) (a + b * w) hw
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hineq (f.1 a)) hc.le
  have hupp : futureInf (affinePath f a b hb c) t u / c + f.1 a ≤
      futureInf f (a + b * t) (a + b * u) := by
    let : Nonempty (Icc (min (a + b * u) (a + b * t)) (a + b * t)) :=
      ⟨⟨a + b * t, min_le_right _ _, le_rfl⟩⟩
    apply le_ciInf
    intro v
    have hav : a ≤ (v : ℝ≥0) := by
      have hlowe : a + b * u ≤ (v : ℝ≥0) := by
        simpa only [min_eq_left hqt] using v.2.1
      exact (le_add_of_nonneg_right (mul_nonneg hb.le bot_le)).trans hlowe
    have hvlow : a + b * u ≤ (v : ℝ≥0) := by
      simpa only [min_eq_left hqt] using v.2.1
    let w : ℝ≥0 := ((v : ℝ≥0) - a) / b
    have hwlo : u ≤ w := by
      apply (le_div_iff₀ hb).mpr
      calc
        u * b = a + b * u - a := by simp [mul_comm]
        _ ≤ (v : ℝ≥0) - a := tsub_le_tsub_right hvlow a
    have hwupper : w ≤ t := by
      apply (div_le_iff₀ hb).mpr
      calc
        (v : ℝ≥0) - a ≤ (a + b * t) - a := tsub_le_tsub_right v.2.2 a
        _ = t * b := by simp [mul_comm]
    have hqw : a + b * w = (v : ℝ≥0) := by
      dsimp only [w]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hb.ne', add_tsub_cancel_of_le hav]
    have heval := futureInf_le_eval (affinePath f a b hb c) t u w
      ⟨(min_le_left u t).trans hwlo, hwupper⟩
    change futureInf (affinePath f a b hb c) t u ≤ c * (f.1 (a + b * w) - f.1 a) at heval
    rw [hqw] at heval
    have hd : futureInf (affinePath f a b hb c) t u / c ≤ f.1 v - f.1 a := by
      apply (div_le_iff₀ hc).mpr
      simpa only [mul_comm] using heval
    linarith only [hd]
  have hdiv : futureInf (affinePath f a b hb c) t u / c ≤
      futureInf f (a + b * t) (a + b * u) - f.1 a := by
    linarith only [hupp]
  apply le_antisymm
  · have h := (div_le_iff₀ hc).mp hdiv
    simpa only [mul_comm] using h
  · exact hlow


private theorem explorationStieltjes_affinePath (f : DLoc) (a b : ℝ≥0) (hb : 0 < b)
    (c : ℝ) (hc : 0 < c) (t x : ℝ) (hx : x ∈ Icc 0 (t : ℝ)) :
    explorationStieltjes (affinePath f a b hb c) t.toNNReal x =
      c * (explorationStieltjes f (a + b * t.toNNReal) ((a : ℝ) + b * x) - f.1 a) := by
  have hF (g : DLoc) (v : ℝ≥0) (y : ℝ) :
      explorationStieltjes g v y = futureInf g v y.toNNReal := by
    simp only [explorationStieltjes, dite_eq_left (explorationStieltjes_spec g v), futureInfFun]
  have hxt : x.toNNReal ≤ t.toNNReal := Real.toNNReal_mono hx.2
  have htime : ((a : ℝ) + b * x).toNNReal = a + b * x.toNNReal := by
    apply NNReal.eq
    calc
      ((((a : ℝ) + b * x).toNNReal : ℝ≥0) : ℝ) = (a : ℝ) + b * x :=
        Real.coe_toNNReal _ (add_nonneg a.2 (mul_nonneg b.2 hx.1))
      _ = ((a + b * x.toNNReal : ℝ≥0) : ℝ) := by
        simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal x hx.1]
  rw [hF, hF, futureInf_affinePath f a b hb c hc hxt, htime]

/-- Exact source restriction/pushforward formula; the cut's zero atom is
excluded and its terminal atom retained ([CurienKortchemski2014], l. 576–582). -/
theorem futureInfSource_affine (f : DLoc) (a b : ℝ≥0) (hb : 0 < b)
    (c : ℝ) (hc : 0 < c) (t : ℝ≥0) :
    futureInfSource (affinePath f a b hb c) t = ENNReal.ofReal c •
      (((futureInfSource f (a + b * t)).restrict
        (Ioc (a : ℝ) ((a + b * t : ℝ≥0) : ℝ))).map
          (fun s : ℝ => (s - (a : ℝ)) / (b : ℝ))) := by
  let F := explorationStieltjes f (a + b * t)
  let G := explorationStieltjes (affinePath f a b hb c) t
  let h : ℝ → ℝ := fun s => (s - (a : ℝ)) / (b : ℝ)
  have hh : Measurable h := measurable_id.sub measurable_const |>.div measurable_const
  change G.measure.restrict (Ioc 0 (t : ℝ)) = ENNReal.ofReal c •
    (((F.measure.restrict (Ioc 0 ((a + b * t : ℝ≥0) : ℝ))).restrict
      (Ioc (a : ℝ) ((a + b * t : ℝ≥0) : ℝ))).map h)
  have hinter : Ioc (a : ℝ) ((a + b * t : ℝ≥0) : ℝ) ∩
      Ioc 0 ((a + b * t : ℝ≥0) : ℝ) =
      Ioc (a : ℝ) ((a + b * t : ℝ≥0) : ℝ) :=
    inter_eq_left.mpr (fun x hx => ⟨a.2.trans_lt hx.1, hx.2⟩)
  rw [Measure.restrict_restrict measurableSet_Ioc, hinter]
  let _ : IsFiniteMeasure (G.measure.restrict (Ioc 0 (t : ℝ))) := ⟨by
    rw [Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure (F.measure.restrict
    (Ioc (a : ℝ) ((a + b * t : ℝ≥0) : ℝ))) := ⟨by
    rw [Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  apply Measure.ext_of_Iic
  intro z
  rw [Measure.smul_apply, Measure.map_apply hh measurableSet_Iic,
    Measure.restrict_apply (hh measurableSet_Iic)]
  rw [Measure.restrict_apply measurableSet_Iic]
  by_cases hz : 0 < z
  · let x := min z (t : ℝ)
    have hx : x ∈ Icc 0 (t : ℝ) := ⟨le_min hz.le t.2, min_le_right _ _⟩
    have hleft : Iic z ∩ Ioc 0 (t : ℝ) = Ioc 0 x := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, x, le_min_iff]
      constructor
      · rintro ⟨hzy, hy0, hyt⟩
        exact ⟨hy0, hzy, hyt⟩
      · rintro ⟨hy0, hyz, hyt⟩
        exact ⟨hyz, hy0, hyt⟩
    have hright : h ⁻¹' Iic z ∩ Ioc (a : ℝ) ((a + b * t : ℝ≥0) : ℝ) =
        Ioc (a : ℝ) ((a : ℝ) + b * x) := by
      have hxc : (a : ℝ) + b * x = min ((a : ℝ) + b * z) ((a + b * t : ℝ≥0) : ℝ) := by
        dsimp only [x]
        by_cases hzt : z ≤ (t : ℝ)
        · have hle : (a : ℝ) + b * z ≤ ((a + b * t : ℝ≥0) : ℝ) := by
            have hprod := mul_le_mul_of_nonneg_left hzt b.2
            calc
              (a : ℝ) + b * z ≤ (a : ℝ) + b * t := add_le_add le_rfl hprod
              _ = ((a + b * t : ℝ≥0) : ℝ) := by rfl
          rw [min_eq_left hzt, min_eq_left hle]
        · have hle' : (t : ℝ) ≤ z := le_of_not_ge hzt
          have hle : ((a + b * t : ℝ≥0) : ℝ) ≤ (a : ℝ) + b * z := by
            have hprod := mul_le_mul_of_nonneg_left hle' b.2
            calc
              ((a + b * t : ℝ≥0) : ℝ) = (a : ℝ) + b * t := by rfl
              _ ≤ _ := add_le_add le_rfl hprod
          rw [min_eq_right hle', min_eq_right hle]
          rfl
      rw [hxc]
      ext y
      change (((y - (a : ℝ)) / (b : ℝ) ≤ z ∧ (a : ℝ) < y ∧
        y ≤ ((a + b * t : ℝ≥0) : ℝ)) ↔
        ((a : ℝ) < y ∧ y ≤ min ((a : ℝ) + b * z) ((a + b * t : ℝ≥0) : ℝ)))
      constructor
      · rintro ⟨hyz, hay, hy0t⟩
        have hprod := (div_le_iff₀ (show 0 < (b : ℝ) by exact_mod_cast hb)).mp hyz
        have hzy : y ≤ (a : ℝ) + b * z := by linarith only [hprod]
        exact ⟨hay, le_min_iff.mpr ⟨hzy, hy0t⟩⟩
      · rintro ⟨hay, hmin⟩
        obtain ⟨hyd1, hyd2⟩ := le_min_iff.mp hmin
        refine ⟨?_, hay, hyd2⟩
        apply (div_le_iff₀ (show 0 < (b : ℝ) by exact_mod_cast hb)).mpr
        linarith only [hyd1]
    rw [hleft, hright, G.measure_Ioc, F.measure_Ioc]
    have hG := explorationStieltjes_affinePath f a b hb c hc t x hx
    have hG0 := explorationStieltjes_affinePath f a b hb c hc t 0 ⟨le_rfl, t.2⟩
    have hG' : G x = c * (F ((a : ℝ) + b * x) - f.1 a) := by
      simpa only [G, F, Real.toNNReal_coe] using hG
    have hG0' : G 0 = c * (F ((a : ℝ) + b * 0) - f.1 a) := by
      simpa only [G, F, Real.toNNReal_coe] using hG0
    rw [hG', hG0']
    simp only [mul_zero, add_zero]
    rw [smul_eq_mul, ← ENNReal.ofReal_mul hc.le]
    congr 1
    ring
  · have hleft : Iic z ∩ Ioc 0 (t : ℝ) = ∅ := by
      ext y
      change ((y ≤ z ∧ 0 < y ∧ y ≤ (t : ℝ)) ↔ False)
      exact ⟨fun hy => hz (hy.2.1.trans_le hy.1), False.elim⟩
    have hright : h ⁻¹' Iic z ∩ Ioc (a : ℝ) ((a + b * t : ℝ≥0) : ℝ) = ∅ := by
      ext y
      change ((h y ≤ z ∧ (a : ℝ) < y ∧ y ≤ ((a + b * t : ℝ≥0) : ℝ)) ↔ False)
      exact ⟨fun hy => hz ((div_pos (sub_pos.mpr hy.2.1)
        (show 0 < (b : ℝ) by exact_mod_cast hb)).trans_le hy.1), False.elim⟩
    rw [hleft, hright, measure_empty, measure_empty, smul_zero]

private theorem isCountablySupported_restrict {μ : Measure ℝ} {E : Set ℝ}
    (_hE : MeasurableSet E) (hμ : IsCountablySupported μ) :
    IsCountablySupported (μ.restrict E) := by
  obtain ⟨A, hA, hzero⟩ := hμ
  refine ⟨A, hA, ?_⟩
  rw [Measure.restrict_apply hA.measurableSet.compl]
  exact measure_mono_null (inter_subset_left) hzero

private theorem isCountablySupported_map_iff {h : ℝ → ℝ} (hm : Measurable h)
    (hi : Function.Injective h) (μ : Measure ℝ) :
    IsCountablySupported (μ.map h) ↔ IsCountablySupported μ := by
  constructor
  · rintro ⟨A, hA, hzero⟩
    refine ⟨h ⁻¹' A, hA.preimage hi, ?_⟩
    calc
      μ (h ⁻¹' A)ᶜ = μ (h ⁻¹' Aᶜ) := by rw [preimage_compl]
      _ = (μ.map h) Aᶜ := (Measure.map_apply hm hA.measurableSet.compl).symm
      _ = 0 := hzero
  · rintro ⟨A, hA, hzero⟩
    refine ⟨h '' A, hA.image h, ?_⟩
    rw [Measure.map_apply hm (hA.image h).measurableSet.compl, preimage_compl,
      preimage_image_eq A hi, hzero]

private theorem isCountablySupported_smul_iff {r : ℝ≥0∞} (hr : r ≠ 0) (μ : Measure ℝ) :
    IsCountablySupported (r • μ) ↔ IsCountablySupported μ := by
  constructor
  · rintro ⟨A, hA, hzero⟩
    refine ⟨A, hA, ?_⟩
    rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hzero
    exact hzero.resolve_left hr
  · rintro ⟨A, hA, hzero⟩
    exact ⟨A, hA, by simp only [Measure.smul_apply, hzero, smul_zero]⟩

private theorem futureInf_congr_restrict {f g : DLoc} {t : ℝ≥0}
    (h : DLoc.restrict t f = DLoc.restrict t g) (s : ℝ≥0) :
    futureInf f t s = futureInf g t s := by
  unfold futureInf
  congr 1
  funext r
  have hr : ((r : ℝ≥0) : ℝ) ≤ (t : ℝ) := by exact_mod_cast r.2.2
  exact congrArg (fun x : D (t : ℝ) ℝ => x ⟨(r : ℝ), (r : ℝ≥0).2, hr⟩) h

private theorem futureInfSource_congr_restrict {f g : DLoc} {t : ℝ≥0}
    (h : DLoc.restrict t f = DLoc.restrict t g) :
    futureInfSource f t = futureInfSource g t := by
  have hSt : explorationStieltjes f t = explorationStieltjes g t := by
    apply StieltjesFunction.ext
    intro x
    simp only [explorationStieltjes, dite_eq_left (explorationStieltjes_spec f t),
      dite_eq_left (explorationStieltjes_spec g t), futureInfFun]
    exact futureInf_congr_restrict h x.toNNReal
  unfold futureInfSource
  rw [hSt]

private theorem futureInfSource_zero_of_lifetime_le (e : Excursion) {t : ℝ≥0}
    (ht : e.lifetime ≤ t) : futureInfSource e.path t = 0 := by
  have hF : explorationStieltjes e.path t = 0 := by
    apply StieltjesFunction.ext
    intro x
    simp only [explorationStieltjes, dite_eq_left (explorationStieltjes_spec e.path t),
      futureInfFun, StieltjesFunction.zero_apply]
    apply le_antisymm
    · by_cases hx : x.toNNReal ≤ t
      · have hev := futureInf_le_eval e.path t x.toNNReal (max x.toNNReal e.lifetime)
          ⟨(min_le_left _ _).trans (le_max_left _ _), max_le hx ht⟩
        have hz : e.path.1 (max x.toNNReal e.lifetime) = 0 :=
          e.2.2.2 _ (le_max_right _ _)
        rw [hz] at hev
        exact hev
      · have hev := futureInf_le_eval e.path t x.toNNReal t
          ⟨by simp [min_eq_right (le_of_not_ge hx)], le_rfl⟩
        have hz : e.path.1 t = 0 := e.2.2.2 _ ht
        rw [hz] at hev
        exact hev
    · let : Nonempty (Icc (min x.toNNReal t) t) := ⟨⟨t, min_le_right _ _, le_rfl⟩⟩
      exact le_ciInf fun r => e.2.2.1 r
  unfold futureInfSource
  rw [hF]
  simp

/-- Every valid excursion cut inherits simultaneous countable concentration;
cutValid explicitly fixes the base and return value ([CurienKortchemski2014], l. 576–580). -/
theorem countablySupported_excursionCut (f : DLoc) {g d : ℝ≥0}
    (hcut : cutValid g d f)
    (ha : ∀ t, IsCountablySupported (futureInfSource f t)) :
    ∀ t, IsCountablySupported (futureInfSource (excursionCut g d f).path t) := by
  let e := excursionCut g d f
  intro t
  by_cases ht : t ≤ e.lifetime
  · have hgd : g + t ≤ d := by
      have ht' : t ≤ d - g := by simpa only [e, excursionCut_lifetime hcut] using ht
      simpa only [add_comm] using (le_tsub_iff_right hcut.1.le).mp ht'
    have hpath : DLoc.restrict t e.path = DLoc.restrict t (affinePath f g 1 zero_lt_one 1) := by
      apply BGW.Skorokhod.ext
      intro v
      let w : ℝ≥0 := ⟨(v : ℝ), v.2.1⟩
      change e.path.1 w = 1 * (f.1 (g + 1 * w) - f.1 g)
      rw [excursionCut_eval hcut w]
      have hv : g + w ≤ d := by
        have hw : w ≤ t := by exact_mod_cast v.2.2
        exact (add_le_add_right hw g).trans hgd
      simp only [min_eq_left hv, one_mul]
    rw [futureInfSource_congr_restrict hpath,
      futureInfSource_affine f g 1 zero_lt_one 1 zero_lt_one t,
      one_mul, ENNReal.ofReal_one, one_smul]
    have hm : Measurable (fun s : ℝ => (s - (g : ℝ)) / (1 : ℝ)) := by fun_prop
    have hi : Function.Injective (fun s : ℝ => (s - (g : ℝ)) / (1 : ℝ)) := by
      intro x y hxy
      simpa only [div_one, sub_left_inj] using hxy
    apply (isCountablySupported_map_iff hm hi _).mpr
    exact isCountablySupported_restrict measurableSet_Ioc (ha (g + t))
  · exact ⟨∅, Set.countable_empty, by
      rw [futureInfSource_zero_of_lifetime_le e (le_of_not_ge ht)]
      simp⟩

/-- Positive scaling preserves structural countable concentration in both
directions, with the exact existing excursionScale clock ([CurienKortchemski2014], l. 576–580). -/
theorem countablySupported_excursionScale_iff (θ : ℝ) (c : Ioi (0 : ℝ))
    (e : Excursion) (t : ℝ≥0) :
    IsCountablySupported (futureInfSource (excursionScale θ c e).path t) ↔
      IsCountablySupported (futureInfSource e.path (t / (c : ℝ).toNNReal)) := by
  let k : ℝ≥0 := (c : ℝ).toNNReal
  let b : ℝ≥0 := k⁻¹
  let z : ℝ := (c : ℝ) ^ (1 / θ)
  have hk : 0 < k := Real.toNNReal_pos.mpr c.2
  have hb : 0 < b := inv_pos.mpr hk
  have hz : 0 < z := Real.rpow_pos_of_pos c.2 _
  have hpath : (excursionScale θ c e).path = affinePath e.path 0 b hb z := by
    apply Subtype.ext
    funext u
    change (c : ℝ) ^ (1 / θ) * e.path.1 (u / (c : ℝ).toNNReal) =
      z * (e.path.1 (0 + b * u) - e.path.1 0)
    simp only [zero_add]
    have hzero : e.path.1 0 = 0 := e.2.1
    rw [hzero, sub_zero]
    apply congrArg (fun r : ℝ≥0 => z * e.path.1 r)
    change u / k = b * u
    simp only [b, div_eq_mul_inv, mul_comm]
  have hm : Measurable (fun s : ℝ => (s - (0 : ℝ)) / (b : ℝ)) := by fun_prop
  have hi : Function.Injective (fun s : ℝ => (s - (0 : ℝ)) / (b : ℝ)) := by
    intro x y hxy
    have hne : (b : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hb)
    simp only [sub_zero] at hxy
    have hxy' := (div_eq_div_iff hne hne).mp hxy
    exact mul_right_cancel₀ hne hxy'
  rw [hpath, futureInfSource_affine e.path 0 b hb z hz t, zero_add]
  change IsCountablySupported (ENNReal.ofReal z •
    (((futureInfSource e.path (b * t)).restrict (Ioc 0 ((b * t : ℝ≥0) : ℝ))).map
      (fun s : ℝ => (s - (0 : ℝ)) / (b : ℝ)))) ↔ _
  rw [isCountablySupported_smul_iff (ENNReal.ofReal_pos.mpr hz).ne',
    isCountablySupported_map_iff hm hi]
  have hsource : (futureInfSource e.path (b * t)).restrict (Ioc 0 ((b * t : ℝ≥0) : ℝ)) =
      futureInfSource e.path (b * t) := by
    unfold futureInfSource
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (fun _ hx => hx)]
  rw [hsource]
  simp only [b, k, div_eq_mul_inv, mul_comm]

/-- Existing normalizeExc preserves the simultaneous structural condition
([CurienKortchemski2014], l. 576–582). -/
theorem countablySupported_normalizeExc (θ : ℝ) (e : Excursion)
    (ha : ∀ t, IsCountablySupported (futureInfSource e.path t)) :
    ∀ t, IsCountablySupported (futureInfSource (normalizeExc θ e).path t) := by
  intro t
  unfold normalizeExc
  apply (countablySupported_excursionScale_iff θ
    ⟨((e.lifetime : ℝ≥0) : ℝ)⁻¹,
      inv_pos.mpr (NNReal.coe_pos.mpr e.lifetime_pos)⟩ e t).mpr
  have hl : (((((e.lifetime : ℝ≥0) : ℝ)⁻¹ : ℝ)).toNNReal) = e.lifetime⁻¹ := by
    rw [← NNReal.coe_inv, Real.toNNReal_coe]
  rw [hl, div_inv_eq_mul]
  exact ha (t * e.lifetime)

/-- Almost-sure transfer through cutting and scaling under the normalized straddling law.
This transports an assumed property rather than establishing it
([CurienKortchemski2014], l. 576–582; StraddlingExcursionLaw:220). -/
theorem ae_unit_countablySupported_of_process {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (ha : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      ∀ t, IsCountablySupported (futureInfSource f t)) :
    ∀ᵐ e ∂(unitExcursionLaw θ : Measure Excursion),
      ∀ t, IsCountablySupported (futureInfSource e.path t) := by
  let N : DLoc → Excursion := fun f => normalizeExc θ (straddlingExcursion 1 f)
  have hN : AEMeasurable N (stableLocalLaw θ) :=
    (aemeasurable_straddleData ⟨hθ.1, hθ.2.le⟩ 1).snd
  have hP : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      ∀ t, IsCountablySupported (futureInfSource (N f).path t) := by
    filter_upwards [ha, ae_straddle_spec ⟨hθ.1, hθ.2.le⟩ zero_lt_one] with f hf hs
    apply countablySupported_normalizeExc θ
    exact countablySupported_excursionCut f hs.2.2.2.2.1 hf
  have hmapped : ∀ᵐ e ∂((stableLocalLaw θ : Measure DLoc).map N),
      ∀ t, IsCountablySupported (futureInfSource e.path t) := by
    have hm : MeasurableSet {e : Excursion |
        ∀ t, IsCountablySupported (futureInfSource e.path t)} := by
      rw [show {e : Excursion | ∀ t, IsCountablySupported (futureInfSource e.path t)} =
        Excursion.path ⁻¹' {f : DLoc | ∀ t, IsCountablySupported (futureInfSource f t)} by
          rfl]
      exact measurable_excursion_path measurableSet_exhausts.2
    rw [ae_map_iff hN hm]
    exact hP
  rw [show (stableLocalLaw θ : Measure DLoc).map N =
    (unitExcursionLaw θ : Measure Excursion) from
      map_normalize_straddling_eq_unitExcursionLaw ⟨hθ.1, hθ.2.le⟩ zero_lt_one] at hmapped
  exact hmapped

/-- AE transport uses equality of PREFIX laws only. It makes no claim about
the whole reversed DLoc law ([CurienKortchemski2014], l. 563–567; HeightProcessBasic:173). -/
theorem ae_reversed_pureJump_of_ae {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {t : ℝ≥0} (ht : 0 < t)
    (hp : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), PureJumpOn (supRunning f) t) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      PureJumpOn (supRunning (reversedAt t f)) t := by
  have hset := measurableSet_prefixPureJump t
  have hmap : ∀ᵐ x ∂((stableLocalLaw θ : Measure DLoc).map (DLoc.restrict t)),
      PrefixPureJump t x := by
    rw [ae_map_iff (DLoc.measurable_restrict t).aemeasurable hset]
    filter_upwards [hp] with f hf
    exact (prefixPureJump_restrict_iff f t).mpr hf
  have hrevmap : ∀ᵐ x ∂((stableLocalLaw θ : Measure DLoc).map
      (fun f => DLoc.restrict t (reversedAt t f))), PrefixPureJump t x := by
    rw [map_restrict_reversedAt_stableLocalLaw hθ ht]
    exact hmap
  have hm : Measurable (fun f : DLoc => DLoc.restrict t (reversedAt t f)) :=
    (DLoc.measurable_restrict t).comp
      (measurable_reversedAt_uncurry.comp (measurable_const.prodMk measurable_id))
  rw [ae_map_iff hm.aemeasurable hset] at hrevmap
  filter_upwards [hrevmap] with f hf
  exact (prefixPureJump_restrict_iff (reversedAt t f) t).mp hf

end BGW.StableTrees.Exhaustion
