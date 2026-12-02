/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferRerootLawAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferGraftMixtureAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferShiftedCornerAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRerootLawAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferPathAux
import BGW.Multitype.TwoType.ExceptionalRootTransferClockAux
import BGW.Multitype.TwoType.ExceptionalRootTransferJ1Aux
import BGW.MetricMeasure.WeakPerturbation
import BGW.Skorokhod.Separable
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Dominant-graft transfer of path and clock limits

On each tightness box, the ordinary laws on the finitely many selected cells yield common
bounds for closed path events and clock failures. The graft comparison then transfers these
bounds to the full shifted-root cell.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

private theorem eventually_on_tail {n₀ : ℕ} {P : Set.Ici n₀ → Prop}
    (h : ∀ᶠ n in atTop, P n) : ∀ᶠ n in atTop, ∃ hn : n₀ ≤ n, P ⟨n, hn⟩ := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  exact eventually_atTop.mpr ⟨k.1, fun n hn => ⟨k.2.trans hn, hk _ hn⟩⟩

private theorem clockError_box_le {N A C : ℕ} (t : CountCell .even N A)
    (hb : InBox C (rootGraftData t.1.tree)) :
    let d := rootGraftData t.1.tree
    whiteChildPrefixClockError t.1.tree A ≤
      dominantWhiteChildPrefixClockError d (A - d.whiteDegree - (nonDominantCounts d).1) +
        ((1 + C : ℝ) / N + (2 * C : ℝ) / A) := by
  dsimp only
  obtain ⟨hpos, ha, -, hU, hV⟩ := hb
  have haR : ((rootGraftData t.1.tree).whiteDegree : ℝ) ≤ C := by exact_mod_cast ha
  have hUR : ((nonDominantCounts (rootGraftData t.1.tree)).1 : ℝ) ≤ C := by exact_mod_cast hU
  have hVR : ((nonDominantCounts (rootGraftData t.1.tree)).2 : ℝ) ≤ C := by exact_mod_cast hV
  have hcmp := dominantGraft_clockError_le t hpos
  dsimp only at hcmp
  rw [add_assoc] at hcmp
  refine hcmp.trans ?_
  have hV' : (1 + ((nonDominantCounts (rootGraftData t.1.tree)).2 : ℝ)) / N ≤
      (1 + C : ℝ) / N := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hU' : (((rootGraftData t.1.tree).whiteDegree : ℝ) +
      ((nonDominantCounts (rootGraftData t.1.tree)).1 : ℝ)) / A ≤
      (2 * C : ℝ) / A := div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact add_le_add_right (add_le_add hV' hU') _

private theorem j1Dist_box_le {N A C : ℕ} (t : CountCell .even N A) (B : ℝ)
    (hB : 0 < B) (hb : InBox C (rootGraftData t.1.tree)) :
    BGW.Skorokhod.j1Dist (blackResidualPath t.1.tree B)
      (dominantBlackResidualPath (rootGraftData t.1.tree) B) ≤
      (4 * C + 2 : ℝ) / N + (2 * (4 * C + 2) : ℝ) / B := by
  obtain ⟨-, ha, hb, hU, hV⟩ := hb
  have hs : (rootGraftData t.1.tree).whiteDegree + (rootGraftData t.1.tree).graftCount +
      (nonDominantCounts (rootGraftData t.1.tree)).1 +
      (nonDominantCounts (rootGraftData t.1.tree)).2 + 2 ≤ 4 * C + 2 := by omega
  refine (dominantGraft_j1Dist_le t B hB).trans ?_
  push_cast
  have hs' : ((rootGraftData t.1.tree).whiteDegree : ℝ) +
      (rootGraftData t.1.tree).graftCount + (nonDominantCounts (rootGraftData t.1.tree)).1 +
      (nonDominantCounts (rootGraftData t.1.tree)).2 + 2 ≤ 4 * C + 2 := by exact_mod_cast hs
  gcongr

private theorem finiteTreePathLaw_apply {Ω : Type*} (p : PMF Ω)
    (f : Ω → BGW.Skorokhod.D 1 ℝ) {S : Set (BGW.Skorokhod.D 1 ℝ)} (hS : MeasurableSet S) :
    (finiteTreePathLaw p f : Measure (BGW.Skorokhod.D 1 ℝ)) S = p.toOuterMeasure (f ⁻¹' S) := by
  let : MeasurableSpace Ω := ⊤
  change (p.toMeasure.map f) S = _
  rw [Measure.map_apply measurable_from_top hS, PMF.toMeasure_apply_eq_toOuterMeasure]

@[expose] public section

/-- Dominant-graft path and clock transfer. Each fixed box has its own eventually positive
tail, shared by the path and clock limits there. Taking the maximum of finitely many convergence
thresholds gives uniform control over that box. The prefix errors compare the actual clocks. -/
theorem dominantGraft_transfer (w : ℕ → VertexType → ℕ → ℝ≥0)
    (N A : ℕ → ℕ) (B : ℕ → ℝ)
    (h : ∀ n, 0 < rootCountNormalizer
      (Function.update (w n) .even (degreeShift (w n .even)))
        (w n) .even (N n) (A n))
    (limit : ProbabilityMeasure (BGW.Skorokhod.D 1 ℝ))
    (hN : Tendsto N atTop atTop) (hA : Tendsto A atTop atTop) (hB : Tendsto B atTop atTop)
    (hordinary : ∀ C : ℕ, ∃ n₀ : ℕ, ∃ hc : ∀ (n : Set.Ici n₀) (a U V : ℕ),
      a ≤ C → U ≤ C → V ≤ C →
        0 < countNormalizer (w n) .even (N n - 1 - V) (A n - a - U),
      ∀ (a U V : ℕ) (ha : a ≤ C) (hU : U ≤ C) (hV : V ≤ C),
        Tendsto (fun n : Set.Ici n₀ => ordinaryResidualPathLaw (w n)
          (N n - 1 - V) (A n - a - U) (hc n a U V ha hU hV) (B n)) atTop (𝓝 limit) ∧
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n : Set.Ici n₀ =>
          ENNReal.toReal (PMF.toOuterMeasure
            (countPMF (w n) .even (N n - 1 - V) (A n - a - U) (hc n a U V ha hU hV))
            {s | ε ≤ whiteChildPrefixClockError s.1.tree (A n - a - U)})) atTop (𝓝 0))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ᶠ n in atTop,
      1 - ENNReal.ofReal ε ≤ (shiftedRootDataLaw (w n) (N n) (A n) (h n)).toOuterMeasure
        {d | 0 < d.graftCount ∧ d.whiteDegree ≤ C ∧ d.graftCount ≤ C ∧
          (nonDominantCounts d).1 ≤ C ∧ (nonDominantCounts d).2 ≤ C}) :
    (Tendsto (fun n => shiftedResidualPathLaw (w n) (N n) (A n) (h n) (B n))
      atTop (𝓝 limit)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      ((shiftedRootCountLaw (w n) (N n) (A n) (h n)).toOuterMeasure
        {s | ε ≤ whiteChildPrefixClockError s.1.tree (A n)}).toReal)
      atTop (𝓝 0) := by
  have hNR : Tendsto (fun n => (N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hAR : Tendsto (fun n => (A n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hA
  have hclock (C : ℕ) : Tendsto (fun n => (1 + C : ℝ) / N n + (2 * C : ℝ) / A n)
      atTop (𝓝 0) := by
    simpa only [add_zero] using
      (hNR.const_div_atTop (1 + C : ℝ)).add (hAR.const_div_atTop (2 * C : ℝ))
  have hpath (C : ℕ) : Tendsto (fun n => (4 * C + 2 : ℝ) / N n +
      (2 * (4 * C + 2) : ℝ) / B n) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (hNR.const_div_atTop (4 * C + 2 : ℝ)).add (hB.const_div_atTop (2 * (4 * C + 2) : ℝ))
  have hoff {η : ℝ} (hη : 0 < η) : ∃ C : ℕ, ∀ᶠ n in atTop,
      (shiftedRootDataLaw (w n) (N n) (A n) (h n)).toOuterMeasure {d | ¬ InBox C d} ≤
        ENNReal.ofReal η := by
    obtain ⟨C, hC⟩ := htight η hη
    exact ⟨C, hC.mono fun n hn => pmf_compl_le _ _ _ hn⟩
  constructor
  · let Ω := fun n => CountCell .even (N n) (A n)
    let : ∀ n, MeasurableSpace (Ω n) := fun _ => ⊤
    let p := fun n => shiftedRootCountLaw (w n) (N n) (A n) (h n)
    let P : (n : ℕ) → ProbabilityMeasure (Ω n) := fun n => ⟨(p n).toMeasure, inferInstance⟩
    let F : (n : ℕ) → Ω n → BGW.Skorokhod.D 1 ℝ :=
      fun n t => blackResidualPath t.1.tree (B n)
    let G : (n : ℕ) → Ω n → BGW.Skorokhod.D 1 ℝ :=
      fun n t => dominantBlackResidualPath (rootGraftData t.1.tree) (B n)
    have hF : ∀ n, Measurable (F n) := fun _ => measurable_from_top
    have hG : ∀ n, Measurable (G n) := fun _ => measurable_from_top
    change Tendsto (fun n => (P n).map (F n)) atTop (𝓝 limit)
    apply BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P hF hG
    · intro ε hε
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨C, hC⟩ := hoff (half_pos hη)
      filter_upwards [hC, (hpath C).eventually_lt_const hε,
        hB.eventually_gt_atTop 0] with n hn hsmall hBn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      change ((p n).toMeasure {t | ε < dist (F n t) (G n t)}).toReal < η
      rw [PMF.toMeasure_apply_eq_toOuterMeasure]
      have hsub : {t | ε < dist (F n t) (G n t)} ⊆
          {t | ¬ InBox C (rootGraftData t.1.tree)} := by
        intro t ht hbox
        exact (not_lt_of_ge ((j1Dist_box_le t (B n) hBn hbox).trans hsmall.le)) ht
      rw [shiftedRootDataLaw, PMF.toOuterMeasure_map_apply] at hn
      have hm := (measure_mono (μ := (p n).toOuterMeasure) hsub).trans hn
      exact (ENNReal.toReal_le_of_le_ofReal (half_pos hη).le hm).trans_lt (half_lt_self hη)
    · apply tendsto_of_forall_isClosed_limsup_le'
      intro S hS
      apply ENNReal.le_of_forall_pos_le_add
      intro δ hδ hfinite
      let η : ℝ := (δ : ℝ) / 2
      have hη : 0 < η := half_pos (by exact_mod_cast hδ)
      have hadd : ENNReal.ofReal η + ENNReal.ofReal η = (δ : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add hη.le hη.le, show η + η = (δ : ℝ) by dsimp [η]; ring,
          ENNReal.ofReal_coe_nnreal]
      obtain ⟨C, hC⟩ := hoff hη
      obtain ⟨n₀, hc, hlim⟩ := hordinary C
      let K : (n : Set.Ici n₀) → (x : BoxIndex C) →
          0 < countNormalizer (w n) .even (N n - 1 - (x.2.2.2 : ℕ))
            (A n - (x.1 : ℕ) - (x.2.2.1 : ℕ)) :=
        fun n x => hc n x.1 x.2.2.1 x.2.2.2 (Nat.lt_succ_iff.mp x.1.2)
          (Nat.lt_succ_iff.mp x.2.2.1.2) (Nat.lt_succ_iff.mp x.2.2.2.2)
      let q : ℝ≥0∞ := (limit : Measure _) S + ENNReal.ofReal η
      have hboxEv : ∀ᶠ n : Set.Ici n₀ in atTop, ∀ x : BoxIndex C,
          (ordinaryResidualPathLaw (w n) (N n - 1 - (x.2.2.2 : ℕ))
            (A n - (x.1 : ℕ) - (x.2.2.1 : ℕ)) (K n x) (B n) : Measure _) S ≤ q := by
        rw [eventually_all]
        intro x
        have hl := (hlim x.1 x.2.2.1 x.2.2.2 (Nat.lt_succ_iff.mp x.1.2)
          (Nat.lt_succ_iff.mp x.2.2.1.2) (Nat.lt_succ_iff.mp x.2.2.2.2)).1
        have hs := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hl hS
        exact (eventually_lt_of_limsup_lt (hs.trans_lt
          (ENNReal.lt_add_right hfinite.ne (ENNReal.ofReal_pos.mpr hη).ne'))).mono
          fun _ hn => hn.le
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hC, eventually_on_tail hboxEv] with n hn ⟨hn₀, hnEv⟩
      let n' : Set.Ici n₀ := ⟨n, hn₀⟩
      have hm := shifted_box_event_le (w n) (N n) (A n) (h n) C
        (fun a U V => K n' (a, 0, U, V))
        (fun t => G n t ∈ S) (fun _ _ _ g => blackResidualPath g.tree (B n) ∈ S)
        (by
          intro t hbox ht
          obtain ⟨g, hg⟩ := exists_dominantGraftTree hbox.1
          exact ⟨g, hg, by simpa [G, dominantBlackResidualPath, dominantGraftTreeOrLeaf, hg]
            using ht⟩) q
        (fun x => by
          have he := hnEv x
          rw [ordinaryResidualPathLaw, finiteTreePathLaw_apply _ _ hS.measurableSet] at he
          exact he)
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hG n) hS.measurableSet]
      change (p n).toMeasure (G n ⁻¹' S) ≤ _
      rw [PMF.toMeasure_apply_eq_toOuterMeasure]
      refine hm.trans ((add_le_add_left hn q).trans_eq ?_)
      dsimp [q]
      rw [add_left_comm, hadd]
  · intro ε hε
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨C, hC⟩ := hoff (show 0 < η / 3 by positivity)
    obtain ⟨n₀, hc, hlim⟩ := hordinary C
    let K : (n : Set.Ici n₀) → (x : BoxIndex C) →
        0 < countNormalizer (w n) .even (N n - 1 - (x.2.2.2 : ℕ))
          (A n - (x.1 : ℕ) - (x.2.2.1 : ℕ)) :=
      fun n x => hc n x.1 x.2.2.1 x.2.2.2 (Nat.lt_succ_iff.mp x.1.2)
        (Nat.lt_succ_iff.mp x.2.2.1.2) (Nat.lt_succ_iff.mp x.2.2.2.2)
    have hboxEv : ∀ᶠ n : Set.Ici n₀ in atTop, ∀ x : BoxIndex C,
        ((countPMF (w n) .even (N n - 1 - (x.2.2.2 : ℕ))
            (A n - (x.1 : ℕ) - (x.2.2.1 : ℕ)) (K n x)).toOuterMeasure
            {s | ε / 2 ≤ whiteChildPrefixClockError s.1.tree
              (A n - (x.1 : ℕ) - (x.2.2.1 : ℕ))}).toReal ≤ η / 3 := by
      rw [eventually_all]
      intro x
      have hl := (hlim x.1 x.2.2.1 x.2.2.2 (Nat.lt_succ_iff.mp x.1.2)
        (Nat.lt_succ_iff.mp x.2.2.1.2) (Nat.lt_succ_iff.mp x.2.2.2.2)).2
        (ε / 2) (half_pos hε)
      exact (hl.eventually_lt_const (show 0 < η / 3 by positivity)).mono fun _ hn => hn.le
    filter_upwards [hC, (hclock C).eventually_lt_const (half_pos hε),
      eventually_on_tail hboxEv] with n hn hsmall ⟨hn₀, hnEv⟩
    let n' : Set.Ici n₀ := ⟨n, hn₀⟩
    have hm := shifted_box_event_le (w n) (N n) (A n) (h n) C
      (fun a U V => K n' (a, 0, U, V))
      (fun t => ε ≤ whiteChildPrefixClockError t.1.tree (A n))
      (fun a U _ g => ε / 2 ≤ whiteChildPrefixClockError g.tree (A n - a - U))
      (by
        intro t hbox ht
        obtain ⟨g, hg⟩ := exists_dominantGraftTree hbox.1
        have hh := clockError_box_le t hbox
        dsimp only at hh
        simp only [dominantWhiteChildPrefixClockError, dominantGraftTreeOrLeaf, hg,
          Option.getD_some] at hh
        exact ⟨g, hg, by linarith⟩) (ENNReal.ofReal (η / 3))
      (fun x => by
        have h := ENNReal.ofReal_le_ofReal (hnEv x)
        rwa [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
          (pmf_toOuterMeasure_le_one _ _))] at h)
    have hbound := hm.trans (add_le_add_left hn _)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hbound
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hbound).trans_lt (by linarith)

end

end BGW.Multitype.TwoType
