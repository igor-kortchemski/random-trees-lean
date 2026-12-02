/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.JumpMatching
public import BGW.Skorokhod.UnitWindowInf
public import BGW.Skorokhod.DLocShiftAt
public import BGW.StableTrees.LargeJumpAmplitude
public import BGW.StableTrees.HeightProcessBasic
public import BGW.StableTrees.HeightContinuityBasic
public import BGW.StableTrees.JointExcursion
import BGW.StableTrees.HeightProcessRestartClock
import BGW.StableTrees.StableExcursionPathRegularity
import BGW.StableTrees.ExcursionHeightJumpClassesAuxAtom
import BGW.StableTrees.ExcursionHeightJumpClassesAuxErasure
import BGW.StableTrees.ExcursionHeightJumpClassesAuxNormalize
import BGW.StableTrees.ExcursionHeightJumpClassesAuxLimits
import BGW.StableTrees.ExcursionHeightJumpClassesAuxSupport

/-!
# Height classes and first returns in path coordinates

For a continuous height `H`, `excursionHeightClass H s` consists of the times `t` with
`H t = H s` and `H s ≤ H r` throughout the unordered closed interval between `s` and `t`.
Continuity makes this equivalent to the interval-minimum definition used by
`continuousChordRelation`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.Laminations

namespace BGW.StableTrees

/-- The continuous-height minimality class of `s`, in path and height coordinates. -/
def excursionHeightClass (H : C(unitInterval, ℝ)) (s : unitInterval) : Set unitInterval :=
  {t | H t = H s ∧ ∀ r ∈ Set.uIcc s t, H s ≤ H r}

/-- Restart at an enumerated large-jump stopping time, simultaneously at all later ages. At the
Brownian endpoint `θ = 2`, the positive-jump premise contradicts path continuity, so the conclusion
is vacuous on the full-measure event where all left limits agree with the path values. -/
theorem ae_largeJumpTime_exploration_restart {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {u : ℝ} (hu : 0 < u) (n : ℕ) :
    let S : DLoc → ℝ≥0∞ := fun f => largeJumpTime f u (n + 1)
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      S f < ⊤ →
        (∀ r : ℝ≥0,
          exploration θ f ((S f).toNNReal + r) =
            concatAbove
              (eraseMass (ENNReal.ofReal (-(futureInf (DLoc.shiftAt S f) r 0)))
                (exploration θ f (S f).toNNReal))
              (exploration θ (DLoc.shiftAt S f) r)) ∧
        (∀ r : ℝ≥0,
          (topHeight (exploration θ f ((S f).toNNReal + r)) : ℝ) =
            heightLoc θ f ((S f).toNNReal + r)) ∧
        exploration θ f (S f).toNNReal {(heightLoc θ f (S f).toNNReal).toNNReal} =
          ENNReal.ofReal (physicalJumpSize f (S f).toNNReal) := by
  let S : DLoc → ℝ≥0∞ := fun f => largeJumpTime f u (n + 1)
  by_cases h₂ : θ < 2
  · filter_upwards [ExcursionHeightJumpClasses.ae_heightLoc_eq_height_at_jumps hθ,
      ExcursionHeightJumpClasses.ae_exploration_raw_jump_atom hθ, ExcursionHeightJumpClasses.ae_exploration_old_source_of_jump hθ,
      ExcursionHeightJumpClasses.ae_fresh_source_rational_horizon hθ, ExcursionHeightJumpClasses.ae_exploration_above_heightLoc_all hθ,
      ExcursionHeightJumpClasses.ae_topHeight_all_of_upper_bounds ⟨hθ.1, h₂⟩]
        with f hheight hatom hold hfresh hupper htop
    intro hfin
    let t := (S f).toNNReal
    have hj : Function.leftLim f.1 t < f.1 t :=
      sub_pos.mp (hu.trans (physicalJumpSize_largeJumpTime_succ hu f n (ne_of_lt hfin)))
    have ht : 0 < t := by
      by_contra! h
      have he : t = 0 := le_antisymm h zero_le
      rw [he, leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => zero_le)] at hj
      exact (lt_irrefl _) hj
    refine ⟨?_, fun r => htop hupper (t + r), ?_⟩
    · intro r
      have hf := ExcursionHeightJumpClasses.fresh_source_all_ages θ f t (fun q => hfresh q t) (hupper t) r
      dsimp only at hf
      rw [hold t hj r] at hf
      rw [exploration_source_split, hold t hj r]
      change _ = concatAbove
        (eraseMass (ENNReal.ofReal (-(futureInf (DLoc.shift t f) r 0))) (exploration θ f t))
        (exploration θ (DLoc.shift t f) r)
      rw [concatAbove, hf]
    · rw [hheight t ht hj]
      exact hatom t hj
  · have he : θ = 2 := le_antisymm hθ.2 (le_of_not_gt h₂)
    subst θ
    filter_upwards [ExcursionHeightJumpClasses.ae_leftLim_eq_two] with f hf
    intro hfin
    have hpos := hu.trans (physicalJumpSize_largeJumpTime_succ hu f n (ne_of_lt hfin))
    have hj : Function.leftLim f.1 (S f).toNNReal < f.1 (S f).toNNReal := sub_pos.mp hpos
    exact (hj.ne (hf (S f).toNNReal)).elim

/-- On one full-measure event, every class with at least three times contains a positive jump,
every jump class is infinite, and the jump--first-return interval has the exact record and
exterior-drop geometry. -/
theorem ae_excursionHeight_jumpClasses {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ p : D 1 ℝ × C(unitInterval, ℝ) ∂(excLaw θ).toMeasure,
      (∀ u : unitInterval,
        (∃ s ∈ excursionHeightClass p.2 u,
          ∃ t ∈ excursionHeightClass p.2 u,
            s ≠ t ∧ s ≠ u ∧ t ≠ u) →
          ∃ a ∈ excursionHeightClass p.2 u, 0 < pathJump p.1 a) ∧
        ∀ a : unitInterval, 0 < pathJump p.1 a →
          ∃ b : unitInterval,
            IsUnitFirstReturn p.1 a b ∧
              Set.Infinite (excursionHeightClass p.2 a) ∧
              (∀ r ∈ Set.Icc a b, p.2 a ≤ p.2 r ∧
                (p.2 r = p.2 a ↔ p.1 r = unitWindowInf p.1 a r)) ∧
              (∀ l < a, ∃ v ∈ Set.Icc l a, p.2 v < p.2 a) ∧
              (∀ r > b, ∃ v ∈ Set.Icc b r, p.2 v < p.2 a) := by
  have hgeom := ExcursionHeightJumpClasses.ae_normalized_jump_geometry hθ (fun _ hu n =>
    (ae_largeJumpTime_exploration_restart ⟨hθ.1, hθ.2.le⟩ hu n).mono
      fun _ hf hfin => (hf hfin).1)
  have hclass :
      ∀ᵐ p : D 1 ℝ × C(unitInterval, ℝ) ∂(excLaw θ).toMeasure,
        ∀ u : unitInterval,
          (∃ s ∈ excursionHeightClass p.2 u,
            ∃ t ∈ excursionHeightClass p.2 u,
              s ≠ t ∧ s ≠ u ∧ t ≠ u) →
          ∃ a ∈ excursionHeightClass p.2 u, 0 < pathJump p.1 a := by
    have hlaw : (excLaw θ).toMeasure.map Prod.fst = (levyExcLaw θ).toMeasure :=
      congrArg ProbabilityMeasure.toMeasure (excLaw_map_fst θ)
    have hfst {P : D 1 ℝ → Prop} (h : ∀ᵐ Z ∂(levyExcLaw θ).toMeasure, P Z) :
        ∀ᵐ p ∂(excLaw θ).toMeasure, P p.1 := by
      apply ae_of_ae_map measurable_fst.aemeasurable
      rwa [hlaw]
    filter_upwards [hfst (ae_stableLaminationRegularity_levyExcLaw hθ),
      hfst (levyExcLaw_endpoints_pos ⟨hθ.1, hθ.2.le⟩),
      hfst (ae_leftLim_le_levyExcLaw ⟨hθ.1, hθ.2.le⟩), hgeom]
      with z hreg hends hjump hreturns
    rcases hreg with ⟨hdense, -, hafter, hbefore, hlocal⟩
    let Z := z.1
    let H := z.2
    intro u
    rintro ⟨s, hs, t, ht, hst, hsu, htu⟩
    have hu : u ∈ excursionHeightClass H u := by
      refine ⟨rfl, fun x hx => ?_⟩
      rw [uIcc_self, mem_singleton_iff] at hx
      subst x
      exact le_rfl
    have order_of_lt {x y : unitInterval} (hxy : x < y) (hxu : x ≠ u) (hyu : y ≠ u)
        (hx : x ∈ excursionHeightClass H u) (hy : y ∈ excursionHeightClass H u) :
        ∃ l v r : unitInterval, l < v ∧ v < r ∧ l ∈ excursionHeightClass H u ∧
          v ∈ excursionHeightClass H u ∧ r ∈ excursionHeightClass H u := by
      rcases hxu.lt_or_gt with hxu | hux
      · rcases hyu.lt_or_gt with hyu | huy
        · exact ⟨x, y, u, hxy, hyu, hx, hy, hu⟩
        · exact ⟨x, u, y, hxu, huy, hx, hu, hy⟩
      · exact ⟨u, x, y, hux, hxy, hu, hx, hy⟩
    obtain ⟨l, v, w, hlv, hvw, hl, hv, hw⟩ := hst.lt_or_gt.elim
      (fun h => order_of_lt h hsu htu hs ht) (fun h => order_of_lt h htu hsu ht hs)
    have hheight : ∀ x ∈ Icc l w, H u ≤ H x := by
      intro x hx
      rcases le_total x u with hxu | hux
      · exact hl.2 x (mem_uIcc_of_ge hx.1 hxu)
      · exact hw.2 x (mem_uIcc_of_le hux hx.2)
    have hdense' {x y : unitInterval} (hxy : x < y) :
        ∃ a ∈ Ioo x y, 0 < pathJump Z a := by
      obtain ⟨d, hxd, hdy⟩ := exists_between hxy
      obtain ⟨a, ha, hne⟩ := (dense_iff_inter_open.mp hdense) (Ioo x y) isOpen_Ioo
        ⟨d, hxd, hdy⟩
      exact ⟨a, ha, lt_of_le_of_ne (sub_nonneg.mpr (hjump a)) hne.symm⟩
    obtain ⟨p, hp, hpjump⟩ := hdense' hlv
    obtain ⟨q, hq, hqjump⟩ := hdense' hvw
    have hpq := hp.2.trans hq.1
    have hp0 : 0 < p := bot_le.trans_lt hp.1
    have hq1 : q < 1 := hq.2.trans_le le_top
    obtain ⟨r, hr, hrinf⟩ := exists_eq_cadlagWindowInf Z hends.2.2.1 hends.2.1
      hjump hbefore (a := (p : ℝ)) (b := (q : ℝ)) ⟨p, le_rfl, hpq.le⟩
    change r ∈ Icc p q at hr
    have hmin : ∀ x ∈ Icc p q, Z r ≤ Z x := fun x hx =>
      hrinf.trans_le (cadlagWindowInf_le Z hx)
    obtain ⟨x, hx, hxp⟩ := exists_lt_value_of_dropsAfter Z hafter hp0 hpq hpjump
    obtain ⟨y, hy, hyq⟩ := exists_lt_leftLim_of_dropsBefore Z hbefore hpq hq1 hqjump
    have hrp : Z r < Z p := (hmin x ⟨hx.1.le, hx.2.le⟩).trans_lt hxp
    have hrq : Z r < Z q := (hmin y ⟨hy.1.le, hy.2.le⟩).trans_lt (hyq.trans_le (hjump q))
    have hpr : p < r := hr.1.lt_of_ne fun e => hrp.ne (congrArg Z e.symm)
    have hrq' : r < q := hr.2.lt_of_ne fun e => hrq.ne (congrArg Z e)
    have hloc : IsLocalMin Z r := by
      filter_upwards [Ioo_mem_nhds hpr hrq'] with x hx using hmin x ⟨hx.1.le, hx.2.le⟩
    let S : Set unitInterval := {x | x ≤ r ∧ Z x < Z r}
    let a := sSup S
    have ha := hlocal r (hp0.trans hpr) (hrq'.trans hq1) hloc
    change 0 < pathJump Z a ∧ Function.leftLim Z a < Z r at ha
    have hap : a ≤ p := sSup_le fun x hx => le_of_not_gt fun hpx =>
      hx.2.not_ge (hmin x ⟨hpx.le, hx.1.trans hr.2⟩)
    have har := hap.trans_lt hpr
    have hright : ∀ x ∈ Ioc a r, Z r ≤ Z x := by
      intro x hx
      exact le_of_not_gt fun h => hx.1.not_ge (le_sSup (show x ∈ S from ⟨hx.2, h⟩))
    have haz : Z r ≤ Z a := by
      let _ := nhdsGT_neBot_of_exists_gt ⟨r, har⟩
      apply ge_of_tendsto ((isCadlag Z).isRightContinuous a).tendsto
      filter_upwards [Ioo_mem_nhdsGT har] with x hx using hright x ⟨hx.1, hx.2.le⟩
    have hbound : ∀ x ∈ Icc a q, Z r ≤ Z x := by
      intro x hx
      rcases hx.1.eq_or_lt with rfl | hax
      · exact haz
      · rcases le_total x r with hxr | hrx
        · exact hright x ⟨hax, hxr⟩
        · exact hmin x ⟨hpr.le.trans hrx, hx.2⟩
    obtain ⟨b, hb, -, hrecord, -, -⟩ := hreturns a ha.1
    have hqb : q < b := by
      have hZq := ha.2.trans_le (hbound q ⟨hap.trans hpq.le, le_rfl⟩)
      have hnear := ((isCadlag Z).isRightContinuous q).eventually (eventually_gt_nhds hZq)
      obtain ⟨d, hqd, hd⟩ := (nhdsGT_basis_of_exists_gt ⟨1, hq1⟩).mem_iff.mp hnear
      let T : Set ℝ := Subtype.val '' {x : unitInterval | a < x ∧ Z x ≤ Function.leftLim Z a}
      have hbval : (b : ℝ) = sInf T := hb.2
      have hT : T.Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty.mp h, Real.sInf_empty] at hbval
        exact (bot_le.trans_lt hb.1 : 0 < b).ne' (Subtype.ext hbval)
      have hdb : (d : ℝ) ≤ b := by
        rw [hbval]
        apply le_csInf hT
        rintro _ ⟨x, hx, rfl⟩
        by_contra! hxd
        rcases le_or_gt x q with hxq | hqx
        · exact hx.2.not_gt (ha.2.trans_le (hbound x ⟨hx.1.le, hxq⟩))
        · exact hx.2.not_gt (hd ⟨hqx, hxd⟩)
      exact hqd.trans_le hdb
    have hrrec : Z r = unitWindowInf Z a r := by
      change Z r = cadlagWindowInf Z a r
      exact le_antisymm (le_cadlagWindowInf Z ⟨r, har.le, le_rfl⟩
        (fun x hx => hbound x ⟨hx.1, hx.2.trans hr.2⟩))
        (cadlagWindowInf_le Z (t := r) ⟨har.le, le_rfl⟩)
    have hav := hap.trans_lt hp.2
    have hHa : H a = H u := le_antisymm
      ((hrecord v ⟨hav.le, hq.1.le.trans hqb.le⟩).1.trans_eq hv.1)
      ((hheight r ⟨hp.1.le.trans hr.1, hr.2.trans hq.2.le⟩).trans_eq
        ((hrecord r ⟨har.le, hr.2.trans hqb.le⟩).2.mpr hrrec))
    refine ⟨a, ⟨hHa, ?_⟩, ha.1⟩
    intro x hx
    rcases (uIcc_subset_uIcc_union_uIcc (b := v) hx) with hx | hx
    · exact hv.2 x hx
    · rw [uIcc_of_ge hav.le] at hx
      exact hHa.symm.trans_le (hrecord x ⟨hx.1, hx.2.trans (hq.1.trans hqb).le⟩).1
  exact hclass.and (by simpa only [excursionHeightClass] using hgeom)

end BGW.StableTrees
