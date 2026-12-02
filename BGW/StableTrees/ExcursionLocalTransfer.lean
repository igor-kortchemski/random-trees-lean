/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.VervaatMeasurable
public import BGW.StableTrees.StableBridgeClosed
public import BGW.StableTrees.StableBridgeUniformMinimum
public import BGW.StableTrees.VervaatIto
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Local two-sided transfer at a uniform excursion time

For an index `1 < θ ≤ 2`, let `e` be a normalized stable excursion (`levyExcLaw θ`) and let `U`
be uniform on `[0,1]`, independent of `e`. The centered cyclic shift
`t ↦ e((U + t) mod 1) - e(U)` has the law of the stable bridge (`stableBridgeLaw θ`). Up to
null sets this inverts the Vervaat transform: the bridge mapped by
`f ↦ (vervaatD f, 1 - vervaatTime f)` has law `levyExcLaw θ ⊗ volume`.

Since strict bridge prefixes are absolutely continuous with respect to the stable process law,
every event of full stable-process measure on `D a ℝ` (`0 < a < 1`) is satisfied, for almost
every `(e, U)`, by the forward window `t ↦ e((U + t) mod 1) - e(U)` on `[0, a]`. The same holds
for the càdlàg-reversed window, the bridge reversal of the shifted path restricted to `[0, a]`.
Both transfers hold for the same pair `(e, U)`, simultaneously for countably many horizons
and events. This is the local transfer used in the lower bound on the Hausdorff dimension of
stable looptrees in [CurienKortchemski2014]. Centering the cyclic shift by `-e(U)` gives initial
value zero.

## Main definitions

* `excursionCyclicShift u f`: the centered càdlàg rotation of `f` at time `u`.
* `bridgeAnchorTime f`: the anchor time `1 - vervaatTime f`, in `unitInterval`.

## Main statements

* `map_vervaatD_bridgeAnchorTime_stableBridgeLaw`: the joint Vervaat law.
* `map_excursionCyclicShift_levyExcLaw_prod`: the random-shift law.
* `ae_excursionCyclicShift_twoSided_prefix`, `ae_excursionCyclicShift_twoSided_countable`:
  local transfer of full-measure events.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal unitInterval
open BGW.Skorokhod

namespace BGW.StableTrees

/-- The centered cyclic shift of a càdlàg path at time `u`: `t ↦ f (u + t) - f u` when
`u + t ≤ 1`, and `t ↦ f (u + t - 1) + f 1 - f u - f 0` after the wrap. On pinned paths
(`f 0 = f 1 = 0`) this is `t ↦ f ((u + t) mod 1) - f u`; the wrap correction keeps the map
càdlàg on every path. See [CurienKortchemski2014], line 489, for the shift used in the dimension
argument. -/
noncomputable def excursionCyclicShift (u : I) (f : D 1 ℝ) : D 1 ℝ where
  toFun t :=
    if (u : ℝ) + t ≤ 1 then f (projIcc 0 1 zero_le_one ((u : ℝ) + t)) - f u
    else f (projIcc 0 1 zero_le_one ((u : ℝ) + t - 1)) + f 1 - f u - f 0
  isCadlag' := by exact BGW.Skorokhod.isCadlag_rotate f u (f u)

/-- The anchor time `1 - vervaatTime f` reflects the first generalized minimizer of `f`,
including when several times minimize the path. The zero path has anchor `1`. For a normalized
stable excursion shifted at an independent uniform time `u`, the anchor recovers `u` almost
surely. -/
noncomputable def bridgeAnchorTime (f : D 1 ℝ) : I :=
  σ (vervaatTime f)

/-- Defining formula of the centered cyclic shift. -/
theorem excursionCyclicShift_apply (u : I) (f : D 1 ℝ) (t : I) :
    excursionCyclicShift u f t =
      if (u : ℝ) + t ≤ 1 then f (projIcc 0 1 zero_le_one ((u : ℝ) + t)) - f u
      else f (projIcc 0 1 zero_le_one ((u : ℝ) + t - 1)) + f 1 - f u - f 0 := by
  rfl

/-- Before the wrap, the shift is the increment `f (u + t) - f u`. -/
theorem excursionCyclicShift_apply_of_add_le {u t : I} (f : D 1 ℝ) (h : (u : ℝ) + t ≤ 1) :
    excursionCyclicShift u f t = f ⟨(u : ℝ) + t, add_nonneg u.2.1 t.2.1, h⟩ - f u := by
  rw [excursionCyclicShift_apply, ite_eq_left h, projIcc_of_mem]
  exact ⟨add_nonneg u.2.1 t.2.1, h⟩

/-- After the wrap, the shift is `f (u + t - 1) + f 1 - f u - f 0`. -/
theorem excursionCyclicShift_apply_of_one_lt_add {u t : I} (f : D 1 ℝ)
    (h : 1 < (u : ℝ) + t) :
    excursionCyclicShift u f t =
      f ⟨(u : ℝ) + t - 1, by linarith, by linarith [u.2.2, t.2.2]⟩ + f 1 - f u - f 0 := by
  rw [excursionCyclicShift_apply, ite_eq_right h.not_ge, projIcc_of_mem]
  exact ⟨by linarith, by linarith [u.2.2, t.2.2]⟩

/-- The shifted path starts at `0`. -/
@[simp] theorem excursionCyclicShift_apply_zero (u : I) (f : D 1 ℝ) :
    excursionCyclicShift u f 0 = 0 := by
  rw [excursionCyclicShift_apply_of_add_le f (by simpa using u.2.2)]
  simp

/-- The shifted path ends at `f 1 - f 0`, in particular at `0` on pinned paths. -/
@[simp] theorem excursionCyclicShift_apply_one (u : I) (f : D 1 ℝ) :
    excursionCyclicShift u f 1 = f 1 - f 0 := by
  by_cases h : (u : ℝ) = 0
  · have hu : u = 0 := Subtype.ext h
    subst u
    rw [excursionCyclicShift_apply_of_add_le f (by norm_num)]
    simp
  · have hu : 0 < (u : ℝ) := lt_of_le_of_ne u.property.1 (Ne.symm h)
    have hs : 1 < (u : ℝ) + (1 : I) := by
      change 1 < (u : ℝ) + 1
      linarith
    rw [excursionCyclicShift_apply_of_one_lt_add f hs]
    have he : (⟨(u : ℝ) + (1 : I) - 1, by linarith,
        by simpa only [Icc.coe_one, add_sub_cancel_right] using u.property.2⟩ : I) = u :=
      Subtype.ext (by change (u : ℝ) + 1 - 1 = u; ring)
    rw [he]
    ring

/-- The raw centered rotation used by the auxiliary deterministic calculations. -/
private noncomputable def rotateFun (u : I) (f : D 1 ℝ) (m : ℝ) (t : I) : ℝ :=
  if (u : ℝ) + t ≤ 1 then f (projIcc 0 1 zero_le_one ((u : ℝ) + t)) - m
  else f (projIcc 0 1 zero_le_one ((u : ℝ) + t - 1)) + f 1 - m - f 0

/-- Left limit before the wrap of a centered rotation. -/
private theorem leftLim_rotateFun_of_add_le {u r : I} (f : D 1 ℝ) (m : ℝ)
    (hr : 0 < (r : ℝ)) (hur : (u : ℝ) + r ≤ 1) :
    Function.leftLim (rotateFun u f m) r =
      Function.leftLim f ⟨(u : ℝ) + r, add_nonneg u.2.1 r.2.1, hur⟩ - m := by
  let A : I → I := fun t => projIcc 0 1 zero_le_one ((u : ℝ) + t)
  let z : I := ⟨(u : ℝ) + r, add_nonneg u.2.1 r.2.1, hur⟩
  have hA : Continuous A := continuous_projIcc.comp
    (continuous_const.add continuous_subtype_val)
  have hAr : A r = z := by
    simpa only [A, z] using projIcc_of_mem zero_le_one
      (show (u : ℝ) + r ∈ Icc (0 : ℝ) 1 from ⟨add_nonneg u.2.1 r.2.1, hur⟩)
  have hlim : Tendsto A (𝓝[<] r) (𝓝[<] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [← hAr]
      exact hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (t : ℝ) < r := ht
      change A t < z
      rw [← hAr]
      have hsumt : (u : ℝ) + r ∈ Icc (0 : ℝ) 1 :=
        ⟨add_nonneg u.2.1 r.2.1, hur⟩
      have hsums : (u : ℝ) + t ∈ Icc (0 : ℝ) 1 :=
        ⟨add_nonneg u.2.1 t.2.1, by linarith⟩
      change projIcc 0 1 zero_le_one ((u : ℝ) + t) <
        projIcc 0 1 zero_le_one ((u : ℝ) + r)
      rw [projIcc_of_mem zero_le_one hsums, projIcc_of_mem zero_le_one hsumt]
      change (u : ℝ) + t < (u : ℝ) + r
      linarith
  have he : ∀ᶠ t : I in 𝓝[<] r, (u : ℝ) + t ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (t : ℝ) < r := ht
    linarith
  let _ : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt
    ⟨⟨0, le_rfl, zero_le_one⟩, hr⟩
  apply leftLim_eq_of_tendsto
  apply (tendsto_congr' (he.mono fun t ht => ite_eq_left ht :
    rotateFun u f m =ᶠ[𝓝[<] r] fun t => f (A t) - m)).2
  exact (((isCadlag f).tendsto_nhdsLT_leftLim z).comp hlim).sub_const m

/-- Left limit after the wrap of a centered rotation. -/
private theorem leftLim_rotateFun_of_one_lt_add {u r : I} (f : D 1 ℝ) (m : ℝ)
    (hur : 1 < (u : ℝ) + r) :
    Function.leftLim (rotateFun u f m) r =
      Function.leftLim f ⟨(u : ℝ) + r - 1, by linarith, by linarith [u.2.2, r.2.2]⟩ +
        f 1 - m - f 0 := by
  let B : I → I := fun t => projIcc 0 1 zero_le_one ((u : ℝ) + t - 1)
  let z : I := ⟨(u : ℝ) + r - 1, by linarith, by linarith [u.2.2, r.2.2]⟩
  have hB : Continuous B := continuous_projIcc.comp
    ((continuous_const.add continuous_subtype_val).sub continuous_const)
  have hBr : B r = z := by
    simpa only [B, z] using projIcc_of_mem zero_le_one
      (show (u : ℝ) + r - 1 ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith, by linarith [u.2.2, r.2.2]⟩)
  have hlim : Tendsto B (𝓝[<] r) (𝓝[<] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [← hBr]
      exact hB.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (t : ℝ) < r := ht
      change B t < z
      rw [← hBr]
      have hsumt : (u : ℝ) + r - 1 ∈ Icc (0 : ℝ) 1 := by
        constructor <;> linarith [u.2.2, r.2.2]
      change max 0 (min 1 ((u : ℝ) + t - 1)) <
        (projIcc 0 1 zero_le_one ((u : ℝ) + r - 1) : ℝ)
      rw [projIcc_of_mem zero_le_one hsumt]
      exact max_lt (by linarith) ((min_le_right _ _).trans_lt (by linarith))
  have hr : 0 < (r : ℝ) := by linarith [u.property.2]
  let _ : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt
    ⟨⟨0, le_rfl, zero_le_one⟩, hr⟩
  have he : ∀ᶠ t : I in 𝓝[<] r, 1 < (u : ℝ) + t :=
    ((continuous_const.add continuous_subtype_val).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually (eventually_gt_nhds hur)
  apply leftLim_eq_of_tendsto
  apply (tendsto_congr' (he.mono fun t ht => ite_eq_right ht.not_ge :
    rotateFun u f m =ᶠ[𝓝[<] r] fun t => f (B t) + f 1 - m - f 0)).2
  exact (((((isCadlag f).tendsto_nhdsLT_leftLim z).comp hlim).add_const
    (f 1)).sub_const m).sub_const (f 0)

private theorem projIcc_eq (x : I) : projIcc 0 1 zero_le_one (x : ℝ) = x :=
  projIcc_of_mem zero_le_one x.property

private theorem rotateFun_zero (u : I) (f : D 1 ℝ) (m : ℝ) :
    rotateFun u f m 0 = f u - m := by
  have hu : (u : ℝ) + (0 : I) = (u : ℝ) := add_zero _
  rw [rotateFun, hu, ite_eq_left u.property.2, projIcc_eq]

private theorem rotateFun_one (u : I) (f : D 1 ℝ) (m : ℝ) :
    rotateFun u f m 1 = f u + f 1 - m - f 0 := by
  change (if (u : ℝ) + 1 ≤ 1 then f (projIcc 0 1 zero_le_one ((u : ℝ) + 1)) - m
    else f (projIcc 0 1 zero_le_one ((u : ℝ) + 1 - 1)) + f 1 - m - f 0) = _
  by_cases h : u = 0
  · subst u
    change (if (0 : ℝ) + 1 ≤ 1 then f (projIcc 0 1 zero_le_one (0 + 1)) - m
      else _) = _
    rw [zero_add, ite_eq_left le_rfl, projIcc_right]
    change f 1 - m = _
    ring
  · have hu : (0 : ℝ) < u := lt_of_le_of_ne u.property.1
      (fun he => h (Subtype.ext he.symm))
    rw [ite_eq_right (by linarith), add_sub_cancel_right, projIcc_eq]

/-- The complementary rotation cancels the initial rotation and the subtracted level. -/
private theorem rotateFun_complement (u : I) (f : D 1 ℝ) (m : ℝ) (t : I) :
    let g : D 1 ℝ := ⟨rotateFun u f m, isCadlag_rotate f u m⟩
    rotateFun (σ u) g (g (σ u)) t = f t - f 0 := by
  intro g
  have hg (s : I) : g s = rotateFun u f m s := rfl
  have ha : ((σ u : I) : ℝ) = 1 - u := rfl
  have hseam : (u : ℝ) + (σ u : I) = 1 := by linarith
  have hs : g (σ u) = f 1 - m := by
    rw [hg, rotateFun, hseam, ite_eq_left le_rfl, projIcc_right]
    rfl
  by_cases ht : t = 0
  · subst t
    rw [rotateFun_zero, sub_self, sub_self]
  by_cases h : ((σ u : I) : ℝ) + t ≤ 1
  · have hs' : ((σ u : I) : ℝ) + t ∈ I :=
      ⟨add_nonneg (σ u).property.1 t.property.1, h⟩
    have harg : (u : ℝ) + (⟨_, hs'⟩ : I) = 1 + t := by
      change (u : ℝ) + (((σ u : I) : ℝ) + t) = _
      linarith
    have hpos : (0 : ℝ) < t := lt_of_le_of_ne t.property.1
      (fun he => ht (Subtype.ext he.symm))
    rw [rotateFun, ite_eq_left h, projIcc_of_mem _ hs', hs, hg, rotateFun,
      harg, ite_eq_right (by linarith), add_sub_cancel_left, projIcc_eq]
    ring
  · have hs' : ((σ u : I) : ℝ) + t - 1 ∈ I := by
      constructor <;> linarith [(σ u).property.2, t.property.2]
    have harg : (u : ℝ) + (⟨_, hs'⟩ : I) = t := by
      change (u : ℝ) + (((σ u : I) : ℝ) + t - 1) = _
      linarith
    rw [rotateFun, ite_eq_right h, projIcc_of_mem _ hs', hs, hg, hg 1, hg 0,
      rotateFun_one, rotateFun_zero, rotateFun, harg, ite_eq_left t.property.2, projIcc_eq]
    ring

/-- Complementary centered rotations around the two sides of the minimum cancel. -/
private theorem rotateFun_anchor_vervaatD {f : D 1 ℝ} (h0 : f 0 = 0) (t : I) :
    rotateFun (σ (vervaatTime f)) (vervaatD f)
      (vervaatD f (σ (vervaatTime f))) t = f t := by
  have h := rotateFun_complement (vervaatTime f) f (⨅ s, f s) t
  change rotateFun (σ (vervaatTime f)) (vervaatD f)
    (vervaatD f (σ (vervaatTime f))) t = f t - f 0 at h
  rwa [h0, sub_zero] at h

/-- Terminal left limit of the shift at a positive time: a jump of `f` at `u` becomes a terminal
jump of the shifted path. -/
theorem leftLim_excursionCyclicShift_one {u : I} (f : D 1 ℝ) (hu : 0 < (u : ℝ)) :
    Function.leftLim (excursionCyclicShift u f) 1 = Function.leftLim f u + f 1 - f u - f 0 := by
  have hs : 1 < (u : ℝ) + (1 : I) := by
    change 1 < (u : ℝ) + 1
    linarith
  change Function.leftLim (rotateFun u f (f u)) 1 = _
  rw [leftLim_rotateFun_of_one_lt_add f (f u) hs]
  have he : (⟨(u : ℝ) + (1 : I) - 1, by linarith,
      by simpa only [Icc.coe_one, add_sub_cancel_right] using u.property.2⟩ : I) = u :=
    Subtype.ext (by change (u : ℝ) + 1 - 1 = u; ring)
  rw [he]

/-- The shift at time `0` is `t ↦ f t - f 0`. -/
@[simp] theorem excursionCyclicShift_zero_apply (f : D 1 ℝ) (t : I) :
    excursionCyclicShift 0 f t = f t - f 0 := by
  rw [excursionCyclicShift_apply_of_add_le f (by simpa using t.2.2)]
  congr 2
  exact Subtype.ext (by simp)

/-- The shifts at the two endpoints coincide. -/
@[simp] theorem excursionCyclicShift_one (f : D 1 ℝ) :
    excursionCyclicShift 1 f = excursionCyclicShift 0 f := by
  ext t
  by_cases ht : (t : ℝ) = 0
  · have ht' : t = 0 := Subtype.ext ht
    subst t
    simp
  · have ht' : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    have hs : 1 < ((1 : I) : ℝ) + t := by
      change 1 < 1 + (t : ℝ)
      linarith
    rw [excursionCyclicShift_apply_of_one_lt_add f hs, excursionCyclicShift_zero_apply]
    have he : (⟨((1 : I) : ℝ) + t - 1, by linarith,
        by simpa only [Icc.coe_one, add_sub_cancel_left] using t.property.2⟩ : I) = t :=
      Subtype.ext (by change 1 + (t : ℝ) - 1 = t; ring)
    rw [he]
    ring

/-- The shift is jointly Borel in the path and the time. -/
theorem measurable_excursionCyclicShift_uncurry :
    Measurable (fun p : D 1 ℝ × I => excursionCyclicShift p.2 p.1) := by
  apply Measurable.of_comap_le
  have hspace : (instMeasurableSpace : MeasurableSpace (D 1 ℝ)) =
      ⨆ t : I, MeasurableSpace.comap (fun f : D 1 ℝ => f t)
        (inferInstance : MeasurableSpace ℝ) := by
    simpa only [mem_univ, iSup_pos] using
      (measurableSpace_eq_iSup_comap_eval (T := 1) (E := ℝ) (S := univ)
        dense_univ zero_le_one (mem_univ _))
  conv_lhs => rw [hspace]
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  have hu : Measurable (fun p : D 1 ℝ × I => ((p.2 : ℝ) + (t : ℝ))) :=
    (measurable_snd.subtype_coe).add_const _
  have ha : Measurable (fun p : D 1 ℝ × I =>
      projIcc 0 1 zero_le_one ((p.2 : ℝ) + t)) :=
    continuous_projIcc.measurable.comp hu
  have hb : Measurable (fun p : D 1 ℝ × I =>
      projIcc 0 1 zero_le_one ((p.2 : ℝ) + t - 1)) :=
    continuous_projIcc.measurable.comp (hu.sub_const _)
  simp only [Function.comp_def, excursionCyclicShift_apply]
  exact Measurable.ite (measurableSet_le hu (measurable_const (a := (1 : ℝ))))
      ((measurable_eval₂.comp (measurable_fst.prodMk ha)).sub
        (measurable_eval₂.comp (measurable_fst.prodMk measurable_snd)))
      ((((measurable_eval₂.comp (measurable_fst.prodMk hb)).add
        ((measurable_eval 1).comp measurable_fst)).sub
        (measurable_eval₂.comp (measurable_fst.prodMk measurable_snd))).sub
        ((measurable_eval 0).comp measurable_fst))

/-- The shift at a fixed time is Borel. -/
@[fun_prop] theorem measurable_excursionCyclicShift (u : I) :
    Measurable (excursionCyclicShift u) := by
  exact measurable_excursionCyclicShift_uncurry.comp (measurable_id.prodMk measurable_const)

/-- Value of the anchor time. -/
@[simp] theorem coe_bridgeAnchorTime (f : D 1 ℝ) :
    (bridgeAnchorTime f : ℝ) = 1 - vervaatTime f := by
  rfl

/-- The anchor time is Borel. -/
@[fun_prop] theorem measurable_bridgeAnchorTime : Measurable bridgeAnchorTime := by
  exact unitInterval.measurable_symm.comp measurable_vervaatTime

/-- When the infimum is attained as a value at `vervaatTime f`, the Vervaat transform is the
centered cyclic shift at `vervaatTime f`. -/
theorem vervaatD_eq_excursionCyclicShift {f : D 1 ℝ}
    (h : f (vervaatTime f) = ⨅ s, f s) :
    vervaatD f = excursionCyclicShift (vervaatTime f) f := by
  ext t
  rw [excursionCyclicShift_apply]
  change (if _ then _ else _) = _
  simp only [← h]
  rfl

/-- Shifting the Vervaat transform at the anchor time recovers a path starting at zero.
The complementary rotations cancel the subtracted level and the wrap corrections. -/
theorem excursionCyclicShift_bridgeAnchorTime_vervaatD {f : D 1 ℝ} (h0 : f 0 = 0) :
    excursionCyclicShift (bridgeAnchorTime f) (vervaatD f) = f := by
  ext t
  exact rotateFun_anchor_vervaatD h0 t

/-- Reversed window before the anchor: for `s < u`, the bridge reversal of the shift at time `s`
is `f u - f ((u - s)-) - f 1 + f 0`. For pinned `f` at `s = 0 < u` this gives the
totalized value `f u - Function.leftLim f u`, zero at continuity points. -/
theorem reverseBridge_excursionCyclicShift_apply_of_lt {u s : I} (f : D 1 ℝ)
    (hs : (s : ℝ) < u) :
    reverseBridge (excursionCyclicShift u f) s =
      f u - Function.leftLim f ⟨(u : ℝ) - s, by linarith, by linarith [u.2.2, s.2.1]⟩ -
        f 1 + f 0 := by
  have hur : 1 < (u : ℝ) + (σ s : I) := by simp; linarith
  have h := leftLim_rotateFun_of_one_lt_add (u := u) (r := σ s) f (f u) hur
  rw [reverseBridge_apply]
  change -Function.leftLim (rotateFun u f (f u)) (σ s) = _
  rw [h]
  have hz : (⟨(u : ℝ) + (σ s : I) - 1, by simp; linarith,
      by simp; linarith [u.2.2, s.2.1]⟩ : I) =
      ⟨(u : ℝ) - s, by linarith, by linarith [u.2.2, s.2.1]⟩ := by
    apply Subtype.ext
    change (u : ℝ) + (1 - (s : ℝ)) - 1 = (u : ℝ) - s
    ring
  rw [hz]
  ring

/-- Reversed window after the wrap: for `u ≤ s < 1`, the bridge reversal of the shift at time
`s` is `f u - f ((1 + u - s)-)`. At `s = u` this uses the terminal left limit `f (1-)`,
including when `s = u = 0`. -/
theorem reverseBridge_excursionCyclicShift_apply_of_le {u s : I} (f : D 1 ℝ)
    (hus : (u : ℝ) ≤ s) (hs1 : (s : ℝ) < 1) :
    reverseBridge (excursionCyclicShift u f) s =
      f u - Function.leftLim f ⟨1 + u - s, by linarith [u.2.1], by linarith⟩ := by
  have hr : 0 < ((σ s : I) : ℝ) := sub_pos.mpr hs1
  have hur : (u : ℝ) + (σ s : I) ≤ 1 := by simp; linarith
  have h := leftLim_rotateFun_of_add_le (u := u) (r := σ s) f (f u) hr hur
  rw [reverseBridge_apply]
  change -Function.leftLim (rotateFun u f (f u)) (σ s) = _
  rw [h]
  have hz : (⟨(u : ℝ) + (σ s : I), add_nonneg u.property.1 (σ s).property.1, hur⟩ : I) =
      ⟨1 + u - s, by linarith [u.2.1], by linarith⟩ := by
    apply Subtype.ext
    change (u : ℝ) + (1 - (s : ℝ)) = 1 + (u : ℝ) - s
    ring
  rw [hz]
  ring

/-- The anchor time of the stable bridge is uniform on `[0,1]`. This follows by reflecting
`map_vervaatTime_stableBridgeLaw` via `unitInterval.measurePreserving_symm`. -/
theorem map_bridgeAnchorTime_stableBridgeLaw {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    (stableBridgeLaw θ : Measure (D 1 ℝ)).map bridgeAnchorTime = (volume : Measure I) := by
  have ht : (stableBridgeLaw θ : Measure (D 1 ℝ)).map vervaatTime = (volume : Measure I) := by
    apply (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective
    rw [Measure.map_map measurable_subtype_coe measurable_vervaatTime,
      unitInterval.measurePreserving_coe.map_eq]
    exact map_vervaatTime_stableBridgeLaw hθ
  have h := congrArg (Measure.map σ) ht
  rw [Measure.map_map unitInterval.measurable_symm measurable_vervaatTime,
    unitInterval.measurePreserving_symm.map_eq] at h
  exact h

private noncomputable def approxIndex (M : ℕ) (x : I) : Fin (M + 1) :=
  ⟨min M ⌊((M : ℝ) + 1) * x⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

private noncomputable def approxTime (M : ℕ) (x : I) : I :=
  gridTime M (approxIndex M x)

private theorem tendsto_approxTime (x : I) :
    Tendsto (fun M => (approxTime M x : ℝ)) atTop (𝓝 (x : ℝ)) := by
  let N : ℕ → ℝ := fun M => (M : ℝ) + 1
  let q : ℕ → ℕ := fun M => min M ⌊(N M) * x⌋₊
  have hN (M : ℕ) : 0 < N M := by dsimp [N]; positivity
  have hz (M : ℕ) : 0 ≤ N M * x := mul_nonneg (hN M).le x.property.1
  have hq (M : ℕ) : (approxTime M x : ℝ) = (q M : ℝ) / N M :=
    gridTime_coe M _ (approxIndex M x).isLt.le
  have hupper (M : ℕ) : (approxTime M x : ℝ) ≤ x := by
    rw [hq]
    apply (div_le_iff₀ (hN M)).2
    exact (Nat.cast_le.mpr (min_le_right M _)).trans
      (by simpa only [mul_comm] using Nat.floor_le (hz M))
  have hlower (M : ℕ) : x - 1 / N M ≤ (approxTime M x : ℝ) := by
    rw [hq, le_div_iff₀ (hN M), sub_mul, div_mul_cancel₀ 1 (hN M).ne']
    dsimp [q]
    rw [Nat.cast_min, le_min_iff]
    constructor
    · have hmul := mul_le_mul_of_nonneg_right x.property.2 (hN M).le
      dsimp [N] at hmul
      linarith
    · linarith [Nat.lt_floor_add_one (N M * (x : ℝ))]
  have hone : Tendsto (fun M : ℕ => 1 / N M) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hleft : Tendsto (fun M => (x : ℝ) - 1 / N M) atTop (𝓝 (x : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (x : ℝ))).sub hone
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft tendsto_const_nhds
    (Eventually.of_forall hlower) (Eventually.of_forall hupper)

private def circleTime (t : I) : UnitAddCircle :=
  ((t : ℝ) : UnitAddCircle)

private noncomputable def timeRep (x : UnitAddCircle) : I :=
  let r := AddCircle.equivIoc (1 : ℝ) 0 x
  ⟨r, r.property.1.le, by simpa only [zero_add] using r.property.2⟩

private theorem circleTime_timeRep (x : UnitAddCircle) : circleTime (timeRep x) = x :=
  AddCircle.coe_equivIoc

private theorem timeRep_circleTime {t : I} (ht : (0 : ℝ) < t) :
    timeRep (circleTime t) = t := by
  have ht' : (t : ℝ) ∈ Ioc 0 (0 + 1) := ⟨ht, by simpa only [zero_add] using t.property.2⟩
  apply Subtype.ext
  change (AddCircle.equivIoc (1 : ℝ) 0 (circleTime t) : ℝ) = t
  rw [circleTime, AddCircle.equivIoc_coe_eq ht']

private noncomputable def circlePath (f : D 1 ℝ) (x : UnitAddCircle) : ℝ := f (timeRep x)

private theorem circlePath_eval {f : D 1 ℝ} (hp : f 1 = f 0) (t : I) :
    circlePath f (circleTime t) = f t := by
  by_cases ht : (0 : ℝ) < t
  · rw [circlePath, timeRep_circleTime ht]
  · have hzero : t = 0 := Subtype.ext (le_antisymm (le_of_not_gt ht) t.property.1)
    have hcircle : circleTime 0 = circleTime 1 := by
      change ((0 : ℝ) : UnitAddCircle) = ((1 : ℝ) : UnitAddCircle)
      rw [AddCircle.coe_period, AddCircle.coe_zero]
    rw [hzero, hcircle, circlePath, timeRep_circleTime (by norm_num), hp]

private theorem rotateFun_circle {f : D 1 ℝ} (hp : f 1 = f 0) (u t : I) (m : ℝ) :
    rotateFun u f m t = circlePath f (circleTime u + circleTime t) - m := by
  rw [rotateFun]
  by_cases h : (u : ℝ) + t ≤ 1
  · have hmem : (u : ℝ) + t ∈ I := ⟨add_nonneg u.property.1 t.property.1, h⟩
    have he : circleTime ⟨_, hmem⟩ = circleTime u + circleTime t := AddCircle.coe_add 1 _ _
    rw [ite_eq_left h, projIcc_of_mem _ hmem, ← he, circlePath_eval hp]
  · have hmem : (u : ℝ) + t - 1 ∈ I := by
      constructor <;> linarith [u.property.2, t.property.2]
    have he : circleTime ⟨_, hmem⟩ = circleTime u + circleTime t := by
      change (((u : ℝ) + t - 1 : ℝ) : UnitAddCircle) =
        ((u : ℝ) : UnitAddCircle) + ((t : ℝ) : UnitAddCircle)
      rw [AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_period, sub_zero]
    rw [ite_eq_right h, projIcc_of_mem _ hmem, ← he, circlePath_eval hp, hp]
    ring

private theorem gridTime_add_circle (M : ℕ) (a b : Fin (M + 1)) :
    circleTime (gridTime M (a + b : Fin (M + 1))) =
      circleTime (gridTime M a) + circleTime (gridTime M b) := by
  have ha := a.isLt
  have hb := b.isLt
  have hd : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  unfold circleTime
  rw [gridTime_coe _ _ (a + b).isLt.le, gridTime_coe _ _ ha.le, gridTime_coe _ _ hb.le,
    ← AddCircle.coe_add, ← add_div, ← Nat.cast_add]
  rw [Fin.val_add]
  by_cases h : (a : ℕ) + b < M + 1
  · rw [Nat.mod_eq_of_lt h]
  · have hle : M + 1 ≤ (a : ℕ) + b := by omega
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega), Nat.cast_sub hle,
      sub_div, Nat.cast_succ, div_self hd.ne', AddCircle.coe_sub,
      AddCircle.coe_period, sub_zero]

private theorem gridShift_eq {f : D 1 ℝ} (hp : f 1 = f 0) (M : ℕ)
    (a b : Fin (M + 1)) :
    rotateFun (gridTime M a) f (f (gridTime M a)) (gridTime M b) =
      bridgeGridValues M f (a + b) - bridgeGridValues M f a := by
  rw [rotateFun_circle hp, ← gridTime_add_circle, circlePath_eval hp]
  rfl

private theorem tendsto_ite_common {F G : ℕ → ℝ} {v : ℝ} {p : ℕ → Prop}
    [DecidablePred p] (hF : Tendsto F atTop (𝓝 v)) (hG : Tendsto G atTop (𝓝 v)) :
    Tendsto (fun n => if p n then F n else G n) atTop (𝓝 v) := by
  apply tendsto_def.mpr
  intro s hs
  filter_upwards [tendsto_def.mp hF s hs, tendsto_def.mp hG s hs] with n hnF hnG
  change (if p n then F n else G n) ∈ s
  split <;> assumption

private theorem tendsto_rotateFun {f : D 1 ℝ} {u t : I}
    (hu : ContinuousAt f u)
    (hA : ContinuousAt f (projIcc 0 1 zero_le_one ((u : ℝ) + t)))
    (hB : ContinuousAt f (projIcc 0 1 zero_le_one ((u : ℝ) + t - 1))) :
    Tendsto (fun n => rotateFun (approxTime n u) f (f (approxTime n u)) (approxTime n t))
      atTop (𝓝 (rotateFun u f (f u) t)) := by
  let v : ℕ → ℝ := fun n => (approxTime n u : ℝ) + approxTime n t
  have hv : Tendsto v atTop (𝓝 ((u : ℝ) + t)) :=
    (tendsto_approxTime u).add (tendsto_approxTime t)
  have hu' := hu.tendsto.comp (tendsto_subtype_rng.mpr (tendsto_approxTime u))
  have hF := (hA.tendsto.comp (continuous_projIcc.continuousAt.tendsto.comp hv)).sub hu'
  have hG := ((((hB.tendsto.comp (continuous_projIcc.continuousAt.tendsto.comp
    (hv.sub_const 1))).add_const (f 1)).sub hu').sub_const (f 0))
  change Tendsto (fun n => if v n ≤ 1 then _ else _) _ _
  rw [rotateFun]
  rcases lt_trichotomy ((u : ℝ) + t) 1 with h | h | h
  · rw [ite_eq_left h.le]
    exact hF.congr' ((hv.eventually (eventually_le_nhds h)).mono
      (fun _ hn => (ite_eq_left hn).symm))
  · rw [ite_eq_left h.le]
    have he : f (projIcc 0 1 zero_le_one ((u : ℝ) + t - 1)) + f 1 - f u - f 0 =
        f (projIcc 0 1 zero_le_one ((u : ℝ) + t)) - f u := by
      rw [h, sub_self, projIcc_left, projIcc_right]
      change f 0 + f 1 - f u - f 0 = f 1 - f u
      ring
    rw [he] at hG
    exact tendsto_ite_common hF hG
  · rw [ite_eq_right h.not_ge]
    exact hG.congr' ((hv.eventually (eventually_gt_nhds h)).mono
      (fun _ hn => (ite_eq_right hn.not_ge).symm))

private noncomputable def gridShift (s : Finset I) (u : I) (M : ℕ) (f : D 1 ℝ) : s → ℝ :=
  fun i => excursionCyclicShift (approxTime M u) f (approxTime M i)

private noncomputable def gridPlain (s : Finset I) (M : ℕ) (f : D 1 ℝ) : s → ℝ :=
  fun i => f (approxTime M i)

private theorem measurable_gridShift (s : Finset I) (u : I) (M : ℕ) :
    Measurable (gridShift s u M) :=
  Measurable.of_eval fun i => (measurable_eval (approxTime M i)).comp
    (measurable_excursionCyclicShift (approxTime M u))

private theorem measurable_gridPlain (s : Finset I) (M : ℕ) : Measurable (gridPlain s M) :=
  Measurable.of_eval fun i => measurable_eval (approxTime M i)

private theorem law_gridShift {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (s : Finset I) (u : I) (M : ℕ) :
    (stableBridgeLaw θ).map (gridShift s u M) = (stableBridgeLaw θ).map (gridPlain s M) := by
  apply ProbabilityMeasure.toMeasure_injective
  let k := approxIndex M u
  let sel : (Fin (M + 1) → ℝ) → s → ℝ := fun v i => v (approxIndex M i)
  have hsel : Measurable sel := Measurable.of_eval fun i => measurable_pi_apply (approxIndex M i)
  have hc : Measurable (fun (f : D 1 ℝ) (i : Fin (M + 1)) =>
      bridgeGridValues M f (i + k) - bridgeGridValues M f k) :=
    Measurable.of_eval fun i => ((measurable_pi_apply (i + k)).comp
      (measurable_bridgeGridValues M)).sub
        ((measurable_pi_apply k).comp (measurable_bridgeGridValues M))
  have hp : Measurable (fun (f : D 1 ℝ) (i : Fin (M + 1)) =>
      bridgeGridValues M f i - bridgeGridValues M f 0) :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).comp
      (measurable_bridgeGridValues M)).sub
        ((measurable_pi_apply 0).comp (measurable_bridgeGridValues M))
  have h := congrArg (Measure.map sel) (bridgeGridValues_centered_shift hθ M k)
  rw [Measure.map_map hsel hc, Measure.map_map hsel hp] at h
  have h₁ : (sel ∘ (fun (f : D 1 ℝ) i =>
      bridgeGridValues M f (i + k) - bridgeGridValues M f k)) =ᵐ[
        (stableBridgeLaw θ : Measure (D 1 ℝ))] gridShift s u M := by
    filter_upwards [stableBridgeLaw_endpoints hθ] with f hf
    funext i
    change bridgeGridValues M f (approxIndex M i + k) - bridgeGridValues M f k =
      rotateFun (gridTime M k) f (f (gridTime M k)) (gridTime M (approxIndex M i))
    rw [gridShift_eq (hf.2.1.trans hf.1.symm), add_comm (approxIndex M i) k]
  have h₂ : (sel ∘ (fun (f : D 1 ℝ) i =>
      bridgeGridValues M f i - bridgeGridValues M f 0)) =ᵐ[
        (stableBridgeLaw θ : Measure (D 1 ℝ))] gridPlain s M := by
    filter_upwards [stableBridgeLaw_endpoints hθ] with f hf
    funext i
    change f (approxTime M i) - f (gridTime M 0) = f (approxTime M i)
    rw [gridTime_zero, hf.1, sub_zero]
  rw [Measure.map_congr h₁, Measure.map_congr h₂] at h
  change (stableBridgeLaw θ : Measure (D 1 ℝ)).map (gridShift s u M) =
    (stableBridgeLaw θ : Measure (D 1 ℝ)).map (gridPlain s M)
  exact h

/-- **Cyclic stationarity.** The stable bridge law is invariant under the centered cyclic shift
at any fixed time. -/
theorem map_excursionCyclicShift_stableBridgeLaw {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (u : I) :
    (stableBridgeLaw θ : Measure (D 1 ℝ)).map (excursionCyclicShift u) =
      (stableBridgeLaw θ : Measure (D 1 ℝ)) := by
  let shift : D 1 ℝ → D 1 ℝ := excursionCyclicShift u
  have hprob : (stableBridgeLaw θ).map shift = stableBridgeLaw θ := by
    apply ext_of_finiteDimensional dense_univ zero_le_one (mem_univ _)
    intro s _
    let ev : D 1 ℝ → s → ℝ := fun f i => f i
    have hev : Measurable ev := Measurable.of_eval fun i => measurable_eval i.val
    have hshift : Tendsto (fun M => (stableBridgeLaw θ).map (gridShift s u M)) atTop
        (𝓝 ((stableBridgeLaw θ).map (ev ∘ shift))) := by
      apply tendsto_probabilityMeasure_map_of_ae_tendsto (stableBridgeLaw θ)
        (measurable_gridShift s u) (hev.comp (measurable_excursionCyclicShift u))
      have hc : ∀ᵐ f : D 1 ℝ ∂(stableBridgeLaw θ : Measure (D 1 ℝ)), ∀ i : s,
          ContinuousAt f (projIcc 0 1 zero_le_one ((u : ℝ) + i.val)) ∧
          ContinuousAt f (projIcc 0 1 zero_le_one ((u : ℝ) + i.val - 1)) := by
        rw [ae_all_iff]
        exact fun i => (stableBridgeLaw_ae_continuousAt hθ _).and
          (stableBridgeLaw_ae_continuousAt hθ _)
      filter_upwards [hc, stableBridgeLaw_ae_continuousAt hθ u] with f hfc hfu
      apply tendsto_pi_nhds.mpr
      exact fun i => tendsto_rotateFun hfu (hfc i).1 (hfc i).2
    have hplain : Tendsto (fun M => (stableBridgeLaw θ).map (gridPlain s M)) atTop
        (𝓝 ((stableBridgeLaw θ).map ev)) := by
      apply tendsto_probabilityMeasure_map_of_ae_tendsto (stableBridgeLaw θ)
        (measurable_gridPlain s) hev
      have hc : ∀ᵐ f : D 1 ℝ ∂(stableBridgeLaw θ : Measure (D 1 ℝ)), ∀ i : s,
          ContinuousAt f i.val := ae_all_iff.mpr fun i => stableBridgeLaw_ae_continuousAt hθ _
      filter_upwards [hc] with f hf
      exact tendsto_pi_nhds.mpr fun i =>
        (hf i).tendsto.comp (tendsto_subtype_rng.mpr (tendsto_approxTime i.val))
    simp_rw [law_gridShift hθ] at hshift
    calc
      ((stableBridgeLaw θ).map shift).map ev = (stableBridgeLaw θ).map (ev ∘ shift) := by
        apply ProbabilityMeasure.toMeasure_injective
        change ((stableBridgeLaw θ : Measure (D 1 ℝ)).map shift).map ev =
          (stableBridgeLaw θ : Measure (D 1 ℝ)).map (ev ∘ shift)
        exact Measure.map_map hev (measurable_excursionCyclicShift u)
      _ = (stableBridgeLaw θ).map ev := tendsto_nhds_unique hshift hplain
  exact congrArg (fun Q : ProbabilityMeasure (D 1 ℝ) => (Q : Measure (D 1 ℝ))) hprob

private theorem measurable_circleTime : Measurable circleTime :=
  AddCircle.measurable_mk'.comp measurable_subtype_coe

private theorem measurePreserving_timeRep :
    MeasurePreserving timeRep (volume : Measure UnitAddCircle) (volume : Measure I) := by
  let S := Ioc (0 : ℝ) (0 + 1)
  let r := AddCircle.measurableEquivIoc (1 : ℝ) 0
  have hr : MeasurePreserving r volume (volume.comap (Subtype.val : S → ℝ)) :=
    AddCircle.measurePreserving_equivIoc 1
  have hm : Measurable timeRep := by
    unfold timeRep
    have he : Measurable (fun x : UnitAddCircle => (r x : ℝ)) :=
      measurable_subtype_coe.comp hr.measurable
    exact he.subtype_mk
  refine ⟨hm, ?_⟩
  apply (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective
  rw [unitInterval.measurePreserving_coe.map_eq, Measure.map_map measurable_subtype_coe hm]
  have hc := (measurePreserving_subtype_coe (s := S) measurableSet_Ioc).comp hr
  change volume.map (Subtype.val ∘ r) = _
  rw [hc.map_eq]
  change volume.restrict (Ioc (0 : ℝ) (0 + 1)) = _
  rw [zero_add, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private theorem measurePreserving_circleTime :
    MeasurePreserving circleTime (volume : Measure I) (volume : Measure UnitAddCircle) := by
  refine ⟨measurable_circleTime, ?_⟩
  rw [← measurePreserving_timeRep.map_eq, Measure.map_map measurable_circleTime
    measurePreserving_timeRep.measurable]
  have h : circleTime ∘ timeRep = id := funext circleTime_timeRep
  rw [h, Measure.map_id]

private theorem measurePreserving_rotatedTime (a : I) :
    MeasurePreserving (fun u : I => timeRep (circleTime a + circleTime u)) volume volume :=
  measurePreserving_timeRep.comp
    ((measurePreserving_add_left volume (circleTime a)).comp measurePreserving_circleTime)

private theorem circleTime_symm (t : I) : circleTime (σ t) = -circleTime t := by
  change (((1 - (t : ℝ)) : ℝ) : UnitAddCircle) = _
  rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub]
  rfl

private def goodMinimum (f : D 1 ℝ) : Prop :=
  (vervaatTime f : ℝ) < 1 ∧ f (vervaatTime f) = ⨅ s, f s ∧
    ∀ t : I, f t = (⨅ s, f s) → t = vervaatTime f

private theorem ae_goodMinimum {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f ∂(stableBridgeLaw θ : Measure (D 1 ℝ)), goodMinimum f := by
  filter_upwards [stableBridgeLaw_ae_minimum hθ] with f hf
  have hm := min_leftLim_vervaatTime f
  have hl := (hf.2.2.1.continuousWithinAt (s := Iic (vervaatTime f))).leftLim_eq
  rw [hl, min_self] at hm
  refine ⟨hf.2.1.2, hm, fun t ht => hf.2.2.2 t ?_⟩
  exact le_antisymm ((min_le_right _ _).trans_eq ht) (iInf_le_genVal f t)

private theorem excursionCyclicShift_endpoints (u : I) {f : D 1 ℝ} (hp : f 1 = f 0) :
    excursionCyclicShift u f 1 = excursionCyclicShift u f 0 := by
  rw [excursionCyclicShift_apply_one, excursionCyclicShift_apply_zero, hp, sub_self]

private theorem circlePath_rotate (u : I) {f : D 1 ℝ} (hp : f 1 = f 0) (x : UnitAddCircle) :
    circlePath (excursionCyclicShift u f) x = circlePath f (circleTime u + x) - f u := by
  change rotateFun u f (f u) (timeRep x) = _
  rw [rotateFun_circle hp, circleTime_timeRep]

private theorem rotatedVervaat (u : I) {f : D 1 ℝ} (hp : f 1 = f 0)
    (hf : goodMinimum f) (hb : goodMinimum (excursionCyclicShift u f)) :
    let b := excursionCyclicShift u f
    (vervaatD b, bridgeAnchorTime b) =
      (vervaatD f, timeRep (circleTime (bridgeAnchorTime f) + circleTime u)) := by
  intro b
  let k := vervaatTime f
  let l := vervaatTime b
  let w := timeRep (circleTime k - circleTime u)
  let z := timeRep (circleTime u + circleTime l)
  have hbval (t : I) : b t = circlePath f (circleTime u + circleTime t) - f u :=
    rotateFun_circle hp u t (f u)
  have hw : b w = f k - f u := by
    rw [hbval, show circleTime w = circleTime k - circleTime u from circleTime_timeRep _,
      show circleTime u + (circleTime k - circleTime u) = circleTime k by abel,
      circlePath_eval hp]
  have hz : b l = f z - f u := hbval l
  have hle : b l ≤ b w := hb.2.1.trans_le (ciInf_le (isBounded_range b).bddBelow w)
  have hge : f k ≤ f z := hf.2.1.trans_le (ciInf_le (isBounded_range f).bddBelow z)
  have hzk : f z = f k := by linarith
  have htime : circleTime u + circleTime l = circleTime k := calc
    _ = circleTime z := (circleTime_timeRep _).symm
    _ = circleTime k := congrArg circleTime (hf.2.2 z (hzk.trans hf.2.1))
  have hm : (⨅ s, b s) = (⨅ s, f s) - f u := by
    rw [← hb.2.1, hz, hzk, hf.2.1]
  apply Prod.ext
  · ext t
    calc
      vervaatD b t = circlePath b (circleTime l + circleTime t) - (⨅ s, b s) :=
        rotateFun_circle (excursionCyclicShift_endpoints u hp) l t _
      _ = circlePath f (circleTime k + circleTime t) - (⨅ s, f s) := by
        rw [show b = excursionCyclicShift u f from rfl, circlePath_rotate u hp,
          ← add_assoc, htime, hm]
        ring
      _ = vervaatD f t := (rotateFun_circle hp k t _).symm
  · have hpositive : (0 : ℝ) < (σ l : I) := sub_pos.mpr hb.1
    change σ l = timeRep (circleTime (σ k) + circleTime u)
    rw [← timeRep_circleTime hpositive]
    congr 1
    rw [circleTime_symm, circleTime_symm, ← htime]
    abel

private theorem map_uniform_excursionCyclicShift {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ((stableBridgeLaw θ : Measure (D 1 ℝ)).prod (volume : Measure I)).map
        (fun p => excursionCyclicShift p.2 p.1) = (stableBridgeLaw θ : Measure (D 1 ℝ)) := by
  ext s hs
  have hS := measurable_excursionCyclicShift_uncurry
  rw [Measure.map_apply hS hs, Measure.prod_apply_symm (hS hs)]
  have h (u : I) : (stableBridgeLaw θ : Measure (D 1 ℝ))
      ((fun f => (f, u)) ⁻¹' ((fun p : D 1 ℝ × I => excursionCyclicShift p.2 p.1) ⁻¹' s)) =
        (stableBridgeLaw θ : Measure (D 1 ℝ)) s := by
    change (stableBridgeLaw θ : Measure (D 1 ℝ))
      ((fun f => excursionCyclicShift u f) ⁻¹' s) = _
    rw [← Measure.map_apply (measurable_excursionCyclicShift u) hs,
      map_excursionCyclicShift_stableBridgeLaw hθ u]
  simp_rw [h, lintegral_const, measure_univ, mul_one]

/-- **Joint Vervaat law.** The Vervaat transform and the anchor time of the stable bridge are
independent, with laws `levyExcLaw θ` and uniform. -/
theorem map_vervaatD_bridgeAnchorTime_stableBridgeLaw {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    (stableBridgeLaw θ : Measure (D 1 ℝ)).map (fun f => (vervaatD f, bridgeAnchorTime f)) =
      (levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure I) := by
  let μ := (stableBridgeLaw θ : Measure (D 1 ℝ))
  let ν := (volume : Measure I)
  let S : D 1 ℝ × I → D 1 ℝ := fun p => excursionCyclicShift p.2 p.1
  let V : D 1 ℝ → D 1 ℝ × I := fun f => (vervaatD f, bridgeAnchorTime f)
  let R : D 1 ℝ × I → D 1 ℝ × I := fun p =>
    (vervaatD p.1, timeRep (circleTime (bridgeAnchorTime p.1) + circleTime p.2))
  have hS : Measurable S := measurable_excursionCyclicShift_uncurry
  have hV : Measurable V := measurable_vervaatD.prodMk measurable_bridgeAnchorTime
  have hR : Measurable R := (measurable_vervaatD.comp measurable_fst).prodMk
    (measurePreserving_timeRep.measurable.comp
      (((measurable_circleTime.comp measurable_bridgeAnchorTime).comp measurable_fst).add
        (measurable_circleTime.comp measurable_snd)))
  have hmap : (μ.prod ν).map S = μ := map_uniform_excursionCyclicShift hθ
  have hb : ∀ᵐ p ∂μ.prod ν, goodMinimum (S p) := by
    apply ae_of_ae_map hS.aemeasurable
    rw [hmap]
    exact ae_goodMinimum hθ
  have h₁ : ∀ᵐ p : D 1 ℝ × I ∂μ.prod ν, p.1 1 = p.1 0 :=
    Measure.quasiMeasurePreserving_fst.ae
      ((stableBridgeLaw_endpoints hθ).mono fun _ hf => hf.2.1.trans hf.1.symm)
  have h₂ : ∀ᵐ p : D 1 ℝ × I ∂μ.prod ν, goodMinimum p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_goodMinimum hθ)
  have heq : V ∘ S =ᵐ[μ.prod ν] R := by
    filter_upwards [h₁, h₂, hb] with p hp hf hg
    exact rotatedVervaat p.2 hp hf hg
  change μ.map V = _
  rw [← hmap, Measure.map_map hV hS, Measure.map_congr heq]
  symm
  apply Measure.prod_eq
  intro C A hC hA
  rw [Measure.map_apply hR (hC.prod hA), Measure.prod_apply (hR (hC.prod hA))]
  have hsection (f : D 1 ℝ) :
      ν (Prod.mk f ⁻¹' (R ⁻¹' (C ×ˢ A))) =
        (vervaatD ⁻¹' C).indicator (fun _ => ν A) f := by
    classical
    by_cases hf : vervaatD f ∈ C
    · rw [Set.indicator_of_mem (s := vervaatD ⁻¹' C) hf]
      have hpre : Prod.mk f ⁻¹' (R ⁻¹' (C ×ˢ A)) =
          (fun u : I => timeRep (circleTime (bridgeAnchorTime f) + circleTime u)) ⁻¹' A := by
        ext u
        simp [R, hf]
      have hm := measurePreserving_rotatedTime (bridgeAnchorTime f)
      rw [hpre, ← Measure.map_apply hm.measurable hA, hm.map_eq]
    · rw [Set.indicator_of_notMem (s := vervaatD ⁻¹' C) hf]
      have hpre : Prod.mk f ⁻¹' (R ⁻¹' (C ×ˢ A)) = ∅ := by
        ext u
        simp [R, hf]
      rw [hpre, measure_empty]
  simp_rw [hsection]
  rw [lintegral_indicator (measurable_vervaatD hC), lintegral_const,
    Measure.restrict_apply_univ, mul_comm, ← Measure.map_apply measurable_vervaatD hC,
    VervaatIto.map_vervaatD_stableBridgeLaw hθ]

/-- Almost surely, shifting the Vervaat transform of the stable bridge at its anchor time
recovers the bridge. -/
theorem ae_excursionCyclicShift_bridgeAnchorTime_vervaatD {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f ∂(stableBridgeLaw θ : Measure (D 1 ℝ)),
      excursionCyclicShift (bridgeAnchorTime f) (vervaatD f) = f := by
  filter_upwards [stableBridgeLaw_endpoints hθ] with f hf
  exact excursionCyclicShift_bridgeAnchorTime_vervaatD hf.1

/-- **Random-shift law** ([CurienKortchemski2014], line 489). The centered
cyclic shift of a normalized stable excursion at an independent uniform time is a stable
bridge. -/
theorem map_excursionCyclicShift_levyExcLaw_prod {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ((levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure I)).map
        (fun p => excursionCyclicShift p.2 p.1) =
      (stableBridgeLaw θ : Measure (D 1 ℝ)) := by
  rw [← map_vervaatD_bridgeAnchorTime_stableBridgeLaw hθ, Measure.map_map
    measurable_excursionCyclicShift_uncurry
    (measurable_vervaatD.prodMk measurable_bridgeAnchorTime)]
  exact (Measure.map_congr (ae_excursionCyclicShift_bridgeAnchorTime_vervaatD hθ)).trans
    Measure.map_id

/-- For almost every excursion and independent uniform time `u`, the Vervaat transform of the
shifted path is the excursion and its anchor time is `u`. -/
theorem ae_vervaatD_excursionCyclicShift {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ p ∂(levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure I),
      vervaatD (excursionCyclicShift p.2 p.1) = p.1 ∧
        bridgeAnchorTime (excursionCyclicShift p.2 p.1) = p.2 := by
  rw [← map_vervaatD_bridgeAnchorTime_stableBridgeLaw hθ]
  rw [ae_map_iff (measurable_vervaatD.prodMk measurable_bridgeAnchorTime).aemeasurable]
  swap
  · have h := measurable_excursionCyclicShift_uncurry
    exact (measurableSet_eq_fun (measurable_vervaatD.comp h) measurable_fst).inter
      (measurableSet_eq_fun (measurable_bridgeAnchorTime.comp h) measurable_snd)
  filter_upwards [ae_excursionCyclicShift_bridgeAnchorTime_vervaatD hθ] with f hf
  rw [hf]
  exact ⟨rfl, rfl⟩

/-- **Forward window.** For `0 < a < 1` and an event `A` of full `stableProcessLaw θ a` measure
(measurability not required), the forward window `t ↦ e ((u + t) mod 1) - e u` on `[0, a]`
lies in `A` for almost every excursion `e` and independent uniform time `u`. The formula
uses the almost-sure pinning of `e`. The window is the restriction of the wrap-corrected
`excursionCyclicShift u e`. -/
theorem ae_excursionCyclicShift_right_prefix {θ a : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (ha : 0 < a)
    (ha1 : a < 1) {A : Set (D a ℝ)}
    (hA : ∀ᵐ g ∂(stableProcessLaw θ a : Measure (D a ℝ)), g ∈ A) :
    ∀ᵐ p ∂(levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure I),
      restrict (E := ℝ) ha1.le (excursionCyclicShift p.2 p.1) ∈ A := by
  have hb := (map_restrict_stableBridgeLaw_absolutelyContinuous hθ ha ha1).ae_le hA
  have hb' := ae_of_ae_map (measurable_restrict ha1.le).aemeasurable hb
  rw [← map_excursionCyclicShift_levyExcLaw_prod hθ] at hb'
  exact ae_of_ae_map measurable_excursionCyclicShift_uncurry.aemeasurable hb'

/-- **Reversed window.** For `0 < a < 1` and an event `B` of full `stableProcessLaw θ a`
measure, the càdlàg-reversed window `s ↦ -(shifted path)((1 - s)-)` on `[0, a]` lies in `B`
for almost every excursion and independent uniform time. For pinned `e` and `u > 0`,
the junk value at `s = 0` is `e u - Function.leftLim e u`, zero at continuity points.
At the seam `s = u < 1` the formula uses `e u - Function.leftLim e 1`, including `u = 0`. -/
theorem ae_excursionCyclicShift_left_prefix {θ a : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (ha : 0 < a)
    (ha1 : a < 1) {B : Set (D a ℝ)}
    (hB : ∀ᵐ g ∂(stableProcessLaw θ a : Measure (D a ℝ)), g ∈ B) :
    ∀ᵐ p ∂(levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure I),
      restrict (E := ℝ) ha1.le (reverseBridge (excursionCyclicShift p.2 p.1)) ∈ B := by
  have hb := (map_restrict_stableBridgeLaw_absolutelyContinuous hθ ha ha1).ae_le hB
  have hb' := ae_of_ae_map (measurable_restrict ha1.le).aemeasurable hb
  refine ae_of_ae_map (p := fun f => restrict (E := ℝ) ha1.le f ∈ B)
    (measurable_reverseBridge.comp measurable_excursionCyclicShift_uncurry).aemeasurable ?_
  rw [← Measure.map_map measurable_reverseBridge measurable_excursionCyclicShift_uncurry,
    map_excursionCyclicShift_levyExcLaw_prod hθ, map_reverseBridge_stableBridgeLaw hθ]
  exact hb'

/-- Both window events hold simultaneously at the same excursion and anchor. The reversed
window uses the totalized value at zero described in `ae_excursionCyclicShift_left_prefix`. -/
theorem ae_excursionCyclicShift_twoSided_prefix {θ a : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (ha : 0 < a) (ha1 : a < 1) {A B : Set (D a ℝ)}
    (hA : ∀ᵐ g ∂(stableProcessLaw θ a : Measure (D a ℝ)), g ∈ A)
    (hB : ∀ᵐ g ∂(stableProcessLaw θ a : Measure (D a ℝ)), g ∈ B) :
    ∀ᵐ p ∂(levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure I),
      restrict (E := ℝ) ha1.le (excursionCyclicShift p.2 p.1) ∈ A ∧
        restrict (E := ℝ) ha1.le (reverseBridge (excursionCyclicShift p.2 p.1)) ∈ B := by
  filter_upwards [ae_excursionCyclicShift_right_prefix hθ ha ha1 hA,
    ae_excursionCyclicShift_left_prefix hθ ha ha1 hB] with p hpA hpB
  exact ⟨hpA, hpB⟩

/-- **Countable two-sided family.** For countably many horizons `0 < a i < 1` and events of full
stable-process measure on each side, all two-sided transfers hold simultaneously. Different
horizons for the two sides can be encoded by using separate indices and taking `univ` for
the unused side at each index. The conclusion is trivial for an empty index type. -/
theorem ae_excursionCyclicShift_twoSided_countable {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {ι : Type*} [Countable ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) (ha1 : ∀ i, a i < 1)
    {A B : ∀ i, Set (D (a i) ℝ)}
    (hA : ∀ i, ∀ᵐ g ∂(stableProcessLaw θ (a i) : Measure (D (a i) ℝ)), g ∈ A i)
    (hB : ∀ i, ∀ᵐ g ∂(stableProcessLaw θ (a i) : Measure (D (a i) ℝ)), g ∈ B i) :
    ∀ᵐ p ∂(levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure I), ∀ i,
      restrict (E := ℝ) (ha1 i).le (excursionCyclicShift p.2 p.1) ∈ A i ∧
        restrict (E := ℝ) (ha1 i).le (reverseBridge (excursionCyclicShift p.2 p.1)) ∈ B i := by
  exact ae_all_iff.mpr fun i => ae_excursionCyclicShift_twoSided_prefix hθ (ha i) (ha1 i) (hA i)
    (hB i)

end BGW.StableTrees
