/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.DLoc
public import BGW.StableTrees.StableLocalLaw
import BGW.StableTrees.LadderJumpEstimateAux
import BGW.StableTrees.StableJumpCompensationAux
import BGW.StableTrees.StableLocalMarkov
public import BGW.StableTrees.ExcursionMeasureIntensity
public import BGW.StableTrees.Scalar.DensityPositive
import BGW.Probability.PoissonCharacterizationMoments
import BGW.Probability.PoissonCharacterizationLimit
public import BGW.StableTrees.ExcursionMeasureWindow
public import BGW.Probability.Stable.Power
public import BGW.StableTrees.StableLevyMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Process.Predictable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Physical jumps of the stable process and their predictable compensation

For a local càdlàg path `f`, `physicalJumpMeasure f` is the counting measure on
`ℝ≥0 × ℝ` with one atom `(s, f s - f s-)` at every strictly positive signed jump. Time zero
carries no atom because `Function.leftLim f 0 = f 0`. The intensity is `lebNN` in physical
time times `stableLevyMeasure θ` in the jump mark, not an excursion or local-time clock.
On the stable range, restriction above `truncLevel n` recovers `levyPowTrunc θ n`.
`physicalJump_compensation_predictable` identifies the compensator for every predictable test.
The normalization is that of [CurienKortchemski2014].
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees

/-- The signed jump of a local càdlàg path at a physical time. -/
noncomputable def physicalJumpSize (f : DLoc) (s : ℝ≥0) : ℝ :=
  f.1 s - Function.leftLim f.1 s

/-- The times of the strictly positive signed jumps of a local càdlàg path. -/
def physicalJumpSet (f : DLoc) : Set ℝ≥0 :=
  {s | 0 < physicalJumpSize f s}

/-- Membership in the physical jump set is strict positivity of the signed jump. -/
theorem mem_physicalJumpSet (f : DLoc) (s : ℝ≥0) :
    s ∈ physicalJumpSet f ↔ 0 < physicalJumpSize f s := by
  rfl

/-- Time zero is not a physical jump time. -/
theorem zero_notMem_physicalJumpSet (f : DLoc) : 0 ∉ physicalJumpSet f := by
  rw [mem_physicalJumpSet, physicalJumpSize, leftLim_eq_of_isBot isBot_zero, sub_self]
  exact lt_irrefl 0

/-- Positive jump times of a càdlàg path are countable; the stopping-time cover supplies the
countable enumeration, with repetitions immaterial for this set statement. -/
theorem countable_physicalJumpSet (f : DLoc) : (physicalJumpSet f).Countable := by
  let cover (n : ℕ) := (localJumpTimeCover n f).untopD 0
  apply (countable_range cover).mono
  intro s hs
  have hs₀ : 0 < s := pos_iff_ne_zero.mpr fun h => zero_notMem_physicalJumpSet f (h ▸ hs)
  obtain ⟨n, hn⟩ := localJumpTimeCover_spec.2 f s hs₀
    (sub_pos.mp ((mem_physicalJumpSet f s).mp hs)).ne'
  exact ⟨n, by simp only [cover, hn, WithTop.untopD_coe]⟩

/-- The physical positive-jump counting measure, with one unit atom per positive jump time and
its signed jump size as mark. There is no atom at time zero and no fallback count. -/
noncomputable def physicalJumpMeasure (f : DLoc) : Measure (ℝ≥0 × ℝ) :=
  Measure.sum (fun s : physicalJumpSet f =>
    Measure.dirac ((s : ℝ≥0), physicalJumpSize f s))

/-- Evaluation of the physical jump measure on a measurable set is the sum of its atom indicators.
Here `physicalJumpMeasure f` sums Dirac masses over the subtype `physicalJumpSet f` only, not over
all times. In particular, repeated stopping-time enumeration entries cannot add mass. -/
theorem physicalJumpMeasure_apply (f : DLoc) {A : Set (ℝ≥0 × ℝ)}
    (hA : MeasurableSet A) :
    physicalJumpMeasure f A =
      ∑' s : physicalJumpSet f,
        A.indicator 1 ((s : ℝ≥0), physicalJumpSize f s) := by
  rw [physicalJumpMeasure, Measure.sum_apply _ hA]
  exact tsum_congr fun s => Measure.dirac_apply' _ hA

/-- The physical jump measure has no atom on the time-zero slice. -/
theorem physicalJumpMeasure_zero_prod (f : DLoc) :
    physicalJumpMeasure f ({0} ×ˢ (Set.univ : Set ℝ)) = 0 := by
  rw [physicalJumpMeasure_apply f (measurableSet_singleton 0 |>.prod MeasurableSet.univ)]
  trans ∑' _ : physicalJumpSet f, (0 : ℝ≥0∞)
  swap
  · simp
  apply tsum_congr
  intro s
  apply indicator_of_notMem
  intro hs
  have hzero : (s : ℝ≥0) = 0 := mem_singleton_iff.mp hs.1
  exact zero_notMem_physicalJumpSet f (hzero ▸ s.2)

/-- The physical jump measure has no mass on nonpositive marks. -/
theorem physicalJumpMeasure_prod_Iic_zero (f : DLoc) :
    physicalJumpMeasure f ((Set.univ : Set ℝ≥0) ×ˢ Iic 0) = 0 := by
  rw [physicalJumpMeasure_apply f (MeasurableSet.univ.prod measurableSet_Iic)]
  trans ∑' _ : physicalJumpSet f, (0 : ℝ≥0∞)
  swap
  · simp
  apply tsum_congr
  intro s
  apply indicator_of_notMem
  intro hs
  exact (not_le_of_gt ((mem_physicalJumpSet f s).mp s.2)) hs.2

/-- The physical positive-jump point measure is measurable into the Giry measurable space. -/
theorem measurable_physicalJumpMeasure : Measurable physicalJumpMeasure := by
  have hj : Measurable (fun p : DLoc × ℝ≥0 => physicalJumpSize p.1 p.2) :=
    DLoc.measurable_eval₂.sub (measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2)
  apply measurable_sum_dirac_at_jumps (P := fun p => p.2 ∈ physicalJumpSet p.1)
    (F := fun p => (p.2, physicalJumpSize p.1 p.2))
    (measurableSet_lt measurable_const hj) (measurable_snd.prodMk hj)
  intro f s hs
  exact ⟨pos_iff_ne_zero.mpr fun h => zero_notMem_physicalJumpSet f (h ▸ hs),
    (sub_pos.mp ((mem_physicalJumpSet f s).mp hs)).ne'⟩

open BGW.Probability BGW.Probability.Stable

/-- The physical jump measure counts the positive jump times whose time and mark lie in `C`. -/
theorem physicalJumpMeasure_eq_encard (f : DLoc) {C : Set (ℝ≥0 × ℝ)}
    (hC : MeasurableSet C) :
    physicalJumpMeasure f C =
      ({s | s ∈ physicalJumpSet f ∧ (s, physicalJumpSize f s) ∈ C} : Set ℝ≥0).encard := by
  classical
  let S : Set (physicalJumpSet f) := {s | ((s : ℝ≥0), physicalJumpSize f s) ∈ C}
  let e : S ≃ {s : ℝ≥0 | s ∈ physicalJumpSet f ∧ (s, physicalJumpSize f s) ∈ C} :=
    { toFun := fun s => ⟨s.1.1, s.1.2, s.2⟩
      invFun := fun s => ⟨⟨s.1, s.2.1⟩, s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [physicalJumpMeasure_apply f hC, ← encard_congr e, ← ENNReal.tsum_set_one]
  rw [show (∑' _ : S, (1 : ℝ≥0∞)) = ∑' s : physicalJumpSet f, S.indicator 1 s from
    tsum_subtype S (1 : physicalJumpSet f → ℝ≥0∞)]
  apply tsum_congr
  intro s
  rfl

/-- At positive times, shifting the path by `a` translates jump times and preserves jump sizes. -/
theorem physicalJumpSize_shift (f : DLoc) (a : ℝ≥0) {s : ℝ≥0} (hs : 0 < s) :
    physicalJumpSize (DLoc.shift a f) s = physicalJumpSize f (a + s) := by
  have h (u : ℝ≥0) : f.1 (a + u) = f.1 a + (DLoc.shift a f).1 u := by
    change _ = f.1 a + (f.1 (a + u) - f.1 a)
    ring
  have hl := leftLim_add_time_of_eq f.2 (DLoc.shift a f).2 hs h
  unfold physicalJumpSize
  rw [h s, hl]
  ring

/-- The jump count on `(a, b]` equals the count on `(0, b - a]` for the shifted path. -/
theorem physicalJumpMeasure_window_shift (f : DLoc) (a b : ℝ≥0)
    {C : Set ℝ} (hC : MeasurableSet C) :
    physicalJumpMeasure f (Ioc a b ×ˢ C) =
      physicalJumpMeasure (DLoc.shift a f) (Ioc 0 (b - a) ×ˢ C) := by
  rw [physicalJumpMeasure_eq_encard f (measurable_box hC),
    physicalJumpMeasure_eq_encard _ (measurable_box hC)]
  let S : Set ℝ≥0 :=
    {s | s ∈ physicalJumpSet f ∧ (s, physicalJumpSize f s) ∈ Ioc a b ×ˢ C}
  let R : Set ℝ≥0 := {s | s ∈ physicalJumpSet (DLoc.shift a f) ∧
    (s, physicalJumpSize (DLoc.shift a f) s) ∈ Ioc 0 (b - a) ×ˢ C}
  change (S.encard : ℝ≥0∞) = R.encard
  have himage : (a + ·) '' R = S := by
    ext s
    constructor
    · rintro ⟨r, ⟨hr, ⟨hr₀, hrb⟩, hrC⟩, rfl⟩
      have ha : a < a + r := lt_add_of_pos_right a hr₀
      have hab : a ≤ b := by
        by_contra! hh
        rw [tsub_eq_zero_of_le hh.le] at hrb
        exact (not_lt_of_ge hrb) hr₀
      have hj := physicalJumpSize_shift f a hr₀
      have hab' : a + r ≤ b := by
        simpa only [add_tsub_cancel_of_le hab] using add_le_add_right hrb a
      have hp := (mem_physicalJumpSet _ _).mp hr
      exact ⟨(mem_physicalJumpSet _ _).mpr (hj ▸ hp), ⟨ha, hab'⟩, hj ▸ hrC⟩
    · rintro ⟨hs, ⟨hsa, hsb⟩, hsC⟩
      have hr₀ : 0 < s - a := tsub_pos_of_lt hsa
      have ht : a + (s - a) = s := add_tsub_cancel_of_le hsa.le
      have hj := physicalJumpSize_shift f a hr₀
      rw [ht] at hj
      have hp := (mem_physicalJumpSet _ _).mp hs
      exact ⟨s - a, ⟨(mem_physicalJumpSet _ _).mpr (hj.symm ▸ hp),
        ⟨hr₀, tsub_le_tsub_right hsb a⟩, hj.symm ▸ hsC⟩, ht⟩
  rw [← himage, (add_right_injective a).encard_image]

private theorem stableLocalLaw_noJump {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u)
    (T : ℝ≥0) :
    (stableLocalLaw θ : Measure DLoc) {f | physicalJumpMeasure f (Ioc 0 T ×ˢ Ioi u) = 0} =
      ENNReal.ofReal (Real.exp (-((T : ℝ) * (levyConst θ * u ^ (-θ) / θ)))) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ T) with hT | hT
  · simp [← hT]
  let F : Set (D (T : ℝ) ℝ) := {f | maxJump f ≤ u}
  have hF : MeasurableSet F :=
    measurableSet_le lipschitzWith_two_maxJump.continuous.measurable measurable_const
  have he : {f | physicalJumpMeasure f (Ioc 0 T ×ˢ Ioi u) = 0} = DLoc.restrict T ⁻¹' F := by
    ext f
    let : Nonempty (Icc (0 : ℝ) (T : ℝ)) := ⟨⟨0, le_rfl, T.2⟩⟩
    change physicalJumpMeasure f (Ioc 0 T ×ˢ Ioi u) = 0 ↔ maxJump (DLoc.restrict T f) ≤ u
    rw [physicalJumpMeasure_eq_encard f (measurable_box measurableSet_Ioi),
      ENat.toENNReal_eq_zero, encard_eq_zero]
    constructor
    · intro h
      apply ciSup_le
      intro s
      rw [leftLim_restrict_ladder, eval_restrict_ladder]
      apply max_le ?_ hu.le
      by_contra! hsu
      have hs₀ : 0 < (⟨s, s.2.1⟩ : ℝ≥0) :=
        pos_iff_ne_zero.mpr fun hs => zero_notMem_physicalJumpSet f (hs ▸ hu.trans hsu)
      have hs : (⟨s, s.2.1⟩ : ℝ≥0) ∈
          {s | s ∈ physicalJumpSet f ∧ (s, physicalJumpSize f s) ∈ Ioc 0 T ×ˢ Ioi u} :=
        ⟨hu.trans hsu, ⟨hs₀, s.2.2⟩, hsu⟩
      rw [h] at hs
      exact hs
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      let t : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.2, hs.2.1.2⟩
      have hsup := le_ciSup (bddAbove_maxJump (DLoc.restrict T f)) t
      have hΔ := (le_max_left _ _).trans (hsup.trans h)
      rw [eval_restrict_ladder, leftLim_restrict_ladder] at hΔ
      exact (not_le_of_gt hs.2.2) hΔ
  rw [he, ← Measure.map_apply (DLoc.measurable_restrict T) hF,
    map_restrict_stableLocalLaw ⟨hθ.1, hθ.2.le⟩ hT]
  exact stableProcessLaw_maxJump_le hθ (by exact_mod_cast hT) hu

private theorem eventually_grid_min_eq (f : DLoc) {T : ℝ≥0} {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
      min (physicalJumpMeasure f (gridBox T n i (Ioi u))) 1 =
        physicalJumpMeasure f (gridBox T n i (Ioi u)) := by
  let S : Set ℝ≥0 := {s | s ≤ T ∧ u < physicalJumpSize f s}
  have hS : S.Finite := (finite_setOf_jump_gt_cadlag f.2 hu T).subset (by
    intro s hs
    exact ⟨hs.1, hs.2.trans_le (le_abs_self _)⟩)
  have hmesh : Tendsto (fun n : ℕ => T / (n : ℝ≥0)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hnear : ∀ᶠ n : ℕ in atTop,
    ∀ s ∈ S, ∀ t ∈ S, s < t → T / (n : ℝ≥0) < t - s := by
    apply hS.eventually_all.mpr
    intro s _
    apply hS.eventually_all.mpr
    intro t _
    by_cases hst : s < t
    · exact (hmesh.eventually_lt_const (tsub_pos_of_lt hst)).mono (fun _ hn _ => hn)
    · exact Eventually.of_forall fun _ hs => (hst hs).elim
  filter_upwards [eventually_gt_atTop 0, hnear] with n hn hsep
  intro i
  rw [min_eq_left_iff, physicalJumpMeasure_eq_encard f
    (show MeasurableSet (gridBox T n i (Ioi u)) from measurable_box measurableSet_Ioi)]
  have hsmall : ({s | s ∈ physicalJumpSet f ∧ (s, physicalJumpSize f s) ∈
      gridBox T n i (Ioi u)} : Set ℝ≥0).encard ≤ 1 := by
    apply encard_le_one_iff.mpr
    have hb : pointGridTime T n (i.val + 1) ≤ T := by
      exact (pointGridTime_monotone T hn.ne' i.isLt).trans_eq (pointGridTime_end T hn.ne')
    have hnotlt : ∀ s t : ℝ≥0,
        (s, physicalJumpSize f s) ∈ gridBox T n i (Ioi u) →
        (t, physicalJumpSize f t) ∈ gridBox T n i (Ioi u) → ¬ s < t := by
      intro s t hs ht hst
      have hsS : s ∈ S := ⟨hs.1.2.trans hb, hs.2⟩
      have htS : t ∈ S := ⟨ht.1.2.trans hb, ht.2⟩
      have hdist := hsep s hsS t htS hst
      rw [← pointGridTime_width T hn.ne' (i := i.val)] at hdist
      exact (not_lt_of_ge (tsub_le_tsub ht.1.2 hs.1.1.le)) hdist
    exact fun s t hs ht => le_antisymm (le_of_not_gt (hnotlt t s ht.2 hs.2))
      (le_of_not_gt (hnotlt s t hs.2 ht.2))
  exact_mod_cast hsmall

private theorem lintegral_min_jumpCount {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u)
    (a b : ℝ≥0) :
    ∫⁻ f, min (physicalJumpMeasure f (Ioc a b ×ˢ Ioi u)) 1
      ∂(stableLocalLaw θ : Measure DLoc) =
      ENNReal.ofReal (1 - Real.exp (-((↑(b - a) : ℝ) * (levyConst θ * u ^ (-θ) / θ)))) := by
  let P : Measure DLoc := stableLocalLaw θ
  let C := Ioc 0 (b - a) ×ˢ Ioi u
  have hC : MeasurableSet C := measurable_box measurableSet_Ioi
  have hJ := measurable_count measurable_physicalJumpMeasure hC
  simp_rw [physicalJumpMeasure_window_shift _ a b measurableSet_Ioi]
  change ∫⁻ f, min (physicalJumpMeasure (DLoc.shift a f) C) 1 ∂P = _
  rw [← lintegral_map (hJ.min measurable_const) (DLoc.measurable_shift_fixed a),
    map_shift_stableLocalLaw ⟨hθ.1, hθ.2.le⟩]
  let N : Set DLoc := {f | physicalJumpMeasure f C = 0}
  have hN : MeasurableSet N := measurableSet_eq_fun hJ measurable_const
  have hf (f : DLoc) : min (physicalJumpMeasure f C) 1 = Nᶜ.indicator 1 f := by
    by_cases hz : f ∈ N
    · change physicalJumpMeasure f C = 0 at hz
      simp [N, hz]
    · have hn : physicalJumpMeasure f C ≠ 0 := hz
      have ho : 1 ≤ physicalJumpMeasure f C := by
        rw [physicalJumpMeasure_eq_encard f hC] at hn ⊢
        have hp : 0 < ({s | s ∈ physicalJumpSet f ∧ (s, physicalJumpSize f s) ∈ C} :
            Set ℝ≥0).encard := pos_iff_ne_zero.mpr (by simpa using hn)
        exact_mod_cast one_le_encard_iff_nonempty.mpr (encard_pos.mp hp)
      simp [min_eq_right ho, N, hn]
  simp_rw [hf]
  change (∫⁻ f, Nᶜ.indicator 1 f ∂P) = _
  rw [lintegral_indicator_one hN.compl, measure_compl hN (measure_ne_top _ _), measure_univ]
  change 1 - (stableLocalLaw θ : Measure DLoc)
      {f | physicalJumpMeasure f (Ioc 0 (b - a) ×ˢ Ioi u) = 0} = _
  rw [stableLocalLaw_noJump hθ hu, ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]

private theorem lintegral_jumpCount_tail_initial {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u)
    (T : ℝ≥0) :
    ∫⁻ f, physicalJumpMeasure f (Ioc 0 T ×ˢ Ioi u) ∂(stableLocalLaw θ : Measure DLoc) =
      (T : ℝ≥0∞) * stableLevyMeasure θ (Ioi u) := by
  let P : Measure DLoc := stableLocalLaw θ
  let c := levyConst θ * u ^ (-θ) / θ
  let J (f : DLoc) := physicalJumpMeasure f (Ioc 0 T ×ˢ Ioi u)
  let G (n : ℕ) (f : DLoc) := ∑ i : Fin n, min (physicalJumpMeasure f (gridBox T n i (Ioi u))) 1
  have hGm (n : ℕ) : Measurable (G n) := by
    apply Finset.measurable_sum
    intro i _
    exact (measurable_count measurable_physicalJumpMeasure
      (measurable_box measurableSet_Ioi)).min measurable_const
  have hle {n : ℕ} (hn : 0 < n) (f : DLoc) : G n f ≤ J f := by
    change G n f ≤ physicalJumpMeasure f (Ioc 0 T ×ˢ Ioi u)
    rw [← sum_grid_counts measurableSet_Ioi _ T hn.ne']
    exact Finset.sum_le_sum fun _ _ => min_le_left _ _
  have he (f : DLoc) : ∀ᶠ n : ℕ in atTop, G n f = J f := by
    filter_upwards [eventually_gt_atTop 0, eventually_grid_min_eq f hu (T := T)] with n hn he
    dsimp only [G, J]
    simp_rw [he]
    exact sum_grid_counts measurableSet_Ioi _ T hn.ne'
  have hlin (n : ℕ) (hn : 0 < n) :
      ∫⁻ f, G n f ∂P = ENNReal.ofReal ((n : ℝ) * (1 - Real.exp (-((T : ℝ) * c) / n))) := by
    dsimp only [G]
    rw [lintegral_finsetSum _ (f := fun i : Fin n => fun f =>
      min (physicalJumpMeasure f (gridBox T n i (Ioi u))) 1)
      (fun i _ => (measurable_count measurable_physicalJumpMeasure
      (measurable_box measurableSet_Ioi)).min measurable_const)]
    simp only [gridBox, P, lintegral_min_jumpCount hθ hu, pointGridTime_width T hn.ne']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_div,
      NNReal.coe_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    rw [show -(((T : ℝ) / n) * (levyConst θ * u ^ (-θ) / θ)) =
      -((T : ℝ) * c) / n by dsimp [c]; ring]
  have hlim : Tendsto (fun n => ∫⁻ f, G n f ∂P) atTop
    (𝓝 (ENNReal.ofReal ((T : ℝ) * c))) := by
    apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_grid_mean ((T : ℝ) * c))).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn using (hlin n hn).symm
  have heq : ∫⁻ f, J f ∂P = ENNReal.ofReal ((T : ℝ) * c) := by
    apply le_antisymm
    · have he' (f : DLoc) : atTop.liminf (fun n => G n f) = J f := by
        rw [liminf_congr (he f), liminf_const]
      have hf := lintegral_liminf_le (μ := P) (u := atTop) hGm
      simpa only [he', hlim.liminf_eq] using hf
    · exact le_of_tendsto hlim ((eventually_gt_atTop 0).mono
        fun _ hn => lintegral_mono (hle hn))
  rw [stableLevyMeasure_Ioi hθ hu, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (show 0 ≤ (T : ℝ) from T.2)]
  exact heq


private theorem truncLevel_pos (n : ℕ) : 0 < truncLevel n := by
  unfold truncLevel
  positivity

private theorem exists_truncLevel_lt {u : ℝ} (hu : 0 < u) : ∃ n, truncLevel n < u := by
  simpa only [truncLevel] using exists_nat_one_div_lt hu

private theorem mean_initial_mark_measure {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (T : ℝ≥0)
    {C : Set ℝ} (hC : MeasurableSet C) :
    ∫⁻ f, physicalJumpMeasure f (Ioc 0 T ×ˢ C) ∂(stableLocalLaw θ : Measure DLoc) =
      (T : ℝ≥0∞) * stableLevyMeasure θ C := by
  let P : Measure DLoc := stableLocalLaw θ
  let K (f : DLoc) : Measure ℝ :=
    Measure.map Prod.snd ((physicalJumpMeasure f).restrict (Ioc 0 T ×ˢ univ))
  have hK (f : DLoc) {B : Set ℝ} (hB : MeasurableSet B) :
      K f B = physicalJumpMeasure f (Ioc 0 T ×ˢ B) := by
    change (Measure.map Prod.snd ((physicalJumpMeasure f).restrict (Ioc 0 T ×ˢ univ))) B = _
    rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)]
    congr 1
    ext p
    simp [and_comm]
  have hKm : Measurable K := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simp_rw [hK _ hB]
    exact measurable_count measurable_physicalJumpMeasure (measurable_box hB)
  let L := P.bind K
  let R : Measure ℝ := (T : ℝ≥0∞) • stableLevyMeasure θ
  have hL {B : Set ℝ} (hB : MeasurableSet B) :
      L B = ∫⁻ f, physicalJumpMeasure f (Ioc 0 T ×ˢ B) ∂P := by
    change P.bind K B = _
    rw [Measure.bind_apply hB hKm.aemeasurable]
    simp_rw [hK _ hB]
  have hbelow : L (Iic 0) = 0 := by
    rw [hL measurableSet_Iic]
    apply lintegral_eq_zero_of_ae_eq_zero
    exact ae_of_all _ fun f => measure_mono_null
      (Set.prod_mono (subset_univ _) Subset.rfl) (physicalJumpMeasure_prod_Iic_zero f)
  have hbelowR : R (Iic 0) = 0 := by simp [R, stableLevyMeasure_Iic_zero]
  have htail (u : ℝ) (hu : 0 < u) : L (Ioi u) = R (Ioi u) := by
    rw [hL measurableSet_Ioi, lintegral_jumpCount_tail_initial hθ hu T]
    rfl
  let boxes := insert (Iic (0 : ℝ)) (range (fun n => Ioi (truncLevel n)))
  have hcover : ⋃₀ boxes = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ≤ 0
    · exact mem_sUnion.mpr ⟨Iic 0, mem_insert _ _, hx⟩
    · obtain ⟨n, hn⟩ := exists_truncLevel_lt (lt_of_not_ge hx)
      exact mem_sUnion.mpr ⟨Ioi (truncLevel n), mem_insert_of_mem _ (mem_range_self n), hn⟩
  have heq : L = R := by
    refine Measure.ext_of_generateFrom_of_cover (S := range (Ioi : ℝ → Set ℝ))
      (borel_eq_generateFrom_Ioi ℝ) ((countable_range _).insert _) isPiSystem_Ioi hcover ?_ ?_ ?_
    · rintro _ (rfl | ⟨n, rfl⟩)
      · simp [hbelow]
      · rw [htail _ (truncLevel_pos n)]
        change (T : ℝ≥0∞) * stableLevyMeasure θ (Ioi (truncLevel n)) ≠ ⊤
        rw [stableLevyMeasure_Ioi hθ (truncLevel_pos n)]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    · rintro _ (rfl | ⟨n, rfl⟩) _ ⟨u, rfl⟩
      · rw [measure_mono_null inter_subset_right hbelow,
          measure_mono_null inter_subset_right hbelowR]
      · rw [Ioi_inter_Ioi]
        exact htail _ ((truncLevel_pos n).trans_le (le_max_right _ _))
    · rintro _ (rfl | ⟨n, rfl⟩)
      · rw [hbelow, hbelowR]
      · exact htail _ (truncLevel_pos n)
  rw [← hL hC, heq]
  rfl

private theorem mean_jumpCount_past {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (a b : ℝ≥0)
    {A : Set DLoc} (hA : MeasurableSet[DLoc.filtration a] A) {C : Set ℝ} (hC : MeasurableSet C) :
    ∫⁻ f, A.indicator 1 f * physicalJumpMeasure f (Ioc a b ×ˢ C)
        ∂(stableLocalLaw θ : Measure DLoc) =
      (stableLocalLaw θ : Measure DLoc) A *
        (((b - a : ℝ≥0) : ℝ≥0∞) * stableLevyMeasure θ C) := by
  let g (f : DLoc) := physicalJumpMeasure f (Ioc 0 (b - a) ×ˢ C)
  have hg : Measurable g := measurable_count measurable_physicalJumpMeasure (measurable_box hC)
  have hAm : MeasurableSet A := DLoc.filtration.le a _ hA
  have hind := ((indep_filtration_shift_stableLocalLaw ⟨hθ.1, hθ.2.le⟩ a).indicator_indepFun
    (1 : ℝ≥0∞) hA).comp measurable_id hg
  simp_rw [physicalJumpMeasure_window_shift _ a b hC]
  change (∫⁻ f, A.indicator 1 f * (g ∘ DLoc.shift a) f
    ∂(stableLocalLaw θ : Measure DLoc)) = _
  have hfact :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hAm)
      (hg.comp (DLoc.measurable_shift_fixed a)) hind
  let P : Measure DLoc := stableLocalLaw θ
  calc
    _ = (∫⁻ f, A.indicator 1 f ∂P) * ∫⁻ f, g (DLoc.shift a f) ∂P := hfact
    _ = _ := by
      rw [lintegral_indicator_one hAm, ← lintegral_map hg (DLoc.measurable_shift_fixed a)]
      change P A * (∫⁻ f, g f ∂(P.map (DLoc.shift a))) = _
      rw [map_shift_stableLocalLaw ⟨hθ.1, hθ.2.le⟩, mean_initial_mark_measure hθ _ hC]


section

private noncomputable abbrev markedSigma : MeasurableSpace ((ℝ≥0 × DLoc) × ℝ) :=
  DLoc.filtration.predictable.prod inferInstance

/-- The predictable time–path σ-algebra paired with the Borel σ-algebra on marks. -/
noncomputable local instance : MeasurableSpace ((ℝ≥0 × DLoc) × ℝ) :=
  DLoc.filtration.predictable.prod inferInstance

private def predictableAtZero : Set (Set (ℝ≥0 × DLoc)) :=
    {S | ∃ A, MeasurableSet[DLoc.filtration 0] A ∧ S = {0} ×ˢ A}

private def predictableTails : Set (Set (ℝ≥0 × DLoc)) :=
    {S | ∃ a A, MeasurableSet[DLoc.filtration a] A ∧ S = Ioi a ×ˢ A}

private def predictableGenerators : Set (Set (ℝ≥0 × DLoc)) :=
  insert univ (predictableAtZero ∪ predictableTails)

private def markedGenerators : Set (Set ((ℝ≥0 × DLoc) × ℝ)) :=
  image2 (· ×ˢ ·) predictableGenerators {C : Set ℝ | MeasurableSet C}

private theorem predictableGenerators_generate :
    DLoc.filtration.predictable = MeasurableSpace.generateFrom predictableGenerators := by
  unfold predictableGenerators
  rw [MeasurableSpace.generateFrom_insert_univ]
  rfl

private theorem markedGenerators_generate :
    markedSigma = MeasurableSpace.generateFrom markedGenerators := by
  have hs : IsCountablySpanning predictableGenerators :=
    ⟨fun _ => univ, fun _ => mem_insert _ _,
      eq_univ_of_forall fun p => mem_iUnion.mpr ⟨0, mem_univ p⟩⟩
  exact (@generateFrom_eq_prod _ _ DLoc.filtration.predictable inferInstance
    predictableGenerators {C : Set ℝ | MeasurableSet C} predictableGenerators_generate.symm
    MeasurableSpace.generateFrom_measurableSet hs
    isCountablySpanning_measurableSet).symm

private theorem markedGenerators_pi : IsPiSystem markedGenerators := by
  have hpiTime : IsPiSystem (predictableAtZero ∪ predictableTails) := by
    intro S hS T hT hne
    rcases hS with ⟨A, hA, rfl⟩ | ⟨a, A, hA, rfl⟩
    · rcases hT with ⟨B, hB, rfl⟩ | ⟨b, B, _, rfl⟩
      · exact Or.inl ⟨A ∩ B, hA.inter hB, by rw [prod_inter_prod, inter_self]⟩
      · obtain ⟨p, hp, hq⟩ := hne
        exact ((not_lt_of_ge (zero_le : 0 ≤ b)) ((mem_singleton_iff.mp hp.1) ▸ hq.1)).elim
    · rcases hT with ⟨B, _, rfl⟩ | ⟨b, B, hB, rfl⟩
      · obtain ⟨p, hp, hq⟩ := hne
        exact ((not_lt_of_ge (zero_le : 0 ≤ a)) ((mem_singleton_iff.mp hq.1) ▸ hp.1)).elim
      · exact Or.inr ⟨max a b, A ∩ B,
          (DLoc.filtration.mono (le_max_left a b) _ hA).inter
            (DLoc.filtration.mono (le_max_right a b) _ hB),
          by rw [prod_inter_prod, Ioi_inter_Ioi]⟩
  exact hpiTime.insert_univ.prod MeasurableSpace.isPiSystem_measurableSet

private theorem predictable_le_ambient :
    DLoc.filtration.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × DLoc)) := by
  rw [predictableGenerators_generate]
  apply MeasurableSpace.generateFrom_le
  rintro _ (rfl | ⟨A, hA, rfl⟩ | ⟨a, A, hA, rfl⟩)
  · exact MeasurableSet.univ
  · exact (measurableSet_singleton 0).prod (DLoc.filtration.le 0 _ hA)
  · exact measurableSet_Ioi.prod (DLoc.filtration.le a _ hA)

private def attachPath (q : DLoc × (ℝ≥0 × ℝ)) : (ℝ≥0 × DLoc) × ℝ :=
  ((q.2.1, q.1), q.2.2)

private theorem measurable_attachPath : Measurable attachPath :=
  ((measurable_snd.fst.prodMk measurable_fst).mono le_rfl predictable_le_ambient).prodMk
    measurable_snd.snd

private theorem measurable_attachPath_fixed (f : DLoc) :
    Measurable (fun p : ℝ≥0 × ℝ => attachPath (f, p)) :=
  measurable_attachPath.comp (measurable_const.prodMk measurable_id)

private noncomputable def markedJumpMeasure (f : DLoc) : Measure ((ℝ≥0 × DLoc) × ℝ) :=
  Measure.sum (fun s : physicalJumpSet f => Measure.dirac
    (attachPath (f, (s, physicalJumpSize f s))))

private theorem measurable_markedJumpMeasure : Measurable markedJumpMeasure := by
  have hj : Measurable (fun p : DLoc × ℝ≥0 => physicalJumpSize p.1 p.2) :=
    DLoc.measurable_eval₂.sub
      (measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2)
  have hm : Measurable
      (fun p : DLoc × ℝ≥0 => attachPath (p.1, (p.2, physicalJumpSize p.1 p.2))) :=
    measurable_attachPath.comp (measurable_fst.prodMk (measurable_snd.prodMk hj))
  have hs : ∀ f s, s ∈ physicalJumpSet f → 0 < s ∧ f.1 s ≠ Function.leftLim f.1 s :=
    fun f s hs => ⟨pos_iff_ne_zero.mpr fun h => zero_notMem_physicalJumpSet f (h ▸ hs),
      (sub_pos.mp ((mem_physicalJumpSet f s).mp hs)).ne'⟩
  exact @measurable_sum_dirac_at_jumps _ markedSigma
    (fun p => p.2 ∈ physicalJumpSet p.1)
    (fun p => attachPath (p.1, (p.2, physicalJumpSize p.1 p.2)))
    (measurableSet_lt measurable_const hj) hm hs

private theorem markedJumpMeasure_eq_map (f : DLoc) :
    markedJumpMeasure f = (physicalJumpMeasure f).map (fun p => attachPath (f, p)) := by
  ext1 S hS
  rw [Measure.map_apply (measurable_attachPath_fixed f) hS,
    physicalJumpMeasure_apply f (measurable_attachPath_fixed f hS),
    markedJumpMeasure, Measure.sum_apply _ hS]
  apply tsum_congr
  intro s
  rw [Measure.dirac_apply' _ hS]
  rfl

private noncomputable def meanMarkedJumpMeasure (θ : ℝ) : Measure ((ℝ≥0 × DLoc) × ℝ) :=
  (stableLocalLaw θ : Measure DLoc).bind markedJumpMeasure

private noncomputable def markedCompensator (θ : ℝ) : Measure ((ℝ≥0 × DLoc) × ℝ) :=
  ((stableLocalLaw θ : Measure DLoc).prod (lebNN.prod (stableLevyMeasure θ))).map attachPath

private theorem meanMarkedJumpMeasure_rect (θ : ℝ) {D : Set ℝ≥0} {A : Set DLoc} {C : Set ℝ}
    (hS : MeasurableSet ((D ×ˢ A) ×ˢ C)) :
    meanMarkedJumpMeasure θ ((D ×ˢ A) ×ˢ C) =
      ∫⁻ f, A.indicator 1 f * physicalJumpMeasure f (D ×ˢ C)
        ∂(stableLocalLaw θ : Measure DLoc) := by
  rw [meanMarkedJumpMeasure, Measure.bind_apply hS measurable_markedJumpMeasure.aemeasurable]
  apply lintegral_congr_ae
  exact ae_of_all _ fun f => by
    change markedJumpMeasure f _ = A.indicator 1 f * physicalJumpMeasure f (D ×ˢ C)
    rw [markedJumpMeasure_eq_map, Measure.map_apply (measurable_attachPath_fixed f) hS]
    by_cases hf : f ∈ A
    · rw [indicator_of_mem hf, Pi.one_apply, one_mul]
      congr 1
      ext p
      simp [attachPath, hf]
    · rw [indicator_of_notMem hf, zero_mul]
      have hz : (fun p : ℝ≥0 × ℝ => attachPath (f, p)) ⁻¹' ((D ×ˢ A) ×ˢ C) = ∅ := by
        ext p
        simp [attachPath, hf]
      rw [hz, measure_empty]

private theorem markedCompensator_rect (θ : ℝ) {D : Set ℝ≥0} {A : Set DLoc} {C : Set ℝ}
    (hS : MeasurableSet ((D ×ˢ A) ×ˢ C)) :
    markedCompensator θ ((D ×ˢ A) ×ˢ C) =
      (stableLocalLaw θ : Measure DLoc) A * (lebNN D * stableLevyMeasure θ C) := by
  let := sigmaFinite_lebNN
  let := sigmaFinite_stableLevyMeasure θ
  rw [markedCompensator, Measure.map_apply measurable_attachPath hS]
  have he : attachPath ⁻¹' ((D ×ˢ A) ×ˢ C) = A ×ˢ (D ×ˢ C) := by
    ext p
    simp only [mem_preimage, attachPath, mem_prod]
    tauto
  rw [he, Measure.prod_prod, Measure.prod_prod]

private theorem meanMarkedJumpMeasure_window {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    {a b : ℝ≥0} {A : Set DLoc} (hA : MeasurableSet[DLoc.filtration a] A)
    {C : Set ℝ} (hC : MeasurableSet C) :
    meanMarkedJumpMeasure θ ((Ioc a b ×ˢ A) ×ˢ C) =
      markedCompensator θ ((Ioc a b ×ˢ A) ×ˢ C) := by
  have hs := (measurableSet_predictable_Ioc_prod a b hA).prod hC
  rw [meanMarkedJumpMeasure_rect θ hs, markedCompensator_rect θ hs, lebNN_Ioc]
  exact mean_jumpCount_past hθ a b hA hC

private def timeZeroSlice : Set ((ℝ≥0 × DLoc) × ℝ) :=
  (({0} : Set ℝ≥0) ×ˢ (univ : Set DLoc)) ×ˢ univ

private def nonpositiveMarkSlice : Set ((ℝ≥0 × DLoc) × ℝ) :=
  ((univ : Set ℝ≥0) ×ˢ (univ : Set DLoc)) ×ˢ Iic 0

private theorem markedMeasures_timeZero (θ : ℝ) :
    meanMarkedJumpMeasure θ timeZeroSlice = 0 ∧ markedCompensator θ timeZeroSlice = 0 := by
  have hZ : MeasurableSet timeZeroSlice := (measurableSet_predictable_singleton_bot_prod
    (𝓕 := DLoc.filtration) MeasurableSet.univ).prod MeasurableSet.univ
  unfold timeZeroSlice at hZ ⊢
  constructor
  · rw [meanMarkedJumpMeasure_rect θ hZ]
    simp [physicalJumpMeasure_zero_prod]
  · rw [markedCompensator_rect θ hZ, lebNN_singleton_zero, zero_mul, mul_zero]

private theorem markedMeasures_nonpositive (θ : ℝ) :
    meanMarkedJumpMeasure θ nonpositiveMarkSlice = 0 ∧
      markedCompensator θ nonpositiveMarkSlice = 0 := by
  have hU : MeasurableSet[DLoc.filtration.predictable]
      ((univ : Set ℝ≥0) ×ˢ (univ : Set DLoc)) := by
    rw [univ_prod_univ]
    exact MeasurableSet.univ
  have hN : MeasurableSet nonpositiveMarkSlice := hU.prod measurableSet_Iic
  unfold nonpositiveMarkSlice at hN ⊢
  constructor
  · rw [meanMarkedJumpMeasure_rect θ hN]
    simp [physicalJumpMeasure_prod_Iic_zero]
  · rw [markedCompensator_rect θ hN, stableLevyMeasure_Iic_zero, mul_zero, mul_zero]

private noncomputable def positiveJumpBox (n : ℕ) : Set ((ℝ≥0 × DLoc) × ℝ) :=
  (Ioc 0 (n + 1 : ℝ≥0) ×ˢ (univ : Set DLoc)) ×ˢ Ioi (truncLevel n)

private theorem meanMarkedJumpMeasure_box {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (n : ℕ) :
    meanMarkedJumpMeasure θ (positiveJumpBox n) = markedCompensator θ (positiveJumpBox n) :=
  meanMarkedJumpMeasure_window hθ (a := 0) MeasurableSet.univ measurableSet_Ioi

private theorem meanMarkedJumpMeasure_box_ne_top {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (n : ℕ) :
    meanMarkedJumpMeasure θ (positiveJumpBox n) ≠ ⊤ := by
  have hB : MeasurableSet (positiveJumpBox n) :=
    (measurableSet_predictable_Ioc_prod (𝓕 := DLoc.filtration) 0 _
      MeasurableSet.univ).prod measurableSet_Ioi
  rw [meanMarkedJumpMeasure_box hθ]
  unfold positiveJumpBox at hB ⊢
  rw [markedCompensator_rect θ hB, lebNN_Ioc,
    stableLevyMeasure_Ioi hθ (truncLevel_pos n)]
  exact ENNReal.mul_ne_top (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)

private def markedCover : Set (Set ((ℝ≥0 × DLoc) × ℝ)) :=
  insert timeZeroSlice (insert nonpositiveMarkSlice (range positiveJumpBox))

private theorem markedCover_spanning : ⋃₀ markedCover = univ := by
  apply eq_univ_of_forall
  rintro ⟨⟨s, f⟩, x⟩
  obtain rfl | hs := eq_or_lt_of_le (zero_le : 0 ≤ s)
  · exact mem_sUnion.mpr ⟨timeZeroSlice, mem_insert _ _, by simp [timeZeroSlice]⟩
  by_cases hx : x ≤ 0
  · exact mem_sUnion.mpr ⟨nonpositiveMarkSlice, mem_insert_of_mem _ (mem_insert _ _),
      by simp [nonpositiveMarkSlice, hx]⟩
  obtain ⟨n, hn⟩ := exists_truncLevel_lt (lt_of_not_ge hx)
  obtain ⟨k, hk⟩ := exists_nat_ge s
  let j := max n k
  have hj : truncLevel j ≤ truncLevel n := by
    unfold truncLevel
    exact one_div_le_one_div_of_le (by positivity) (by
      exact_mod_cast Nat.add_le_add_right (le_max_left n k) 1)
  have hjt : s ≤ (j + 1 : ℝ≥0) := hk.trans (by
    have hk' : (k : ℝ≥0) ≤ (j : ℝ≥0) := by exact_mod_cast le_max_right n k
    exact hk'.trans (by simp))
  exact mem_sUnion.mpr ⟨positiveJumpBox j,
    mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self j)),
    ⟨⟨⟨hs, hjt⟩, mem_univ _⟩, hj.trans_lt hn⟩⟩

private theorem meanMarkedJumpMeasure_inter_box {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (n : ℕ)
    {S : Set ((ℝ≥0 × DLoc) × ℝ)} (hS : S ∈ markedGenerators) :
    meanMarkedJumpMeasure θ (S ∩ positiveJumpBox n) =
      markedCompensator θ (S ∩ positiveJumpBox n) := by
  rcases hS with ⟨U, hU, C, hC, rfl⟩
  change MeasurableSet C at hC
  rcases hU with rfl | ⟨A, hA, rfl⟩ | ⟨a, A, hA, rfl⟩
  · rw [positiveJumpBox, prod_inter_prod, univ_inter]
    exact meanMarkedJumpMeasure_window hθ (a := 0) MeasurableSet.univ
      (hC.inter measurableSet_Ioi)
  · have he : (({0} ×ˢ A) ×ˢ C) ∩ positiveJumpBox n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hz : p.1.1 = 0 := hp.1.1.1
      have hpos : 0 < p.1.1 := hp.2.1.1.1
      exact hpos.ne' hz
    simp only [he, measure_empty]
  · have hi : Ioi a ∩ Ioc 0 (n + 1 : ℝ≥0) = Ioc a (n + 1 : ℝ≥0) := by
      ext s
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, zero_le.trans_lt h.1, h.2⟩⟩
    rw [positiveJumpBox, prod_inter_prod, prod_inter_prod, inter_univ, hi]
    exact meanMarkedJumpMeasure_window hθ hA (hC.inter measurableSet_Ioi)

private theorem meanMarkedJumpMeasure_eq {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    meanMarkedJumpMeasure θ = markedCompensator θ := by
  have hZ := markedMeasures_timeZero θ
  have hN := markedMeasures_nonpositive θ
  refine Measure.ext_of_generateFrom_of_cover markedGenerators_generate
    (((countable_range positiveJumpBox).insert nonpositiveMarkSlice).insert timeZeroSlice)
    markedGenerators_pi markedCover_spanning ?_ ?_ ?_
  · rintro _ (rfl | rfl | ⟨n, rfl⟩)
    · rw [hZ.1]
      exact ENNReal.zero_ne_top
    · rw [hN.1]
      exact ENNReal.zero_ne_top
    · exact meanMarkedJumpMeasure_box_ne_top hθ n
  · rintro _ (rfl | rfl | ⟨n, rfl⟩) S hS
    · rw [measure_mono_null inter_subset_right hZ.1, measure_mono_null inter_subset_right hZ.2]
    · rw [measure_mono_null inter_subset_right hN.1, measure_mono_null inter_subset_right hN.2]
    · exact meanMarkedJumpMeasure_inter_box hθ n hS
  · rintro _ (rfl | rfl | ⟨n, rfl⟩)
    · rw [hZ.1, hZ.2]
    · rw [hN.1, hN.2]
    · exact meanMarkedJumpMeasure_box hθ n

/-- **Physical predictable compensation.** For every nonnegative extended-real test measurable
for the predictable `σ`-algebra of `DLoc.filtration` times the Borel mark `σ`-algebra,
the expected integral against physical positive jumps equals the integral against physical
Lebesgue time and the stable Lévy intensity. The hypothesis `hH` is measurability for the
predictable σ-algebra of the canonical filtration on `ℝ≥0 × DLoc`, product the Borel
σ-algebra on marks; it is not measurability for the ambient Borel σ-algebra on
`(ℝ≥0 × DLoc) × ℝ`. -/
theorem physicalJump_compensation_predictable {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    {H : (ℝ≥0 × DLoc) × ℝ → ℝ≥0∞}
    (hH : @Measurable _ _ (DLoc.filtration.predictable.prod inferInstance) _ H) :
    ∫⁻ f, ∫⁻ p, H ((p.1, f), p.2) ∂(physicalJumpMeasure f)
        ∂(stableLocalLaw θ : Measure DLoc) =
      ∫⁻ f, ∫⁻ s, ∫⁻ x, H ((s, f), x) ∂(stableLevyMeasure θ) ∂lebNN
        ∂(stableLocalLaw θ : Measure DLoc) := by
  let := sigmaFinite_stableLevyMeasure θ
  let := sigmaFinite_lebNN
  calc
    _ = ∫⁻ q, H q ∂meanMarkedJumpMeasure θ := by
      rw [meanMarkedJumpMeasure, Measure.lintegral_bind
        measurable_markedJumpMeasure.aemeasurable hH.aemeasurable]
      apply lintegral_congr_ae
      exact ae_of_all _ fun f => by
        change _ = ∫⁻ q, H q ∂markedJumpMeasure f
        rw [markedJumpMeasure_eq_map, lintegral_map hH (measurable_attachPath_fixed f)]
        rfl
    _ = ∫⁻ q, H q ∂markedCompensator θ := by rw [meanMarkedJumpMeasure_eq hθ]
    _ = _ := by
      rw [markedCompensator, lintegral_map hH measurable_attachPath,
        lintegral_prod (fun q => H (attachPath q)) (hH.comp measurable_attachPath).aemeasurable]
      apply lintegral_congr_ae
      exact ae_of_all _ fun f => lintegral_prod _
        (hH.comp (measurable_attachPath_fixed f)).aemeasurable

end

/-- **Predictable rectangle normalization.** Weighting the count of jumps in `(a,b]` above `u > 0`
by the indicator of an event in the physical past at `a` multiplies the sure rate by the event's
probability. Here `hA` says that `A` is measurable for `DLoc.filtration a`, the right-continuous
canonical filtration at `a`; it does not assert measurability for the full Borel σ-algebra of
`DLoc`.
The formula remains valid for empty and reversed windows. -/
theorem lintegral_indicator_mul_physicalJumpMeasure_window {θ u : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u) (a b : ℝ≥0) {A : Set DLoc}
    (hA : MeasurableSet[DLoc.filtration a] A) :
    ∫⁻ f, A.indicator 1 f * physicalJumpMeasure f (Ioc a b ×ˢ Ioi u)
        ∂(stableLocalLaw θ : Measure DLoc) =
      (stableLocalLaw θ : Measure DLoc) A *
        (((b - a : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal (BGW.Probability.Stable.levyConst θ * u ^ (-θ) / θ)) := by
  rw [mean_jumpCount_past hθ a b hA measurableSet_Ioi, stableLevyMeasure_Ioi hθ hu]

/-- The expected number of physical jumps in `(a,b]` with mark above `u > 0` is exactly the
physical window length times `c_θ u^(-θ)/θ`; in particular it is zero for an empty window. -/
theorem lintegral_physicalJumpMeasure_window {θ u : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u) (a b : ℝ≥0) :
    ∫⁻ f, physicalJumpMeasure f (Ioc a b ×ˢ Ioi u)
        ∂(stableLocalLaw θ : Measure DLoc) =
      ((b - a : ℝ≥0) : ℝ≥0∞) *
        ENNReal.ofReal (BGW.Probability.Stable.levyConst θ * u ^ (-θ) / θ) := by
  simpa only [indicator_univ, Pi.one_apply, one_mul, measure_univ] using
    lintegral_indicator_mul_physicalJumpMeasure_window hθ hu a b (A := univ) MeasurableSet.univ

end BGW.StableTrees
