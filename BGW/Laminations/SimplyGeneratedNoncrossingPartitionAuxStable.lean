/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.SimplyGeneratedNoncrossingPartitionAuxClock
import BGW.Laminations.CadlagApproximationAux

/-!
# Stable approximation by child chords

Matched jumps approximate first-return chords by closing child chords.
Bounds on the intervening walk values control limits of both types of child
chords.
-/

namespace BGW.Laminations.SimplyGeneratedNoncrossingPartition

open Set Filter Topology BGW.Skorokhod

noncomputable section

/-- The window from a parent to its last child in the full-word clock. -/
@[expose] public def IsClosingPair (x : List ℤ) (j m : ℕ) : Prop :=
  j + 1 ≤ m ∧ m ≤ x.length - 1 ∧ (x.take m).sum = (x.take j).sum ∧
    ∀ i, j + 1 ≤ i → i < m → (x.take m).sum < (x.take i).sum

/-- The closing chord at a matched jump approaches its first-return chord. -/
private theorem approximates_ordered_jump (Z : D 1 ℝ) (x : ℕ → List ℤ) (B : ℕ → ℝ)
    (hx : ∀ n, IsTreeExcursion (x n)) (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 Z))
    (hmesh : Tendsto (fun n => 1 / ((x n).length : ℝ)) atTop (𝓝 0))
    {R : ℕ → Set (unitInterval × unitInterval)}
    (hwrap : ∀ n j, ∀ hj : j < (x n).length, (x n)[j] ≠ -1 →
      ∃ m, IsClosingPair (x n) j m ∧
        (indexTime ((x n).length - 1) (j + 1), indexTime ((x n).length - 1) m) ∈ R n)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hbefore : DropsBeforePositiveJump Z) (hlocal : JumpsBeforeLocalMinimum Z)
    {s t : unitInterval} (hs : 0 < pathJump Z s) (hfr : IsFirstReturn Z s t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ q ∈ R n, dist (s, t) q < ε := by
  obtain ⟨hst, ht, hbar⟩ := (isFirstReturn_iff Z hjump).mp hfr
  obtain ⟨z, hz, hZz⟩ := exists_lt_leftLim_of_dropsBefore Z hbefore
    (pos_of_pathJump_pos Z hs) (hst.trans_le le_top) hs
  have ht1 : t < 1 := by
    by_contra! h
    have heq : t = 1 := top_unique h
    rw [heq, hZ1] at ht
    linarith [hZpos z hz.1 (hz.2.trans (hst.trans_le le_top))]
  have hstR : (s : ℝ) < t := hst
  have ht1R : (t : ℝ) < 1 := ht1
  let δ := min (ε / 4) (min (((t : ℝ) - s) / 2) ((1 - (t : ℝ)) / 2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδst : δ ≤ ((t : ℝ) - s) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ (1 - (t : ℝ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let a : unitInterval := ⟨(t : ℝ) - δ, ⟨by linarith [s.property.1], by linarith⟩⟩
  let b : unitInterval := ⟨(t : ℝ) + δ, ⟨by linarith [t.property.1], by linarith⟩⟩
  have hsa : s < a := show (s : ℝ) < (t : ℝ) - δ by linarith
  have hat : a < t := sub_lt_self _ hδ
  have htb : t < b := lt_add_of_pos_right _ hδ
  obtain ⟨r, hr, hZr⟩ := exists_lt_value_after_jump_return Z hbefore hlocal hst htb hs ht
    (fun y hy => ht.trans_le (hbar y hy).le)
  let M := cadlagWindowInf Z s a
  obtain ⟨p, hp, hZp⟩ := exists_eq_cadlagWindowInf Z hZ1 hZpos hjump hbefore
    (a := (s : ℝ)) (b := (a : ℝ)) ⟨s, le_rfl, hsa.le⟩
  have hM : Function.leftLim Z s < M := by
    change Function.leftLim Z s < cadlagWindowInf Z s a
    rw [← hZp]
    rcases (show s ≤ p from hp.1).lt_or_eq with hsp | rfl
    · exact hbar p ⟨hsp, hp.2.trans_lt hat⟩
    · exact sub_pos.mp hs
  let η := min (ε / 4) (min (M - Function.leftLim Z s) (Z t - Z r) / 3)
  have hη : 0 < η := lt_min (by positivity)
    (div_pos (lt_min (sub_pos.mpr hM) (sub_pos.mpr hZr)) (by norm_num))
  have hηε : η ≤ ε / 4 := min_le_left _ _
  have hηM : η ≤ (M - Function.leftLim Z s) / 3 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hηr : η ≤ (Z t - Z r) / 3 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  obtain ⟨σ, hσ⟩ := exists_jumpAligned hwalk
  have hmatch := (finite_jump_matching hσ {s} (by simpa using hs.ne')).2.1 s (by simp)
  have hpre := Metric.tendsto_nhds.mp hmatch.2.2.1 η hη
  have hjump' := hmatch.2.2.2.eventually (eventually_gt_nhds hs)
  filter_upwards [eventually_jumpAligned_close hσ hη, hpre, hjump',
    hmesh.eventually (Iio_mem_nhds hη)] with n hn hpreₙ hj hmeshn
  let w := x n
  have hw := tree_length_pos (hx n)
  obtain ⟨l, hl, hls, hWl, hletter⟩ := stepPath_jump_grid w (B n) (hB n) hw hj
  let j := ⌊(w.length : ℝ) * (σ n r : ℝ)⌋₊
  have hjw : j ≤ w.length := le_gridIndex w (σ n r)
  have hlj : l + 1 ≤ j := by
    have hsr : σ n s ≤ σ n r := (σ n).monotone (hst.trans hr.1).le
    have hmono := Nat.floor_mono (mul_le_mul_of_nonneg_left
      (show (σ n s : ℝ) ≤ σ n r from hsr) (Nat.cast_nonneg w.length))
    rw [hls, gridIndex_gridTime w hw hl] at hmono
    exact hmono
  have hdropp : (w.take j).sum < (w.take l).sum := by
    rw [hWl, Real.dist_eq] at hpreₙ
    have hrₙ := (abs_lt.mp (hn r).2).2
    change (↑(w.take j).sum : ℝ) / B n - Z r < η at hrₙ
    have hh := (abs_lt.mp hpreₙ).1
    have hdrop : ((w.take j).sum : ℝ) / B n < ((w.take l).sum : ℝ) / B n := by
      linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right (hB n)).mp hdrop
  obtain ⟨m, hpair, hchord⟩ := hwrap n l hl hletter
  have hmj : m ≤ j := by
    by_contra! h
    have hh := hpair.2.2.2 j hlj h
    rw [hpair.2.2.1] at hh
    exact hh.not_gt hdropp
  have hlm : l < m := hpair.1
  have hm := hpair.2.1.trans (Nat.sub_le _ _)
  let v := gridTime w m hm
  have hsm : σ n s ≤ v := by
    rw [hls]
    change ((l + 1 : ℕ) : ℝ) / w.length ≤ (m : ℝ) / w.length
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg w.length)
    exact_mod_cast (Nat.succ_le_of_lt hlm)
  have hmr : v ≤ σ n r := by
    change (m : ℝ) / w.length ≤ (σ n r : ℝ)
    apply (div_le_iff₀ (Nat.cast_pos.mpr hw)).mpr
    rw [mul_comm]
    exact (show (m : ℝ) ≤ j by exact_mod_cast hmj).trans
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (σ n r).property.1))
  let u := (σ n).symm v
  have hsu : s ≤ u := ((σ n).le_symm_apply).mpr hsm
  have hur : u ≤ r := ((σ n).symm_apply_le).mpr hmr
  have hau : a < u := by
    by_contra! hua
    have hvclose := (abs_lt.mp (hn u).2).1
    change -η < stepPath w (B n) (σ n u) - Z u at hvclose
    rw [show σ n u = v from (σ n).apply_symm_apply v,
      stepPath_gridTime w (B n) hw hm, hpair.2.2.1] at hvclose
    have hminu : M ≤ Z u := cadlagWindowInf_le Z ⟨hsu, hua⟩
    rw [hWl, Real.dist_eq] at hpreₙ
    have hh := (abs_lt.mp hpreₙ).2
    linarith
  have hstart := dist_indexTime_gridTime w (show l + 1 ≤ w.length - 1 from
    hpair.1.trans hpair.2.1) (show l + 1 ≤ w.length from hl)
  rw [← hls] at hstart
  have hend := dist_indexTime_gridTime w hpair.2.1 hm
  have hstart' : dist s (indexTime (w.length - 1) (l + 1)) < ε := by
    have htime : dist s (σ n s) < η := by
      simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using (hn s).1
    have hd := dist_triangle s (σ n s) (indexTime (w.length - 1) (l + 1))
    rw [dist_comm (σ n s)] at hd
    linarith
  have hend' : dist t (indexTime (w.length - 1) m) < ε := by
    have htime := abs_lt.mp (hn u).1
    change -(η) < (σ n u : ℝ) - (u : ℝ) ∧ (σ n u : ℝ) - (u : ℝ) < η at htime
    rw [show σ n u = v from (σ n).apply_symm_apply v] at htime
    have hal : (t : ℝ) - δ < (u : ℝ) := hau
    have hbl : (u : ℝ) < (t : ℝ) + δ := hur.trans_lt hr.2
    have hdv : dist t v < δ + η := by
      change |(t : ℝ) - (v : ℝ)| < δ + η
      exact abs_lt.mpr ⟨by linarith [htime.2], by linarith [htime.1]⟩
    have hd := dist_triangle t v (indexTime (w.length - 1) m)
    rw [dist_comm v] at hd
    linarith
  exact ⟨(indexTime (w.length - 1) (l + 1), indexTime (w.length - 1) m),
    hchord, max_lt hstart' hend'⟩

/-- A noncollapsed limit of walk intervals with asymptotically equal endpoint levels
is a first-return chord. -/
private theorem firstReturn_of_walkIntervals
    (Z : D 1 ℝ) (x : ℕ → List ℤ) (B : ℕ → ℝ)
    (hx : ∀ n, IsTreeExcursion (x n)) (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 Z))
    (hnorm : Tendsto (fun n => 1 / B n) atTop (𝓝 0))
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hmin : DistinctIntervalMinima Z) (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z) (hlocal : JumpsBeforeLocalMinimum Z)
    (l m : ℕ → ℕ) (hlm : ∀ n, l n ≤ m n) (hm : ∀ n, m n ≤ (x n).length)
    (hinterval : ∀ n i, l n ≤ i → i ≤ m n → ((x n).take (m n)).sum ≤ ((x n).take i).sum)
    (hdiff : ∀ n, ((x n).take (l n)).sum ≤ ((x n).take (m n)).sum + 1)
    {s t : unitInterval} (hst : s < t)
    (ha : Tendsto (fun n => gridTime (x n) (l n) ((hlm n).trans (hm n))) atTop (𝓝 s))
    (hb : Tendsto (fun n => gridTime (x n) (m n) (hm n)) atTop (𝓝 t)) :
    IsFirstReturn Z s t := by
  let w := fun n => stepPath (x n) (B n)
  let a := fun n => gridTime (x n) (l n) ((hlm n).trans (hm n))
  let b := fun n => gridTime (x n) (m n) (hm n)
  obtain ⟨σ, hσ⟩ := exists_jumpAligned hwalk
  have haσ := jumpAligned_tendsto_comp_symm hσ ha
  have hbσ := jumpAligned_tendsto_comp_symm hσ hb
  have hwindow (r : unitInterval) (hr : r ∈ Ioo s t) :
      ∀ᶠ n in atTop, w n (b n) ≤ w n (σ n r) := by
    filter_upwards [haσ.eventually (Iio_mem_nhds hr.1),
      hbσ.eventually (Ioi_mem_nhds hr.2)] with n hn₁ hn₂
    have hn₁' : a n ≤ σ n r := ((σ n).symm_apply_le).mp hn₁.le
    have hn₂' : σ n r ≤ b n := ((σ n).le_symm_apply).mp hn₂.le
    have horder {u v : unitInterval} (huv : u ≤ v) :
        ⌊((x n).length : ℝ) * (u : ℝ)⌋₊ ≤ ⌊((x n).length : ℝ) * (v : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg _))
    have h₁ := horder hn₁'
    have h₂ := horder hn₂'
    dsimp only [a] at h₁
    dsimp only [b] at h₂
    rw [gridIndex_gridTime _ (tree_length_pos (hx n))] at h₁ h₂
    dsimp only [w, b]
    rw [stepPath_gridTime _ _ (tree_length_pos (hx n)) (hm n)]
    change ((x n).take (m n)).sum / (B n : ℝ) ≤
      (((x n).take ⌊((x n).length : ℝ) * (σ n r : ℝ)⌋₊).sum : ℝ) / B n
    apply (div_le_div_iff_of_pos_right (hB n)).mpr
    exact_mod_cast hinterval n _ h₁ h₂
  have hlow (r : unitInterval) (hr : r ∈ Ioo s t) : Function.leftLim Z t ≤ Z r := by
    by_contra! h
    obtain ⟨q, hrq, hq⟩ := exists_between h
    obtain ⟨n, h₁, h₂, h₃⟩ :=
      (hwindow r hr |>.and (((jumpAligned_tendsto_value hσ r).eventually
        (eventually_lt_nhds hrq)).and
        (eventually_lt_of_jumpAligned hσ hb hq (hq.trans_le (hjump t))))).exists
    exact (h₃.not_ge (h₁.trans h₂.le))
  have htEq : Function.leftLim Z t = Z t := by
    rcases (show t ≤ 1 from le_top).lt_or_eq with ht1 | rfl
    · apply le_antisymm (hjump t)
      by_contra! h
      obtain ⟨r, hr, hZr⟩ := exists_lt_leftLim_of_dropsBefore Z hbefore hst ht1 (sub_pos.mpr h)
      exact (hlow r hr).not_gt hZr
    · exact cadlag_leftLim_one_eq Z hZ1 hZpos hjump
  have hvalue := jumpAligned_tendsto_at hσ hb (continuousAt_of_cadlag_leftLim_eq Z t htEq)
  have hstart : Tendsto (fun n => w n (a n)) atTop (𝓝 (Z t)) := by
    have hadd := hvalue.add hnorm
    rw [add_zero] at hadd
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hvalue hadd
    · intro n
      simp only [w, a, stepPath_gridTime _ _ (tree_length_pos (hx n))]
      exact (div_le_div_iff_of_pos_right (hB n)).mpr
        (by exact_mod_cast hinterval n (l n) le_rfl (hlm n))
    · intro n
      simp only [w, a, stepPath_gridTime _ _ (tree_length_pos (hx n)), ← add_div]
      exact (div_le_div_iff_of_pos_right (hB n)).mpr (by exact_mod_cast hdiff n)
  have hbound : ∀ r ∈ Ioo s t, Z t ≤ Z r := by
    intro r hr
    simpa only [htEq] using hlow r hr
  apply firstReturn_of_leftLevel_le Z hZ0 hZpos hjump hmin hbefore hlocal hst ?_ hbound
  rcases jumpAligned_leftLim_or_value hσ ha hstart with h | h
  · exact h
  · by_contra! heq
    have hj : 0 < pathJump Z s := by
      apply sub_pos.mpr
      exact lt_of_le_of_ne (hjump s) (fun hsEq => heq (h.trans hsEq.symm))
    obtain ⟨r, hr, hZr⟩ := exists_lt_value_of_dropsAfter Z hafter
      (pos_of_pathJump_pos Z hj) hst hj
    exact (hbound r hr).not_gt (hZr.trans_eq h.symm)

/-- The window supporting a chord, with the prejump index for a closing pair.
`IsChildInterval [] 0 0 0` is allowed by the saturated bound and represents a degenerate
window. -/
@[expose] public def IsChildInterval (x : List ℤ) (j l m : ℕ) : Prop :=
  j ≤ l ∧ l ≤ m ∧ m ≤ x.length - 1 ∧ l ≤ j + 1 ∧
    (∀ i, j ≤ i → i ≤ m → (x.take m).sum ≤ (x.take i).sum) ∧
    (x.take j).sum ≤ (x.take m).sum + 1

private theorem limit_subset (Z : D 1 ℝ) (x : ℕ → List ℤ) (B : ℕ → ℝ)
    (hx : ∀ n, IsTreeExcursion (x n)) (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 Z))
    (hsize : Tendsto (fun n => (x n).length) atTop atTop)
    (hnorm : Tendsto (fun n => 1 / B n) atTop (𝓝 0))
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hmin : DistinctIntervalMinima Z) (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z) (hlocal : JumpsBeforeLocalMinimum Z)
    {R : ℕ → Set (unitInterval × unitInterval)}
    (hwindow : ∀ n p, p ∈ R n → ∃ j l m, IsChildInterval (x n) j l m ∧
      min p.1 p.2 = indexTime ((x n).length - 1) l ∧
      max p.1 p.2 = indexTime ((x n).length - 1) m) :
    limitRelation R ⊆ cadlagChordRelation Z := by
  rintro ⟨s, t⟩ ⟨φ, hφ, p, hp, hconv⟩
  choose j l m hw hlo hhi using fun n => hwindow (φ n) (p n) (hp n)
  have hjl n : j n ≤ l n := (hw n).1
  have hlm n : l n ≤ m n := (hw n).2.1
  have hm n : m n ≤ (x (φ n)).length - 1 := (hw n).2.2.1
  have hlj n : l n ≤ j n + 1 := (hw n).2.2.2.1
  have hab n : j n ≤ m n := (hjl n).trans (hlm n)
  have hb n : m n ≤ (x (φ n)).length := (hm n).trans (Nat.sub_le _ _)
  have hj n : j n ≤ (x (φ n)).length := (hab n).trans (hb n)
  have hsφ := hφ.tendsto_atTop
  have hlow : Tendsto (fun n => indexTime ((x (φ n)).length - 1) (l n)) atTop
      (𝓝 (min s t)) := (hconv.fst_nhds.min hconv.snd_nhds).congr hlo
  have hhigh : Tendsto (fun n => indexTime ((x (φ n)).length - 1) (m n)) atTop
      (𝓝 (max s t)) := (hconv.fst_nhds.max hconv.snd_nhds).congr hhi
  have ha := tendsto_gridTime_of_indexTime (x := x ∘ φ)
    (fun n => (hlm n).trans (hm n)) hj hjl hlj (hsize.comp hsφ) hlow
  have hb' := tendsto_gridTime_of_indexTime (x := x ∘ φ)
    hm hb (fun _ => le_rfl) (fun _ => Nat.le_succ _) (hsize.comp hsφ) hhigh
  have hret (hst : min s t < max s t) : IsFirstReturn Z (min s t) (max s t) :=
    firstReturn_of_walkIntervals Z (x ∘ φ) (B ∘ φ) (fun n => hx (φ n))
      (fun n => hB (φ n)) (hwalk.comp hsφ) (hnorm.comp hsφ) hZ0 hZ1 hZpos
      hjump hmin hafter hbefore hlocal j m hab hb
      (fun n => (hw n).2.2.2.2.1) (fun n => (hw n).2.2.2.2.2) hst ha hb'
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact Or.inr (Or.inl (by simpa [min_eq_left hst.le, max_eq_right hst.le] using
      (hret (by simpa [min_eq_left hst.le, max_eq_right hst.le] using hst))))
  · exact cadlagChordRelation_refl Z s
  · exact Or.inr (Or.inr (by simpa [min_eq_right hts.le, max_eq_left hts.le] using
      (hret (by simpa [min_eq_right hts.le, max_eq_left hts.le] using hts))))

/-- The stable compact limit from matched closing chords and bounded walk intervals. -/
public theorem tendsto_childRelations_stable (Z : D 1 ℝ) (x : ℕ → List ℤ) (B : ℕ → ℝ)
    (hx : ∀ n, IsTreeExcursion (x n)) (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 Z))
    (hsize : Tendsto (fun n => (x n).length) atTop atTop)
    (hnorm : Tendsto (fun n => 1 / B n) atTop (𝓝 0))
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hdense : DenseJumpTimes Z) (hmin : DistinctIntervalMinima Z)
    (hafter : DropsAfterPositiveJump Z) (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z)
    {R : ℕ → Set (unitInterval × unitInterval)}
    (hdiag : ∀ s : unitInterval, ∀ ε > 0,
      ∀ᶠ n in atTop, ∃ p ∈ R n, dist (s, s) p < ε)
    (hsymm : ∀ n p, p ∈ R n → p.swap ∈ R n)
    (hwrap : ∀ n j, ∀ hj : j < (x n).length, (x n)[j] ≠ -1 →
      ∃ m, IsClosingPair (x n) j m ∧
        (indexTime ((x n).length - 1) (j + 1), indexTime ((x n).length - 1) m) ∈ R n)
    (hwindow : ∀ n p, p ∈ R n → ∃ j l m, IsChildInterval (x n) j l m ∧
      min p.1 p.2 = indexTime ((x n).length - 1) l ∧
      max p.1 p.2 = indexTime ((x n).length - 1) m) :
    Tendsto (fun n => codedCompactsOfRelation (R n)) atTop (𝓝 (cadlagCompacts Z)) := by
  have happ : ApproximatesRelation (jumpCadlagChordRelation Z) R := by
    rintro ⟨s, t⟩ hp ε hε
    change s = t ∨ (0 < pathJump Z s ∧ IsFirstReturn Z s t) ∨
      (0 < pathJump Z t ∧ IsFirstReturn Z t s) at hp
    rcases hp with rfl | ⟨hj, hfr⟩ | ⟨hj, hfr⟩
    · exact hdiag s ε hε
    · exact approximates_ordered_jump Z x B hx hB hwalk (tendsto_mesh hsize) hwrap
        hZ1 hZpos hjump hbefore hlocal hj hfr hε
    · filter_upwards [approximates_ordered_jump Z x B hx hB hwalk (tendsto_mesh hsize) hwrap
        hZ1 hZpos hjump hbefore hlocal hj hfr hε] with n hn
      obtain ⟨⟨v, u⟩, hq, hd⟩ := hn
      have hh := max_lt_iff.mp hd
      exact ⟨(u, v), hsymm n (v, u) hq, max_lt hh.2 hh.1⟩
  apply tendsto_codedCompactsOfRelation _ _
    (happ.mono_of_subset_closure ?_)
    (limit_subset Z x B hx hB hwalk hsize hnorm hZ0 hZ1 hZpos
      hjump hmin hafter hbefore hlocal hwindow)
  rw [closure_jumpCadlagChordRelation Z hZ0 hZ1 hZpos hjump hdense hmin hafter hbefore hlocal]

end

end BGW.Laminations.SimplyGeneratedNoncrossingPartition
