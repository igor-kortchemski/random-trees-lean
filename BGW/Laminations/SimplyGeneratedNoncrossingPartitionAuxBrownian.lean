/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.SimplyGeneratedNoncrossingPartitionAuxClock
public import BGW.Laminations.BrownianWalkApproximation
import BGW.Laminations.BrownianWalkApproximationAux

/-!
# Brownian approximation by consecutive sibling chords

A low–high–low window of a continuous excursion specifies the two endpoint
windows of a discrete sibling chord.
-/

namespace BGW.Laminations.SimplyGeneratedNoncrossingPartition

open Set Filter Topology TopologicalSpace BGW.Skorokhod

noncomputable section

private theorem eventually_path_close
    {f : C(unitInterval, ℝ)} {x : ℕ → List ℤ} {B : ℕ → ℝ}
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 (ofContinuous (T := 1) f)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t : unitInterval, |stepPath (x n) (B n) t - f t| < δ := by
  filter_upwards [(tendsto_iSup_dist_of_tendsto_ofContinuous hwalk).eventually
    (eventually_lt_nhds hδ)] with n hn t
  rw [← Real.dist_eq]
  refine (le_ciSup ?_ t).trans_lt hn
  simpa [ofContinuous] using
    bddAbove_comp_dist (T := 1) zero_le_one (stepPath (x n) (B n))
      (ofContinuous (T := 1) f) (OrderIso.refl _)

private theorem step_grid_diff_le {f : C(unitInterval, ℝ)} {x : List ℤ} {B δ : ℝ}
    (hpos : 0 < x.length) (hclose : ∀ t, |stepPath x B t - f t| < δ)
    {i : ℕ} (hi : i < x.length) :
    ((x.take (i + 1)).sum : ℝ) / B - ((x.take i).sum : ℝ) / B ≤ 2 * δ := by
  let t := gridTime x (i + 1) hi
  have ht : 0 < t := show 0 < ((i + 1 : ℕ) : ℝ) / x.length by positivity
  have hceil : ⌈(x.length : ℝ) * (t : ℝ)⌉ = (i + 1 : ℕ) := by
    change ⌈(x.length : ℝ) * (((i + 1 : ℕ) : ℝ) / x.length)⌉ = _
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hpos.ne'),
      Int.ceil_natCast]
  have hlim := leftLim_stepPath x B hpos ht
  have hprev : ((⌈(x.length : ℝ) * (t : ℝ)⌉ - 1).toNat) = i := by rw [hceil]; omega
  rw [hprev] at hlim
  let _ := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hleft : f t - Function.leftLim (stepPath x B) t ≤ δ := by
    apply le_of_tendsto ((f.continuous.continuousAt.continuousWithinAt
      (s := Iio t)).tendsto.sub ((isCadlag (stepPath x B)).tendsto_nhdsLT_leftLim t))
    exact Eventually.of_forall fun u => by
      linarith [(abs_lt.mp (hclose u)).1]
  have hright := (abs_lt.mp (hclose t)).2
  rw [hlim] at hleft
  rw [stepPath_gridTime x B hpos (show i + 1 ≤ x.length from hi)] at hright
  linarith

private def gridIndex (x : List ℤ) (t : unitInterval) : ℕ :=
  ⌊(x.length : ℝ) * (t : ℝ)⌋₊

private theorem gridIndex_mono (x : List ℤ) : Monotone (gridIndex x) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

private theorem time_of_index_between {x : List ℤ} {a b : unitInterval} (hab : a ≤ b)
    {j : ℕ} (ha : gridIndex x a ≤ j) (hb : j ≤ gridIndex x b) :
    ∃ u ∈ Icc a b, gridIndex x u = j := by
  by_cases hj : j = gridIndex x a
  · exact ⟨a, ⟨le_rfl, hab⟩, hj.symm⟩
  have hx : 0 < x.length := by
    have hbj : gridIndex x b ≤ x.length := le_gridIndex x b
    omega
  have hjx : j ≤ x.length := hb.trans (le_gridIndex x b)
  refine ⟨gridTime x j hjx, ⟨?_, ?_⟩, gridIndex_gridTime x hx hjx⟩
  · change (a : ℝ) ≤ (j : ℝ) / x.length
    apply (le_div_iff₀ (Nat.cast_pos.mpr hx)).mpr
    rw [mul_comm]
    exact (Nat.lt_of_floor_lt (lt_of_le_of_ne ha (Ne.symm hj))).le
  · change (j : ℝ) / x.length ≤ (b : ℝ)
    apply (div_le_iff₀ (Nat.cast_pos.mpr hx)).mpr
    rw [mul_comm]
    exact (Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg _) b.2.1)).mp hb

private theorem dist_gridTime_gridIndex (w : List ℤ) (hw : 0 < w.length) (u : unitInterval) :
    dist u (gridTime w (gridIndex w u) (le_gridIndex w u)) ≤ 1 / (w.length : ℝ) := by
  let j := gridIndex w u
  have hp : (0 : ℝ) < w.length := Nat.cast_pos.mpr hw
  have hl : (j : ℝ) ≤ (w.length : ℝ) * (u : ℝ) :=
    Nat.floor_le (mul_nonneg hp.le u.property.1)
  have hh : (w.length : ℝ) * (u : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  change |(u : ℝ) - (j : ℝ) / w.length| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by rwa [mul_comm])))]
  apply (le_div_iff₀ hp).mpr
  rw [sub_mul, div_mul_cancel₀ _ hp.ne', mul_comm (u : ℝ)]
  linarith

/-- A low–high–low window produces a consecutive sibling chord. -/
private theorem approximates_windows
    {f : C(unitInterval, ℝ)} {x : ℕ → List ℤ} {B : ℕ → ℝ}
    (hx : ∀ n, IsTreeExcursion (x n)) (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 (ofContinuous (T := 1) f)))
    (hmesh : Tendsto (fun n => 1 / ((x n).length : ℝ)) atTop (𝓝 0))
    {R : ℕ → Set (unitInterval × unitInterval)}
    (hchord : ∀ n a l m, a ≤ l → ((x n).take a).sum < ((x n).take l).sum →
      m ≤ (x n).length → IsLevelSuccessor (x n) l m →
      ∃ i, a < i ∧ i ≤ l ∧ i ≤ (x n).length - 1 ∧ m ≤ (x n).length - 1 ∧
        (indexTime ((x n).length - 1) i, indexTime ((x n).length - 1) m) ∈ R n)
    {s t a b c d : unitInterval} {L ε : ℝ} (hε : 0 < ε)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hs : ∀ u ∈ Icc a b, dist s u < ε / 2) (ht : ∀ u ∈ Icc c d, dist t u < ε / 2)
    (ha : f a < L) (hd : f d < L) (hmid : ∀ u ∈ Icc b c, L < f u) :
    ∀ᶠ n in atTop, ∃ q ∈ R n, dist (s, t) q < ε := by
  obtain ⟨v, hv, hvmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hbc) f.continuous.continuousOn
  let δ := min ((L - max (f a) (f d)) / 2) ((f v - L) / 4)
  have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr (max_lt ha hd)))
    (div_pos (sub_pos.mpr (hmid v hv)) (by norm_num))
  have hδlow : δ ≤ (L - max (f a) (f d)) / 2 := min_le_left _ _
  have hδhigh : δ ≤ (f v - L) / 4 := min_le_right _ _
  filter_upwards [eventually_path_close hwalk hδ,
    hmesh.eventually (Iio_mem_nhds (show 0 < ε / 4 by positivity))]
    with n hn hmeshN
  classical
  let w := x n
  let W : ℕ → ℝ := fun i => ((w.take i).sum : ℝ) / B n
  let F := gridIndex w
  have hW (u : unitInterval) : |W (F u) - f u| < δ := hn u
  have hlowA : W (F a) < L := by linarith [(abs_lt.mp (hW a)).2, le_max_left (f a) (f d)]
  have hlowD : W (F d) < L := by linarith [(abs_lt.mp (hW d)).2, le_max_right (f a) (f d)]
  have hhigh (i : ℕ) (hib : F b ≤ i) (hic : i ≤ F c) : L + 2 * δ < W i := by
    obtain ⟨u, hu, rfl⟩ := time_of_index_between hbc hib hic
    change L + 2 * δ < W (F u)
    have hfu : f v ≤ f u := hvmin hu
    have herr := (abs_lt.mp (hW u)).1
    linarith only [herr, hfu, hδhigh, hδ]
  let l := Nat.findGreatest (fun i => W i ≤ L + 2 * δ) (F b)
  have halow : W (F a) ≤ L + 2 * δ := by linarith
  have hal : F a ≤ l := Nat.le_findGreatest (gridIndex_mono w hab) halow
  have hlb : l ≤ F b := Nat.findGreatest_le _
  have hlhigh : W l ≤ L + 2 * δ := Nat.findGreatest_spec (P := fun i => W i ≤ L + 2 * δ)
    (gridIndex_mono w hab) halow
  have hllt : l < F b := lt_of_le_of_ne hlb fun h =>
    (hhigh (F b) le_rfl (gridIndex_mono w hbc)).not_ge (h ▸ hlhigh)
  have hl : L < W l := by
    have hj : L + 2 * δ < W (l + 1) := lt_of_not_ge
      (Nat.findGreatest_is_greatest (P := fun i => W i ≤ L + 2 * δ)
        (Nat.lt_succ_self _) hllt)
    have hi : l < w.length := hllt.trans_le (le_gridIndex w b)
    have hdif : W (l + 1) - W l ≤ 2 * δ := step_grid_diff_le (tree_length_pos (hx n)) hn hi
    linarith
  have hdrop : (w.take (F d)).sum < (w.take l).sum := by
    exact_mod_cast (div_lt_div_iff_of_pos_right (hB n)).mp (hlowD.trans hl)
  obtain ⟨m, hlm, hmd, hsucc⟩ := exists_levelSuccessor_before (hx n).1
    (hlb.trans (gridIndex_mono w (hbc.trans hcd))) (le_gridIndex w d) hdrop
  have hmlow : W m ≤ L + 2 * δ := by
    apply le_trans _ hlhigh
    apply (div_le_div_iff_of_pos_right (hB n)).mpr
    have hprefix : (w.take m).sum = (w.take l).sum - 1 := hsucc.2.1
    exact_mod_cast (show (w.take m).sum ≤ (w.take l).sum by rw [hprefix]; omega)
  have hcm : F c ≤ m := by
    by_contra! hm
    by_cases hb' : m ≤ F b
    · exact Nat.findGreatest_is_greatest (P := fun i => W i ≤ L + 2 * δ) hlm hb' hmlow
    · exact (hhigh m (by omega) hm.le).not_ge hmlow
  have hdropA : (w.take (F a)).sum < (w.take l).sum := by
    exact_mod_cast (div_lt_div_iff_of_pos_right (hB n)).mp (hlowA.trans hl)
  obtain ⟨i, hai, hil, hib, hmb, hmem⟩ := hchord n (F a) l m hal hdropA
    (hmd.trans (le_gridIndex w d)) hsucc
  obtain ⟨u, hu, huind⟩ := time_of_index_between hab hai.le (hil.trans hlb)
  obtain ⟨v, hv, hvind⟩ := time_of_index_between hcd hcm hmd
  have hnear (z : unitInterval) {k : ℕ} (hzk : gridIndex w z = k)
      (hk : k ≤ w.length - 1) : dist z (indexTime (w.length - 1) k) < ε / 2 := by
    let hk' : k ≤ w.length := hk.trans (Nat.sub_le _ _)
    have hfirst := dist_gridTime_gridIndex w (tree_length_pos (hx n)) z
    have hgrid : gridTime w (gridIndex w z) (le_gridIndex w z) = gridTime w k hk' :=
      Subtype.ext (congrArg (fun m : ℕ => (m : ℝ) / w.length) hzk)
    rw [hgrid] at hfirst
    have hnext := dist_indexTime_gridTime w hk hk'
    rw [dist_comm] at hnext
    exact (dist_triangle z (gridTime w k hk') _).trans_lt (by linarith)
  refine ⟨(indexTime (w.length - 1) i, indexTime (w.length - 1) m), hmem, max_lt ?_ ?_⟩
  · exact (dist_triangle s u _).trans_lt ((add_lt_add (hs u hu) (hnear u huind hib)).trans_eq
      (add_halves ε))
  · exact (dist_triangle t v _).trans_lt ((add_lt_add (ht v hv) (hnear v hvind hmb)).trans_eq
      (add_halves ε))

/-- The diagonal chords at all vertex times, including the root.
`vertexDiagonals []` is empty. -/
@[expose] public def vertexDiagonals (x : List ℤ) : Set (unitInterval × unitInterval) :=
  range fun i : Fin x.length =>
    (indexTime (x.length - 1) i.val, indexTime (x.length - 1) i.val)

/-- The vertex diagonals approach every point on the boundary. -/
public theorem approx_vertexDiagonals {x : ℕ → List ℤ}
    (hsize : Tendsto (fun n => (x n).length) atTop atTop) (s : unitInterval)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ p ∈ vertexDiagonals (x n), dist (s, s) p < ε := by
  have hdrop : Tendsto (fun n => ((x n).drop 1).length) atTop atTop := by
    simpa only [List.length_drop, Function.comp_def] using (tendsto_sub_atTop_nat 1).comp hsize
  filter_upwards [(tendsto_mesh hdrop).eventually (Iio_mem_nhds hε),
    hsize.eventually_ge_atTop 2] with n hn hsizeN
  let w := (x n).drop 1
  have hlen : 0 < w.length := by simp [w]; omega
  let i := gridIndex w s
  have hi : i ≤ w.length := le_gridIndex w s
  have hb : i < (x n).length := by simp [w] at hi; omega
  let v := indexTime ((x n).length - 1) i
  have hv : v = gridTime w i hi := by
    apply Subtype.ext
    have H : w.length = (x n).length - 1 := List.length_drop
    change (v : ℝ) = (i : ℝ) / w.length
    rw [H]
    exact coe_indexTime (H ▸ hi)
  have hd : dist s v < ε := by rw [hv]; exact (dist_gridTime_gridIndex w hlen s).trans_lt hn
  exact ⟨(v, v), ⟨⟨i, hb⟩, rfl⟩, max_lt hd hd⟩

private theorem norm_boundaryPoint (t : unitInterval) : ‖(boundaryPoint t : ℂ)‖ = 1 := by
  rw [boundaryPoint, Complex.norm_exp]
  simp

/-- A boundary diagonal does not cross an arbitrary chord. -/
public theorem nonCrossingPair_diag (s : unitInterval) (p : unitInterval × unitInterval) :
    NonCrossingPair (s, s) p := by
  by_cases h : chord s s = chord p.1 p.2
  · exact Or.inl h
  apply Or.inr
  rw [Set.disjoint_left]
  intro z hz₀ hzp
  have hz₀' : z = boundaryPoint s := by
    apply Subtype.ext
    simpa [openChord] using hz₀
  apply h
  change (z : ℂ) ∈ openSegment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) at hzp
  have hne : (boundaryPoint p.1 : ℂ) = boundaryPoint p.2 := by
    by_contra hne
    rcases hzp with ⟨a, b, ha, hb, hab, hz⟩
    have hlt := norm_combo_lt_of_ne
      (show ‖(boundaryPoint p.1 : ℂ)‖ ≤ 1 by rw [norm_boundaryPoint])
      (show ‖(boundaryPoint p.2 : ℂ)‖ ≤ 1 by rw [norm_boundaryPoint])
      hne ha hb hab
    rw [hz, hz₀', norm_boundaryPoint] at hlt
    exact (lt_irrefl 1 hlt)
  rw [hne, openSegment_same] at hzp
  have hp : (boundaryPoint p.2 : ℂ) = boundaryPoint s := by
    rw [← hz₀']
    exact hzp.symm
  ext x
  change (x : ℂ) ∈ segment ℝ (boundaryPoint s : ℂ) (boundaryPoint s : ℂ) ↔
    (x : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ)
  rw [hne, hp]

private theorem nonCrossingPair_root (p : unitInterval × unitInterval) :
    NonCrossingPair (0, 1) p ∧ NonCrossingPair (1, 0) p := by
  have hd := nonCrossingPair_diag 0 p
  exact ⟨by simpa [NonCrossingPair, chord, openChord, ← boundaryPoint_zero_eq_one] using hd,
    by simpa [NonCrossingPair, chord, openChord, ← boundaryPoint_zero_eq_one] using hd⟩

/-- Brownian compact convergence from approximate consecutive sibling chords and noncrossing. -/
public theorem tendsto_childRelations_brownian (f : C(unitInterval, ℝ))
    (x : ℕ → List ℤ) (B : ℕ → ℝ)
    (hx : ∀ n, IsTreeExcursion (x n)) (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 (ofContinuous (T := 1) f)))
    (hsize : Tendsto (fun n => (x n).length) atTop atTop)
    (hf : DistinctLocalMinima f) (hloop : f 0 = f 1) (hmin : ∀ t, f 0 ≤ f t)
    {R : ℕ → Set (unitInterval × unitInterval)}
    (hdiag : ∀ s : unitInterval, ∀ ε > 0,
      ∀ᶠ n in atTop, ∃ p ∈ R n, dist (s, s) p < ε)
    (hsymm : ∀ n p, p ∈ R n → p.swap ∈ R n)
    (hnc : ∀ n, NonCrossingFamily (R n))
    (hchord : ∀ n a l m, a ≤ l → ((x n).take a).sum < ((x n).take l).sum →
      m ≤ (x n).length → IsLevelSuccessor (x n) l m →
      ∃ i, a < i ∧ i ≤ l ∧ i ≤ (x n).length - 1 ∧ m ≤ (x n).length - 1 ∧
        (indexTime ((x n).length - 1) i, indexTime ((x n).length - 1) m) ∈ R n) :
    Tendsto (fun n => codedCompactsOfRelation (R n)) atTop (𝓝 (continuousCompacts f)) := by
  let S n := insert ((0, 1) : unitInterval × unitInterval) (insert (1, 0) (R n))
  have hsnd : ∀ n p, p ∈ S n → p.swap ∈ S n := by
    intro n p hp
    change p = (0, 1) ∨ p = (1, 0) ∨ _ at hp
    rcases hp with rfl | rfl | hp
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hsymm n p hp))
  have hord {s t : unitInterval} (hst : s < t) (hp : (s, t) ∈ continuousChordRelation f)
      {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∃ p ∈ S n, dist (s, t) p < ε := by
    by_cases h : (s, t) = (0, 1)
    · exact Eventually.of_forall fun n => ⟨(s, t), Or.inl h, by simpa only [dist_self]⟩
    obtain ⟨a, b, c, d, hab, hbc, hcd, hs, ht, L, ha, hd, hmid⟩ :=
      ConditionedDissection.chord_windows f hf hmin (fun t => hloop ▸ hmin t)
        hst h hp (half_pos hε)
    filter_upwards [approximates_windows hx hB hwalk (tendsto_mesh hsize) hchord hε
      hab.le hbc hcd.le hs ht ha hd hmid] with n hn
    obtain ⟨p, hp, hd⟩ := hn
    exact ⟨p, Or.inr (Or.inr hp), hd⟩
  have happ : ApproximatesRelation (continuousChordRelation f) S := by
    rintro ⟨s, t⟩ hp ε hε
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact hord hst hp hε
    · filter_upwards [hdiag s ε hε] with n hn
      obtain ⟨p, hp, hd⟩ := hn
      exact ⟨p, Or.inr (Or.inr hp), hd⟩
    · filter_upwards [hord hts ((continuousChordRelation_symm f).mp hp) hε] with n hn
      obtain ⟨⟨v, u⟩, hp, hd⟩ := hn
      have hh := max_lt_iff.mp hd
      exact ⟨(u, v), hsnd n (v, u) hp, max_lt hh.2 hh.1⟩
  have hnS n : NonCrossingFamily (S n) := by
    intro p hp q hq
    rcases hp with rfl | rfl | hp
    · exact (nonCrossingPair_root q).1
    · exact (nonCrossingPair_root q).2
    rcases hq with rfl | rfl | hq
    · exact (nonCrossingPair_root p).1.symm
    · exact (nonCrossingPair_root p).2.symm
    · exact hnc n _ hp _ hq
  have h := tendsto_codedCompactsOfRelation_of_maximal _ _ happ hnS
    (continuousCompacts_maximal f hloop hmin)
  refine h.congr fun n => ?_
  apply NonemptyCompacts.ext
  change closure (codedSet (S n)) = closure (codedSet (R n))
  congr 1
  have h01 : chord 0 1 = chord 0 0 := by simp [chord, ← boundaryPoint_zero_eq_one]
  have h10 : chord 1 0 = chord 0 0 := by simp [chord, ← boundaryPoint_zero_eq_one]
  ext z
  simp [S, codedSet, h01, h10]

end

end BGW.Laminations.SimplyGeneratedNoncrossingPartition
