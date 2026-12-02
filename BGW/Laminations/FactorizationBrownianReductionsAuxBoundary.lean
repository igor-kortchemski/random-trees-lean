/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.BrownianWalkApproximationAux
public import BGW.Laminations.FactorizationBrownianReductionsAuxComplement

/-!
# Boundary points of coding-excursion laminations

For a nonnegative continuous excursion with distinct interior local minima, every boundary point
is approached by points of nondegenerate chords lying in the open disk, uniformly at a positive
distance from the circle. Consequently, a compact obtained from another by adding boundary points
is Hausdorff-close to it as soon as the larger compact is close to the coded lamination. All
statements are implementation support for the [FerayKortchemski2018] dotted reductions.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
open BGW BGW.Skorokhod

namespace BGW.Laminations.LongCycleFactorization.AuxBoundary

open BGW.Laminations

noncomputable section

/-- The coding-excursion conditions, unbundled. -/
abbrev CodingConditions (f : C(unitInterval, ℝ)) : Prop :=
  f 0 = 0 ∧ f 1 = 0 ∧ (∀ t, 0 ≤ f t) ∧ DistinctLocalMinima f

/-- The last time at most a level before a higher point. -/
private theorem exists_last_le {f : C(unitInterval, ℝ)} {a w : unitInterval} (haw : a ≤ w)
    {h : ℝ} (ha : f a ≤ h) (hw : h < f w) :
    ∃ c, a ≤ c ∧ c < w ∧ f c = h ∧ ∀ x, c < x → x ≤ w → h < f x := by
  let S : Set unitInterval := Icc a w ∩ {x | f x ≤ h}
  have hSc : IsCompact S :=
    (isClosed_Icc.inter (isClosed_le f.continuous continuous_const)).isCompact
  obtain ⟨c, ⟨⟨hac, hcw⟩, hch⟩, hcmax⟩ := hSc.exists_isGreatest ⟨a, ⟨le_rfl, haw⟩, ha⟩
  have hcw' : c < w := lt_of_le_of_ne hcw fun h' => by
    rw [h'] at hch
    exact absurd hch (not_le.mpr hw)
  have hgt : ∀ x, c < x → x ≤ w → h < f x := fun x hcx hxw => by
    by_contra hle
    exact absurd (hcmax ⟨⟨hac.trans hcx.le, hxw⟩, not_lt.mp hle⟩) (not_le.mpr hcx)
  refine ⟨c, hac, hcw', le_antisymm hch (not_lt.mp fun hlt => ?_), hgt⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo hcw'.le f.continuous.continuousOn ⟨hlt, hw⟩
  exact absurd (hgt x hx.1 hx.2.le) (by rw [hfx]; exact lt_irrefl h)

/-- The first time at most a level after a higher point. -/
private theorem exists_first_le {f : C(unitInterval, ℝ)} {w b : unitInterval} (hwb : w ≤ b)
    {h : ℝ} (hw : h < f w) (hb : f b ≤ h) :
    ∃ d, w < d ∧ d ≤ b ∧ f d = h ∧ ∀ x, w ≤ x → x < d → h < f x := by
  let S : Set unitInterval := Icc w b ∩ {x | f x ≤ h}
  have hSc : IsCompact S :=
    (isClosed_Icc.inter (isClosed_le f.continuous continuous_const)).isCompact
  obtain ⟨d, ⟨⟨hwd, hdb⟩, hdh⟩, hdmin⟩ := hSc.exists_isLeast ⟨b, ⟨hwb, le_rfl⟩, hb⟩
  have hwd' : w < d := lt_of_le_of_ne hwd fun h' => by
    rw [← h'] at hdh
    exact absurd hdh (not_le.mpr hw)
  have hgt : ∀ x, w ≤ x → x < d → h < f x := fun x hwx hxd => by
    by_contra hle
    exact absurd (hdmin ⟨⟨hwx, hxd.le.trans hdb⟩, not_lt.mp hle⟩) (not_le.mpr hxd)
  refine ⟨d, hwd', hdb, le_antisymm hdh (not_lt.mp fun hlt => ?_), hgt⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo' hwd'.le f.continuous.continuousOn ⟨hlt, hw⟩
  exact absurd (hgt x hx.1.le hx.2) (by rw [hfx]; exact lt_irrefl h)

/-- Two points with different values produce a nondegenerate chord with an endpoint between
them. Only the excursion conditions are used, not the local-minimum regularity. -/
theorem exists_chord_between {f : C(unitInterval, ℝ)} (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hpos : ∀ t, 0 ≤ f t)
    {u w : unitInterval} (hu0 : 0 < u) (huw : u < w) (hw1 : w < 1) (hne : f u ≠ f w) :
    ∃ a b : unitInterval, (a, b) ∈ continuousChordRelation f ∧ 0 < a ∧ a < b ∧ b < 1 ∧
      ((u ≤ a ∧ a ≤ w) ∨ (u ≤ b ∧ b ≤ w)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set h := (f u + f w) / 2
    have hh0 : 0 < h := by have := hpos u; simp only [h]; linarith
    obtain ⟨c, huc, hcw, hfc, hc⟩ := exists_last_le huw.le
      (show f u ≤ h by simp only [h]; linarith) (show h < f w by simp only [h]; linarith)
    obtain ⟨d, hwd, -, hfd, hd⟩ := exists_first_le (b := 1) le_top
      (show h < f w by simp only [h]; linarith) (by rw [hf1]; exact hh0.le)
    refine ⟨c, d, ?_, hu0.trans_le huc, hcw.trans hwd, lt_of_le_of_ne le_top fun h1 => ?_,
      Or.inl ⟨huc, hcw.le⟩⟩
    · rw [ConditionedDissection.ordered_chord_iff f (hcw.trans hwd).le]
      refine ⟨hfc.trans hfd.symm, fun x hx => ?_⟩
      rw [hfc]
      rcases eq_or_lt_of_le hx.1 with rfl | hcx
      · exact hfc.ge
      rcases le_or_gt x w with hxw | hwx
      · exact (hc x hcx hxw).le
      rcases eq_or_lt_of_le hx.2 with rfl | hxd
      · exact hfd.ge
      · exact (hd x hwx.le hxd).le
    · rw [h1, hf1] at hfd
      linarith
  · set h := (f u + f w) / 2
    have hh0 : 0 < h := by have := hpos w; simp only [h]; linarith
    obtain ⟨d, hud, hdw, hfd, hd⟩ := exists_first_le huw.le
      (show h < f u by simp only [h]; linarith) (show f w ≤ h by simp only [h]; linarith)
    obtain ⟨c, -, hcu, hfc, hc⟩ := exists_last_le (a := 0) bot_le
      (by rw [hf0]; exact hh0.le) (show h < f u by simp only [h]; linarith)
    refine ⟨c, d, ?_, lt_of_le_of_ne bot_le fun h0 => ?_, hcu.trans hud, hdw.trans_lt hw1,
      Or.inr ⟨hud.le, hdw⟩⟩
    · rw [ConditionedDissection.ordered_chord_iff f (hcu.trans hud).le]
      refine ⟨hfc.trans hfd.symm, fun x hx => ?_⟩
      rw [hfc]
      rcases eq_or_lt_of_le hx.1 with rfl | hcx
      · exact hfc.ge
      rcases le_or_gt x u with hxu | hux
      · exact (hc x hcx hxu).le
      rcases eq_or_lt_of_le hx.2 with rfl | hxd
      · exact hfd.ge
      · exact (hd x hux.le hxd).le
    · rw [← h0, hf0] at hfc
      linarith

/-- A function with distinct interior local minima is not constant on an interior interval. -/
private theorem exists_ne_between {f : C(unitInterval, ℝ)} (hf : DistinctLocalMinima f)
    {p q : unitInterval} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    ∃ u w, p ≤ u ∧ u < w ∧ w ≤ q ∧ f u ≠ f w := by
  by_contra hcon
  push Not at hcon
  have hpq' : (p : ℝ) < q := hpq
  have hconst : ∀ z ∈ Icc p q, f z = f p := fun z hz => by
    rcases eq_or_lt_of_le hz.1 with rfl | hpz
    · rfl
    · exact (hcon p z le_rfl hpz hz.2).symm
  have hloc : ∀ z ∈ Ioo p q, IsLocalMin f z := fun z hz => by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
    rw [hconst z (Ioo_subset_Icc_self hz), hconst y (Ioo_subset_Icc_self hy)]
  let x₁ : unitInterval := ⟨(2 * (p : ℝ) + q) / 3, by constructor <;> linarith [p.2.1, q.2.2]⟩
  let x₂ : unitInterval := ⟨((p : ℝ) + 2 * q) / 3, by constructor <;> linarith [p.2.1, q.2.2]⟩
  have h₁ : x₁ ∈ Ioo p q := ⟨show (p : ℝ) < _ by simp only [x₁]; linarith,
    show _ < (q : ℝ) by simp only [x₁]; linarith⟩
  have h₂ : x₂ ∈ Ioo p q := ⟨show (p : ℝ) < _ by simp only [x₂]; linarith,
    show _ < (q : ℝ) by simp only [x₂]; linarith⟩
  have hint (z : unitInterval) (hz : z ∈ Ioo p q) : z ∈ Ioo (0 : unitInterval) 1 :=
    ⟨hp.trans hz.1, hz.2.trans hq⟩
  have heq := hf (hint _ h₁) (hint _ h₂) (hloc _ h₁) (hloc _ h₂)
    ((hconst _ (Ioo_subset_Icc_self h₁)).trans (hconst _ (Ioo_subset_Icc_self h₂)).symm)
  have := congrArg Subtype.val heq
  simp only [x₁, x₂] at this
  linarith

/-- Distinct boundary times inside the open unit interval give distinct boundary points. -/
private theorem boundaryPoint_ne {a b : unitInterval} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (boundaryPoint a : ℂ) ≠ (boundaryPoint b : ℂ) := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him := congrArg Complex.im hk
  simp at him
  have ha' : (0 : ℝ) < a := ha
  have hab' : (a : ℝ) < b := hab
  have hb' : (b : ℝ) < 1 := hb
  have hk' : ((b : ℝ) - a) = k := by
    have hpi := Real.pi_pos
    have : 2 * Real.pi * ((b : ℝ) - a - k) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (k : ℝ) < 1 := by linarith
  have : (0 : ℤ) < k := by exact_mod_cast hk0
  have : k < (1 : ℤ) := by exact_mod_cast hk1
  omega

/-- The norm of a boundary point is one. -/
theorem norm_boundaryPoint (t : unitInterval) : ‖(boundaryPoint t : ℂ)‖ = 1 := by
  simp [boundaryPoint, Complex.norm_exp]

/-- Points of a nondegenerate chord near one endpoint lie in the open disk. -/
private theorem exists_chord_point_near {s t : unitInterval}
    (hst : (boundaryPoint s : ℂ) ≠ (boundaryPoint t : ℂ)) {η : ℝ} (hη : 0 < η) :
    ∃ z ∈ chord s t, ‖(z : ℂ)‖ < 1 ∧ dist z (boundaryPoint s) < η := by
  set l := min (1 / 2) (η / 8) with hl
  have hl0 : 0 < l := lt_min (by norm_num) (by positivity)
  have hl1 : l < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let z' : ℂ := (1 - l) • (boundaryPoint s : ℂ) + l • (boundaryPoint t : ℂ)
  have hzseg : z' ∈ segment ℝ (boundaryPoint s : ℂ) (boundaryPoint t : ℂ) :=
    ⟨1 - l, l, by linarith, hl0.le, by ring, rfl⟩
  have hznorm : ‖z'‖ < 1 :=
    norm_combo_lt_of_ne (norm_boundaryPoint s).le (norm_boundaryPoint t).le hst
      (by linarith) hl0 (by ring)
  refine ⟨⟨z', mem_closedBall_zero_iff.mpr hznorm.le⟩, hzseg, hznorm, ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm]
  have : z' - (boundaryPoint s : ℂ) = l • ((boundaryPoint t : ℂ) - (boundaryPoint s : ℂ)) := by
    simp only [z', smul_sub, sub_smul, one_smul]
    abel
  rw [this, norm_smul, Real.norm_of_nonneg hl0.le]
  have hd : ‖(boundaryPoint t : ℂ) - (boundaryPoint s : ℂ)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_boundaryPoint, norm_boundaryPoint]
    norm_num
  have : l ≤ η / 8 := min_le_right _ _
  have := mul_le_mul_of_nonneg_left hd hl0.le
  linarith

/-- Every boundary point is approached by points of the coded lamination in the open disk. -/
private theorem exists_interior_point_near {f : C(unitInterval, ℝ)} (hf : CodingConditions f)
    (s : unitInterval) {η : ℝ} (hη : 0 < η) :
    ∃ z ∈ (continuousCompacts f : Set ClosedDisk), ‖(z : ℂ)‖ < 1 ∧
      dist z (boundaryPoint s) < η := by
  set σ := min (1 / 8) (η / (32 * Real.pi)) with hσ
  have hσ0 : 0 < σ := lt_min (by norm_num) (by positivity)
  have hσ8 : σ ≤ 1 / 8 := min_le_left _ _
  have hση : σ * (16 * Real.pi) ≤ η / 2 := by
    have : σ ≤ η / (32 * Real.pi) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set p' : ℝ := max σ (min (s : ℝ) (1 - 2 * σ))
  have hp'1 : σ ≤ p' := le_max_left _ _
  have hp'2 : p' ≤ 1 - 2 * σ := max_le (by linarith) (min_le_right _ _)
  have hp's : |p' - s| ≤ 2 * σ := by
    rw [abs_le]
    constructor
    · rcases le_total (s : ℝ) (1 - 2 * σ) with h | h
      · have : (s : ℝ) ≤ p' := le_max_of_le_right (le_min le_rfl h)
        linarith
      · have : 1 - 2 * σ ≤ p' := le_max_of_le_right (le_min h le_rfl)
        linarith [s.2.2]
    · rcases le_total (s : ℝ) σ with h | h
      · have : p' ≤ σ := max_le le_rfl ((min_le_left _ _).trans h)
        linarith [s.2.1]
      · have : p' ≤ s := max_le h (min_le_left _ _)
        linarith
  let p : unitInterval := ⟨p', by constructor <;> linarith⟩
  let q : unitInterval := ⟨p' + σ, by constructor <;> linarith⟩
  have hp : (0 : unitInterval) < p := show (0 : ℝ) < p' by linarith
  have hpq : p < q := show p' < p' + σ by linarith
  have hq : q < (1 : unitInterval) := show p' + σ < 1 by linarith
  obtain ⟨u, w, hpu, huw, hwq, hne⟩ := exists_ne_between hf.2.2.2 hp hpq hq
  obtain ⟨a, b, hab, ha0, hab', hb1, hend⟩ :=
    exists_chord_between hf.1 hf.2.1 hf.2.2.1 (hp.trans_le hpu) huw (hwq.trans_lt hq) hne
  have hmem (e : unitInterval) (he : u ≤ e ∧ e ≤ w) :
      dist (boundaryPoint e) (boundaryPoint s) ≤ η / 2 := by
    refine (AuxComplement.dist_boundaryPoint_le e s).trans ?_
    have h1 : (p : ℝ) ≤ e := hpu.trans he.1
    have h2 : (e : ℝ) ≤ q := he.2.trans hwq
    have h3 : |(e : ℝ) - s| ≤ 3 * σ := by
      rw [abs_le] at hp's ⊢
      simp only [p, q] at h1 h2
      constructor <;> linarith [hp's.1, hp's.2]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have h5 := mul_pos Real.pi_pos hσ0
    linarith
  have hne' := boundaryPoint_ne ha0 hab' hb1
  have hsub (x y : unitInterval) (hxy : (x, y) ∈ continuousChordRelation f) :
      chord x y ⊆ (continuousCompacts f : Set ClosedDisk) := fun z hz =>
    subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨(x, y), Set.mem_iUnion.mpr ⟨hxy, hz⟩⟩))
  rcases hend with he | he
  · obtain ⟨z, hz, hz1, hzd⟩ := exists_chord_point_near hne' (half_pos hη)
    exact ⟨z, hsub a b hab hz, hz1,
      (dist_triangle z (boundaryPoint a) (boundaryPoint s)).trans_lt (by linarith [hmem a he])⟩
  · obtain ⟨z, hz, hz1, hzd⟩ := exists_chord_point_near hne'.symm (half_pos hη)
    have hba : (b, a) ∈ continuousChordRelation f :=
      (continuousChordRelation_symm f).mp hab
    exact ⟨z, hsub b a hba hz, hz1,
      (dist_triangle z (boundaryPoint b) (boundaryPoint s)).trans_lt (by linarith [hmem b he])⟩

/-- A uniform positive distance from the circle for interior approximants of boundary points. -/
private theorem exists_uniform_interior {f : C(unitInterval, ℝ)} (hf : CodingConditions f) {η : ℝ}
    (hη : 0 < η) : ∃ ρ > 0, ∀ s : unitInterval, ∃ z ∈ (continuousCompacts f : Set ClosedDisk),
      ‖(z : ℂ)‖ ≤ 1 - ρ ∧ dist z (boundaryPoint s) < η := by
  choose z hzL hz1 hzd using fun t : unitInterval =>
    exists_interior_point_near hf t (half_pos hη)
  have hcont : Continuous (fun s : unitInterval => boundaryPoint s) := by
    apply LipschitzWith.continuous (K := ⟨2 * Real.pi, by positivity⟩)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact AuxComplement.dist_boundaryPoint_le x y
  let O : unitInterval → Set unitInterval := fun t => {s | dist (z t) (boundaryPoint s) < η}
  have hO : ∀ t, IsOpen (O t) := fun t =>
    isOpen_lt (continuous_const.dist hcont) continuous_const
  have hcover : (univ : Set unitInterval) ⊆ ⋃ t, O t := fun s _ =>
    mem_iUnion.mpr ⟨s, (hzd s).trans (half_lt_self hη)⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover O hO hcover
  have hTne : T.Nonempty := by
    obtain ⟨t, ht, -⟩ := mem_iUnion₂.mp (hT (mem_univ 0))
    exact ⟨t, ht⟩
  refine ⟨T.inf' hTne (fun t => 1 - ‖(z t : ℂ)‖), ?_, fun s => ?_⟩
  · show 0 < _
    rw [Finset.lt_inf'_iff]
    intro t _
    linarith [hz1 t]
  · obtain ⟨t, ht, hs⟩ := mem_iUnion₂.mp (hT (mem_univ s))
    refine ⟨z t, hzL t, ?_, hs⟩
    have := Finset.inf'_le (fun t => 1 - ‖(z t : ℂ)‖) ht
    linarith

/-- Adding boundary points to a compact moves it by little once the larger compact is close to a
coding-excursion lamination. -/
private theorem exists_delta {f : C(unitInterval, ℝ)} (hf : CodingConditions f) {η : ℝ}
    (hη : 0 < η) :
    ∃ δ > 0, ∀ C D : NonemptyCompacts ClosedDisk, (D : Set ClosedDisk) ⊆ C →
      (∀ x ∈ (C : Set ClosedDisk), x ∈ (D : Set ClosedDisk) ∨ ∃ s, x = boundaryPoint s) →
      dist C (continuousCompacts f) < δ → dist D C ≤ η := by
  obtain ⟨ρ, hρ, hz⟩ := exists_uniform_interior hf (half_pos hη)
  set δ := min ρ (η / 2) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδρ : δ < ρ := by
    have := min_le_left ρ (η / 2)
    simp only [hδ]
    linarith
  have hδη : δ ≤ η / 2 := by
    have := min_le_right ρ (η / 2)
    simp only [hδ]
    linarith
  refine ⟨δ, hδ0, fun C D hDC hCD hdist => ?_⟩
  rw [NonemptyCompacts.dist_eq] at hdist ⊢
  have hfin : Metric.hausdorffEDist (C : Set ClosedDisk) (continuousCompacts f) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded C.nonempty
      (continuousCompacts f).nonempty C.isCompact.isBounded
      (continuousCompacts f).isCompact.isBounded
  apply Metric.hausdorffDist_le_of_mem_dist hη.le
  · intro x hx
    exact ⟨x, hDC hx, by rw [dist_self]; exact hη.le⟩
  · intro x hx
    rcases hCD x hx with hxD | ⟨s, rfl⟩
    · exact ⟨_, hxD, by rw [dist_self]; exact hη.le⟩
    obtain ⟨z, hzL, hz1, hzd⟩ := hz s
    obtain ⟨w, hwC, hwz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hzL hdist hfin
    have hw1 : ‖(w : ℂ)‖ < 1 := by
      have h1 := norm_sub_norm_le (w : ℂ) (z : ℂ)
      rw [Subtype.dist_eq, dist_eq_norm] at hwz
      linarith
    rcases hCD w hwC with hwD | ⟨s', rfl⟩
    · refine ⟨w, hwD, ?_⟩
      have := dist_triangle (boundaryPoint s) z w
      rw [dist_comm (boundaryPoint s) z, dist_comm z w] at this
      linarith
    · rw [norm_boundaryPoint] at hw1
      exact absurd hw1 (lt_irrefl 1)

/-- An open neighbourhood of all coding-excursion laminations on which adding boundary points
moves a compact by at most `η`. -/
theorem exists_open {η : ℝ} (hη : 0 < η) :
    ∃ U : Set (NonemptyCompacts ClosedDisk), IsOpen U ∧
      (∀ f, CodingConditions f → continuousCompacts f ∈ U) ∧
      ∀ C D : NonemptyCompacts ClosedDisk, (D : Set ClosedDisk) ⊆ C →
        (∀ x ∈ (C : Set ClosedDisk), x ∈ (D : Set ClosedDisk) ∨ ∃ s, x = boundaryPoint s) →
        C ∈ U → dist D C ≤ η := by
  refine ⟨{C | ∃ f, CodingConditions f ∧ ∃ δ > 0, (∀ C' D' : NonemptyCompacts ClosedDisk,
      (D' : Set ClosedDisk) ⊆ C' →
      (∀ x ∈ (C' : Set ClosedDisk), x ∈ (D' : Set ClosedDisk) ∨ ∃ s, x = boundaryPoint s) →
      dist C' (continuousCompacts f) < δ → dist D' C' ≤ η) ∧
      dist C (continuousCompacts f) < δ}, ?_, ?_, ?_⟩
  · rw [Metric.isOpen_iff]
    rintro C ⟨f, hf, δ, hδ, hP, hC⟩
    refine ⟨δ - dist C (continuousCompacts f), by linarith, fun C' hC' =>
      ⟨f, hf, δ, hδ, hP, ?_⟩⟩
    have := dist_triangle C' C (continuousCompacts f)
    rw [Metric.mem_ball] at hC'
    linarith
  · intro f hf
    obtain ⟨δ, hδ, hP⟩ := exists_delta hf hη
    exact ⟨f, hf, δ, hδ, hP, by rw [dist_self]; exact hδ⟩
  · rintro C D hDC hCD ⟨f, hf, δ, hδ, hP, hC⟩
    exact hP C D hDC hCD hC

/-- A local-minimum test on a ball. -/
private theorem isLocalMin_of_ball {f : C(unitInterval, ℝ)} {s : unitInterval} {r : ℝ}
    (hr : 0 < r) (h : ∀ y : unitInterval, |(y : ℝ) - s| < r → f s ≤ f y) : IsLocalMin f s := by
  filter_upwards [Metric.ball_mem_nhds s hr] with y hy
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hy
  exact h y hy

/-- A chord whose middle stays strictly above its level is approached by chords whose left
endpoints avoid any finite set: the source's non-isolation of chords (eq:isolated). -/
theorem exists_chord_near_avoiding {f : C(unitInterval, ℝ)} (hf : CodingConditions f)
    {s t : unitInterval} (hst : (s, t) ∈ continuousChordRelation f) (hlt : s < t)
    (hne : boundaryPoint s ≠ boundaryPoint t) {ε : ℝ} (hε : 0 < ε)
    {T : Set unitInterval} (hT : T.Finite) :
    ∃ s' t' : unitInterval, (s', t') ∈ continuousChordRelation f ∧ s' ∉ T ∧
      |(s' : ℝ) - s| < ε ∧ |(t' : ℝ) - t| < ε := by
  obtain ⟨hf0, hf1, hpos, hdlm⟩ := hf
  rw [ConditionedDissection.ordered_chord_iff f hlt.le] at hst
  obtain ⟨hfst, hmin⟩ := hst
  have hlt' : (s : ℝ) < t := hlt
  have avoid : ∀ a b : ℝ, a < b → ∃ c, a < c ∧ c < b ∧ c ∉ f '' T := fun a b hab => by
    obtain ⟨c, hc, hcT⟩ := ((Set.Ioo_infinite hab).sdiff (hT.image f)).nonempty
    exact ⟨c, hc.1, hc.2, hcT⟩
  have hs1 : (s : ℝ) < 1 := hlt'.trans_le t.2.2
  have ht0 : (0 : ℝ) < t := lt_of_le_of_lt s.2.1 hlt'
  by_cases hZ : ∃ x : unitInterval, s < x ∧ x < t ∧ f x = f s
  · obtain ⟨x₀, hsx, hxt, hfx⟩ := hZ
    have hx₀ : x₀ ∈ Ioo (0 : unitInterval) 1 :=
      ⟨lt_of_le_of_lt bot_le hsx, lt_of_lt_of_le hxt le_top⟩
    have hxloc : IsLocalMin f x₀ := by
      filter_upwards [Ioo_mem_nhds hsx hxt] with y hy
      rw [hfx]
      exact hmin y (Ioo_subset_Icc_self hy)
    have hdipL : ∀ η > 0, ∃ y : unitInterval, (s : ℝ) - η < y ∧ y < s ∧ f y < f s := by
      intro η hη
      by_contra hc
      push Not at hc
      by_cases hs0 : (s : ℝ) = 0
      · have hsz : s = 0 := Subtype.ext hs0
        have ht1 : (t : ℝ) < 1 := by
          rcases lt_or_eq_of_le t.2.2 with h | h
          · exact h
          · exfalso
            apply hne
            rw [hsz, show t = 1 from Subtype.ext h]
            exact boundaryPoint_zero_eq_one
        have htloc : IsLocalMin f t := Filter.Eventually.of_forall fun y => by
          rw [← hfst, hsz, hf0]
          exact hpos y
        have := hdlm hx₀ ⟨lt_of_le_of_lt bot_le hlt, show (t : ℝ) < 1 from ht1⟩ hxloc htloc
          (by rw [hfx, hfst])
        exact absurd (this ▸ hxt) (lt_irrefl _)
      · have hsloc : IsLocalMin f s := isLocalMin_of_ball (lt_min hη (sub_pos.mpr hlt'))
          fun y hy => by
            rcases lt_or_ge (y : ℝ) s with hys | hys
            · have := (abs_lt.mp hy).1
              exact hc y (by linarith [min_le_left η ((t : ℝ) - s)]) hys
            · refine hmin y ⟨hys, ?_⟩
              have := (abs_lt.mp hy).2
              change (y : ℝ) ≤ t
              linarith [min_le_right η ((t : ℝ) - s)]
        have := hdlm ⟨lt_of_le_of_ne bot_le fun h => hs0 (congrArg Subtype.val h).symm,
          show (s : ℝ) < 1 from hs1⟩ hx₀ hsloc hxloc hfx.symm
        exact absurd (this ▸ hsx) (lt_irrefl _)
    have hdipR : ∀ η > 0, ∃ y : unitInterval, (t : ℝ) < y ∧ (y : ℝ) < t + η ∧ f y < f s := by
      intro η hη
      by_contra hc
      push Not at hc
      by_cases ht1 : (t : ℝ) = 1
      · have htz : t = 1 := Subtype.ext ht1
        have hs0 : (0 : ℝ) < s := by
          rcases lt_or_eq_of_le s.2.1 with h | h
          · exact h
          · exfalso
            apply hne
            rw [htz, show s = 0 from Subtype.ext h.symm]
            exact boundaryPoint_zero_eq_one
        have hsloc : IsLocalMin f s := Filter.Eventually.of_forall fun y => by
          rw [hfst, htz, hf1]
          exact hpos y
        have := hdlm ⟨show (0 : ℝ) < s from hs0, show (s : ℝ) < 1 from hs1⟩ hx₀ hsloc hxloc
          hfx.symm
        exact absurd (this ▸ hsx) (lt_irrefl _)
      · have htloc : IsLocalMin f t := isLocalMin_of_ball (lt_min hη (sub_pos.mpr hlt'))
          fun y hy => by
            rw [← hfst]
            rcases lt_or_ge (t : ℝ) y with hty | hty
            · have := (abs_lt.mp hy).2
              exact hc y hty (by linarith [min_le_left η ((t : ℝ) - s)])
            · refine hmin y ⟨?_, hty⟩
              have := (abs_lt.mp hy).1
              change (s : ℝ) ≤ y
              linarith [min_le_right η ((t : ℝ) - s)]
        have := hdlm hx₀ ⟨show (0 : ℝ) < t from ht0,
          show (t : ℝ) < 1 from lt_of_le_of_ne t.2.2 ht1⟩ hxloc htloc (by rw [hfx, hfst])
        exact absurd (this ▸ hxt) (lt_irrefl _)
    obtain ⟨y, hy1, hy2, hy3⟩ := hdipL ε hε
    obtain ⟨y', hy'1, hy'2, hy'3⟩ := hdipR ε hε
    obtain ⟨h', hh1, hh2, hhT⟩ := avoid (max (f y) (f y')) (f s) (max_lt hy3 hy'3)
    obtain ⟨c, hyc, hcs, hfc, hc⟩ := exists_last_le hy2.le (le_of_max_le_left hh1.le) hh2
    obtain ⟨d, htd, hdy, hfd, hd⟩ := exists_first_le hy'1.le
      (show h' < f t by rw [← hfst]; exact hh2)
      (le_of_max_le_right hh1.le)
    refine ⟨c, d, ?_, fun hcT => hhT ⟨c, hcT, hfc⟩, ?_, ?_⟩
    · rw [ConditionedDissection.ordered_chord_iff f
        ((hcs.le.trans hlt.le).trans htd.le)]
      refine ⟨hfc.trans hfd.symm, fun u hu => ?_⟩
      rw [hfc]
      rcases eq_or_lt_of_le hu.1 with rfl | hcu
      · exact hfc.ge
      rcases le_or_gt u s with hus | hsu
      · exact (hc u hcu hus).le
      rcases le_or_gt u t with hut | htu
      · exact hh2.le.trans (hmin u ⟨hsu.le, hut⟩)
      rcases eq_or_lt_of_le hu.2 with rfl | hud
      · exact hfd.ge
      · exact (hd u htu.le hud).le
    · have h1 : (y : ℝ) ≤ c := hyc
      have h2 : (c : ℝ) < s := hcs
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · have h1 : (t : ℝ) < d := htd
      have h2 : (d : ℝ) ≤ y' := hdy
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · push Not at hZ
    have habove : ∀ x : unitInterval, s < x → x < t → f s < f x := fun x h1 h2 =>
      lt_of_le_of_ne (hmin x ⟨h1.le, h2.le⟩) (hZ x h1 h2).symm
    set δ₀ := min (ε / 2) (((t : ℝ) - s) / 3) with hδ₀
    have hδpos : 0 < δ₀ := lt_min (half_pos hε) (by linarith)
    have hδ1 : δ₀ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ₀ ≤ ((t : ℝ) - s) / 3 := min_le_right _ _
    let w : unitInterval := ⟨(s : ℝ) + δ₀, by constructor <;> linarith [s.2.1, t.2.2]⟩
    let w' : unitInterval := ⟨(t : ℝ) - δ₀, by constructor <;> linarith [s.2.1, t.2.2]⟩
    have hsw : s < w := show (s : ℝ) < s + δ₀ by linarith
    have hww' : w ≤ w' := show (s : ℝ) + δ₀ ≤ t - δ₀ by linarith
    have hw't : w' < t := show (t : ℝ) - δ₀ < t by linarith
    obtain ⟨xm, hxm, hxmin⟩ := (isCompact_Icc (a := w) (b := w')).exists_isMinOn
      ⟨w, le_rfl, hww'⟩ f.continuous.continuousOn
    have hfxm : f s < f xm := habove xm (hsw.trans_le hxm.1) (hxm.2.trans_lt hw't)
    obtain ⟨h', hh1, hh2, hhT⟩ := avoid (f s) (f xm) hfxm
    have hfw : h' < f w := hh2.trans_le (hxmin ⟨le_rfl, hww'⟩)
    obtain ⟨c, hsc, hcw, hfc, hc⟩ := exists_last_le hsw.le hh1.le hfw
    obtain ⟨d, hwd, hdt, hfd, hd⟩ := exists_first_le (hww'.trans hw't.le) hfw
      (show f t ≤ h' by rw [← hfst]; exact hh1.le)
    have hdw' : w' < d := by
      by_contra hle
      push Not at hle
      have : f xm ≤ f d := hxmin ⟨hwd.le, hle⟩
      rw [hfd] at this
      exact absurd (hh2.trans_le this) (lt_irrefl _)
    refine ⟨c, d, ?_, fun hcT => hhT ⟨c, hcT, hfc⟩, ?_, ?_⟩
    · rw [ConditionedDissection.ordered_chord_iff f (hcw.le.trans hwd.le)]
      refine ⟨hfc.trans hfd.symm, fun u hu => ?_⟩
      rw [hfc]
      rcases eq_or_lt_of_le hu.1 with rfl | hcu
      · exact hfc.ge
      rcases le_or_gt u w with huw | hwu
      · exact (hc u hcu huw).le
      rcases eq_or_lt_of_le hu.2 with rfl | hud
      · exact hfd.ge
      · exact (hd u hwu.le hud).le
    · have h1 : (s : ℝ) ≤ c := hsc
      have h2 : (c : ℝ) < s + δ₀ := hcw
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · have h1 : (t : ℝ) - δ₀ < d := hdw'
      have h2 : (d : ℝ) ≤ t := hdt
      exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Interior local minima with distinct values are preserved by positive vertical rescaling. -/
theorem distinctLocalMinima_smul_iff_aux (f : C(unitInterval, ℝ)) {c : ℝ} (hc : 0 < c) :
    DistinctLocalMinima (c • f) ↔ DistinctLocalMinima f := by
  have hmono : Monotone fun x : ℝ => c * x := fun _ _ hxy =>
    mul_le_mul_of_nonneg_left hxy hc.le
  constructor
  · intro hf s t hs ht hms hmt heq
    apply hf hs ht
    · exact hms.comp_mono hmono
    · exact hmt.comp_mono hmono
    · simpa only [ContinuousMap.smul_apply, smul_eq_mul] using
        congrArg (fun x : ℝ => c * x) heq
  · intro hf s t hs ht hms hmt heq
    apply hf hs ht
    · filter_upwards [hms] with x hx
      apply le_of_mul_le_mul_left _ hc
      simpa only [ContinuousMap.smul_apply, smul_eq_mul, Function.comp_apply] using hx
    · filter_upwards [hmt] with x hx
      apply le_of_mul_le_mul_left _ hc
      simpa only [ContinuousMap.smul_apply, smul_eq_mul, Function.comp_apply] using hx
    · apply mul_left_cancel₀ hc.ne'
      simpa only [ContinuousMap.smul_apply, smul_eq_mul] using heq

/-- Distinct interior local minima imply the closed-window condition (C1). -/
theorem distinctIntervalMinima_ofContinuous_aux (f : C(unitInterval, ℝ))
    (hf : DistinctLocalMinima f) : DistinctIntervalMinima (ofContinuous (T := 1) f) := by
  intro s t hst r₁ r₂ hr₁ hv₁ hr₂ hv₂
  let S : Set unitInterval := {u | (u : ℝ) ∈ Set.Icc (s : ℝ) (t : ℝ)}
  have hne : S.Nonempty := ⟨s, le_rfl, hst.le⟩
  have hcomp : IsCompact S := (isClosed_Icc.preimage continuous_subtype_val).isCompact
  obtain ⟨r, hrS, hinf, hmin⟩ :=
    hcomp.exists_sInf_image_eq_and_le hne f.continuous.continuousOn
  have hlocal (q : unitInterval) (hq : q ∈ Set.Ioo s t)
      (hqval : (ofContinuous (T := 1) f) q = cadlagWindowInf (ofContinuous f) s t) :
      IsLocalMin f q := by
    have hqr : f q = f r := hqval.trans hinf
    have hSnhds : S ∈ 𝓝 q := by
      have hopen : IsOpen {u : unitInterval | (u : ℝ) ∈ Set.Ioo (s : ℝ) (t : ℝ)} :=
        isOpen_Ioo.preimage continuous_subtype_val
      apply Filter.mem_of_superset (hopen.mem_nhds hq)
      intro u hu
      exact ⟨hu.1.le, hu.2.le⟩
    apply IsMinOn.isLocalMin (s := S) _ hSnhds
    intro u hu
    rw [hqr]
    exact hmin u hu
  apply hf (show r₁ ∈ Set.Ioo 0 1 from
      ⟨s.2.1.trans_lt hr₁.1, hr₁.2.trans_le t.2.2⟩)
    (show r₂ ∈ Set.Ioo 0 1 from ⟨s.2.1.trans_lt hr₂.1, hr₂.2.trans_le t.2.2⟩)
    (hlocal r₁ hr₁ hv₁) (hlocal r₂ hr₂ hv₂)
  exact hv₁.trans hv₂.symm

end

end BGW.Laminations.LongCycleFactorization.AuxBoundary
