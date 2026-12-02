/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.DecoratedFaces
import BGW.Laminations.ChordCrossing
import BGW.Laminations.CadlagAux
import BGW.Laminations.StableDimensionAuxFaceRecords
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Complementary components of stable chord codings

The geometric component-to-fan identification describes each complementary component by a chord fan.
-/

open Set Filter Topology MeasureTheory TopologicalSpace BGW.Skorokhod
open scoped ENNReal NNReal Topology

namespace BGW.Laminations.StableLaminationDimension

private theorem dist_boundaryPoint_eq (u v : unitInterval) :
    dist (boundaryPoint u) (boundaryPoint v) =
      2 * |Real.sin (Real.pi * ((u : ℝ) - (v : ℝ)))| := by
  let a : ℝ := -2 * Real.pi * (u : ℝ)
  let b : ℝ := -2 * Real.pi * (v : ℝ)
  have hExp (x : unitInterval) : (boundaryPoint x : ℂ) =
      Complex.exp (Complex.I * ((-2 * Real.pi * (x : ℝ) : ℝ) : ℂ)) := by
    dsimp [boundaryPoint]
    push_cast
    ring_nf
  change dist (boundaryPoint u : ℂ) (boundaryPoint v : ℂ) = _
  rw [hExp, hExp, dist_eq_norm]
  change ‖Complex.exp (Complex.I * (a : ℂ)) -
    Complex.exp (Complex.I * (b : ℂ))‖ = _
  have hfactor :
      Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
        Complex.exp (Complex.I * (b : ℂ)) *
          (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfactor, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
  have h : (a - b) / 2 = -(Real.pi * ((u : ℝ) - (v : ℝ))) := by dsimp [a, b]; ring
  rw [h, Real.sin_neg, abs_neg]

/-- Oriented determinant measuring the side of the chord line containing a point. -/
public noncomputable def chordSide (p : unitInterval × unitInterval) (z : ℂ) : ℝ :=
  let a : ℂ := boundaryPoint p.1
  let b : ℂ := boundaryPoint p.2
  (b.re - a.re) * (z.im - a.im) - (b.im - a.im) * (z.re - a.re)

/-- The oriented side varies continuously with the point. -/
public theorem continuous_chordSide (p : unitInterval × unitInterval) :
    Continuous (chordSide p) := by
  unfold chordSide
  fun_prop

/-- The oriented side is affine along each line. -/
public theorem chordSide_lineMap (p : unitInterval × unitInterval) (z w : ℂ) (t : ℝ) :
    chordSide p (AffineMap.lineMap z w t) =
      (1 - t) * chordSide p z + t * chordSide p w := by
  simp only [chordSide, AffineMap.lineMap_apply_module, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private theorem normSq_lineMap_boundary (a b : unitInterval) (t : ℝ) :
    Complex.normSq (AffineMap.lineMap (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) t) =
      1 - t * (1 - t) * Complex.normSq ((boundaryPoint b : ℂ) - (boundaryPoint a : ℂ)) := by
  have ha : Complex.normSq (boundaryPoint a : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, BrownianAux.norm_boundaryPoint, one_pow]
  have hb : Complex.normSq (boundaryPoint b : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, BrownianAux.norm_boundaryPoint, one_pow]
  have hcalc :
      Complex.normSq (AffineMap.lineMap (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) t) =
        (1 - t) * Complex.normSq (boundaryPoint a : ℂ) +
          t * Complex.normSq (boundaryPoint b : ℂ) -
            t * (1 - t) * Complex.normSq ((boundaryPoint b : ℂ) - (boundaryPoint a : ℂ)) := by
    simp only [Complex.normSq_apply, AffineMap.lineMap_apply_module, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.sub_re, Complex.sub_im]
    ring
  rw [hcalc, ha, hb]
  ring

/-- Inside the disk, the zero set of a nondegenerate chord's side is the chord itself. -/
public theorem chordSide_eq_zero_iff {p : unitInterval × unitInterval}
    (hp : boundaryPoint p.1 ≠ boundaryPoint p.2) (z : ClosedDisk) :
    chordSide p z = 0 ↔ z ∈ chord p.1 p.2 := by
  let a : ℂ := boundaryPoint p.1
  let b : ℂ := boundaryPoint p.2
  have hab : a ≠ b := fun h => hp (Subtype.ext h)
  constructor
  · intro hz
    change (b.re - a.re) * ((z : ℂ).im - a.im) -
      (b.im - a.im) * ((z : ℂ).re - a.re) = 0 at hz
    have hline : ∃ t : ℝ, AffineMap.lineMap a b t = (z : ℂ) := by
      by_cases hR : b.re = a.re
      · have hI : b.im - a.im ≠ 0 := sub_ne_zero.mpr fun h => hab (Complex.ext hR h).symm
        have hZ : (z : ℂ).re = a.re := by
          rw [hR, sub_self, zero_mul, zero_sub, neg_eq_zero] at hz
          exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hI)
        refine ⟨((z : ℂ).im - a.im) / (b.im - a.im), ?_⟩
        apply Complex.ext <;> simp only [AffineMap.lineMap_apply_module, Complex.add_re,
          Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
        · rw [hR, hZ]
          ring
        · field_simp
          ring
      · refine ⟨((z : ℂ).re - a.re) / (b.re - a.re), ?_⟩
        have hR' := sub_ne_zero.mpr hR
        apply Complex.ext <;> simp only [AffineMap.lineMap_apply_module, Complex.add_re,
          Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
        · field_simp
          ring
        · field_simp
          linear_combination -hz
    obtain ⟨t, ht⟩ := hline
    have hn : Complex.normSq (b - a) > 0 :=
      Complex.normSq_pos.mpr (sub_ne_zero.mpr hab.symm)
    have hzn : ‖(z : ℂ)‖ ≤ 1 := by
      have h := z.2
      change dist (z : ℂ) 0 ≤ 1 at h
      rwa [dist_zero_right] at h
    have hsq : Complex.normSq (z : ℂ) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (z : ℂ)]
    have hrel := normSq_lineMap_boundary p.1 p.2 t
    change Complex.normSq (AffineMap.lineMap a b t) = 1 - t * (1 - t) * _ at hrel
    rw [ht] at hrel
    have hnn : 0 ≤ t * (1 - t) := nonneg_of_mul_nonneg_left (by linarith) hn
    change (z : ℂ) ∈ segment ℝ a b
    rw [segment_eq_image_lineMap]
    refine ⟨t, ⟨?_, ?_⟩, ht⟩
    · exact le_of_not_gt fun h => (mul_neg_of_neg_of_pos h (by linarith)).not_ge hnn
    · exact le_of_not_gt fun h => (mul_neg_of_pos_of_neg (by linarith) (by linarith)).not_ge hnn
  · intro hz
    change (z : ℂ) ∈ segment ℝ a b at hz
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, _, ht⟩ := hz
    rw [← ht, chordSide_lineMap]
    have ha : chordSide p a = 0 := by simp [a, chordSide]
    have hb : chordSide p b = 0 := by dsimp [b, chordSide]; ring
    simp [ha, hb]

public theorem chord_mem_openChord_of_norm_lt {p : unitInterval × unitInterval}
    {z : ClosedDisk} (hz : z ∈ chord p.1 p.2) (hn : ‖(z : ℂ)‖ < 1) :
    z ∈ openChord p.1 p.2 := by
  change (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) at hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t, ht, he⟩ := hz
  change (z : ℂ) ∈ openSegment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ)
  rw [openSegment_eq_image_lineMap]
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, he⟩
  · intro h
    rw [← h, AffineMap.lineMap_apply_zero] at he
    rw [← he, BrownianAux.norm_boundaryPoint] at hn
    exact (lt_irrefl _) hn
  · intro h
    rw [h, AffineMap.lineMap_apply_one] at he
    rw [← he, BrownianAux.norm_boundaryPoint] at hn
    exact (lt_irrefl _) hn

public theorem norm_lt_of_mem_openChord {p : unitInterval × unitInterval}
    (hp : boundaryPoint p.1 ≠ boundaryPoint p.2) {z : ClosedDisk}
    (hz : z ∈ openChord p.1 p.2) : ‖(z : ℂ)‖ < 1 := by
  obtain ⟨u, v, hu, hv, huv, h⟩ := hz
  rw [← h]
  exact norm_combo_lt_of_ne (BrownianAux.norm_boundaryPoint _).le
    (BrownianAux.norm_boundaryPoint _).le (fun he => hp (Subtype.ext he)) hu hv huv

private theorem component_sameSide_of_subset {R : Set (unitInterval × unitInterval)}
    {z w : ClosedDisk} (hz : z ∈ (codedSet R)ᶜ)
    (hw : w ∈ connectedComponentIn (codedSet R)ᶜ z)
    {p : unitInterval × unitInterval} (hp : chord p.1 p.2 ⊆ codedSet R)
    (hne : boundaryPoint p.1 ≠ boundaryPoint p.2) :
    0 < chordSide p z * chordSide p w := by
  let U := connectedComponentIn (codedSet R)ᶜ z
  let F : ClosedDisk → ℝ := fun x => chordSide p x
  have hF : Continuous F := (continuous_chordSide p).comp continuous_subtype_val
  have hzU : z ∈ U := mem_connectedComponentIn hz
  have hzero : (0 : ℝ) ∉ F '' U := by
    rintro ⟨x, hx, he⟩
    exact connectedComponentIn_subset _ _ hx
      (hp ((chordSide_eq_zero_iff hne x).mp he))
  have hpre : IsPreconnected U := isPreconnected_connectedComponentIn
  have hI : (F '' U).OrdConnected := (hpre.image F hF.continuousOn).ordConnected
  have hzF : F z ∈ F '' U := mem_image_of_mem _ hzU
  have hwF : F w ∈ F '' U := mem_image_of_mem _ hw
  change 0 < F z * F w
  rcases lt_or_ge (F z) 0 with hz' | hz'
  · have hw' : F w < 0 := by
      by_contra! h
      exact hzero (hI.out hzF hwF ⟨hz'.le, h⟩)
    exact mul_pos_of_neg_of_neg hz' hw'
  · have hz'' : 0 < F z := lt_of_le_of_ne hz' fun h => hzero (h ▸ hzF)
    have hw' : 0 < F w := by
      by_contra! h
      exact hzero (hI.out hwF hzF ⟨h, hz'⟩)
    exact mul_pos hz'' hw'

private theorem component_sameSide {R : Set (unitInterval × unitInterval)}
    {z w : ClosedDisk} (hz : z ∈ (codedSet R)ᶜ)
    (hw : w ∈ connectedComponentIn (codedSet R)ᶜ z)
    {p : unitInterval × unitInterval} (hp : p ∈ R)
    (hne : boundaryPoint p.1 ≠ boundaryPoint p.2) :
    0 < chordSide p z * chordSide p w :=
  component_sameSide_of_subset hz hw
    (fun _ hx => Or.inr (mem_iUnion₂.mpr ⟨p, hp, hx⟩)) hne

/-- A contained chord gives a closed half-plane containing the closure of a component. -/
public theorem mul_chordSide_nonneg_of_mem_closure_component
    {R : Set (unitInterval × unitInterval)} {z w : ClosedDisk} (hz : z ∈ (codedSet R)ᶜ)
    (hw : w ∈ closure (connectedComponentIn (codedSet R)ᶜ z))
    {p : unitInterval × unitInterval} (hp : chord p.1 p.2 ⊆ codedSet R)
    (hne : boundaryPoint p.1 ≠ boundaryPoint p.2) :
    0 ≤ chordSide p z * chordSide p w :=
  closure_minimal (fun _ hx => (component_sameSide_of_subset hz hx hp hne).le)
    (isClosed_le continuous_const
      (continuous_const.mul ((continuous_chordSide p).comp continuous_subtype_val))) hw

private theorem disk_norm_le (z : ClosedDisk) : ‖(z : ℂ)‖ ≤ 1 := by
  have h := z.2
  change dist (z : ℂ) 0 ≤ 1 at h
  rwa [dist_zero_right] at h

private theorem norm_eq_one_iff (z : ClosedDisk) :
    ‖(z : ℂ)‖ = 1 ↔ z ∈ range boundaryPoint := by
  constructor
  · intro hz
    let a := Complex.arg (z : ℂ)
    have harg : Complex.exp ((a : ℂ) * Complex.I) = z := by
      simpa [a, hz] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    have ha₁ : a ≤ Real.pi := Complex.arg_le_pi _
    have ha₀ : -Real.pi < a := Complex.neg_pi_lt_arg _
    let b := if a ≤ 0 then a else a - 2 * Real.pi
    have hb : -2 * Real.pi ≤ b ∧ b ≤ 0 := by
      dsimp [b]
      split <;> constructor <;> linarith [Real.pi_pos]
    have hd : 0 < 2 * Real.pi := by positivity
    let u : unitInterval := ⟨-b / (2 * Real.pi), div_nonneg (by linarith) hd.le,
      (div_le_one hd).mpr (by linarith)⟩
    refine ⟨u, Subtype.ext ?_⟩
    change Complex.exp (-2 * Real.pi * Complex.I * (u : ℝ)) = _
    have hu : (-2 * Real.pi * (u : ℝ) : ℝ) = b := by
      change -2 * Real.pi * (-b / (2 * Real.pi)) = b
      field_simp
    have hcast : -2 * (Real.pi : ℂ) * Complex.I * (u : ℝ) = (b : ℂ) * Complex.I := by
      rw [← hu]
      push_cast
      ring
    rw [hcast]
    by_cases h : a ≤ 0
    · simpa [b, h] using harg
    · rw [show b = a - 2 * Real.pi by simp [b, h]]
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      exact harg
  · rintro ⟨u, rfl⟩
    exact BrownianAux.norm_boundaryPoint u

private noncomputable def diskLineMap (z w : ClosedDisk) (t : unitInterval) : ClosedDisk :=
  ⟨AffineMap.lineMap (z : ℂ) (w : ℂ) (t : ℝ),
    (convex_closedBall (0 : ℂ) 1).segment_subset z.2 w.2
      (lineMap_mem_segment ℝ (z : ℂ) (w : ℂ) t.2)⟩

private theorem continuous_diskLineMap (z w : ClosedDisk) : Continuous (diskLineMap z w) :=
  (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _

private theorem norm_diskLineMap_lt (z w : ClosedDisk) (hz : ‖(z : ℂ)‖ < 1)
    {t : unitInterval} (ht : t < 1) : ‖(diskLineMap z w t : ℂ)‖ < 1 := by
  change ‖AffineMap.lineMap (z : ℂ) (w : ℂ) (t : ℝ)‖ < 1
  rw [AffineMap.lineMap_apply_module]
  have ht' : (t : ℝ) < 1 := ht
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg t.2.1, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
  nlinarith [mul_lt_mul_of_pos_left hz (sub_pos.mpr ht'),
    mul_le_mul_of_nonneg_left (disk_norm_le w) t.2.1]

/-- The closure of a disk-complement component consists of precisely the points on its
closed side of every nondegenerate coded chord. -/
private theorem mem_closure_component_iff {R : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ R)
    {z : ClosedDisk} (hz : z ∈ (codedSet R)ᶜ) (w : ClosedDisk) :
    w ∈ closure (connectedComponentIn (codedSet R)ᶜ z) ↔
      ∀ p ∈ R, boundaryPoint p.1 ≠ boundaryPoint p.2 →
        0 ≤ chordSide p z * chordSide p w := by
  let U := connectedComponentIn (codedSet R)ᶜ z
  constructor
  · intro hw p hp hpne
    have hclosed : IsClosed {x : ClosedDisk | 0 ≤ chordSide p z * chordSide p x} :=
      isClosed_le continuous_const
        (continuous_const.mul ((continuous_chordSide p).comp continuous_subtype_val))
    exact closure_minimal (fun x hx => (component_sameSide hz hx hp hpne).le) hclosed hw
  · intro hw
    have hcircle (u : unitInterval) : boundaryPoint u ∈ codedSet R :=
      Or.inr (mem_iUnion.2 ⟨(u, u), mem_iUnion.2 ⟨hdiag u, left_mem_segment ℝ _ _⟩⟩)
    have hzn : ‖(z : ℂ)‖ < 1 := lt_of_le_of_ne (disk_norm_le z) fun h => by
      obtain ⟨s, rfl⟩ := (norm_eq_one_iff z).mp h
      exact hz (hcircle s)
    let V : Set unitInterval := Ico 0 1
    let F := diskLineMap z w
    have hF0 : F 0 = z := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
    have hF1 : F 1 = w := Subtype.ext (AffineMap.lineMap_apply_one _ _)
    have hV : F '' V ⊆ (codedSet R)ᶜ := by
      rintro x ⟨t, ht, rfl⟩ hx
      have hnorm := norm_diskLineMap_lt z w hzn ht.2
      rcases hx with hx | hx
      · change (F t : ℂ) ∈ segment ℝ (boundaryPoint 0 : ℂ) (boundaryPoint 0 : ℂ) at hx
        rw [segment_same, mem_singleton_iff] at hx
        exact hnorm.ne (hx.symm ▸ BrownianAux.norm_boundaryPoint 0)
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      obtain ⟨hpR, hxC⟩ := mem_iUnion.mp hp
      by_cases hne : boundaryPoint p.1 = boundaryPoint p.2
      · change (F t : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ)
          at hxC
        rw [hne, segment_same, mem_singleton_iff] at hxC
        exact hnorm.ne (hxC.symm ▸ BrownianAux.norm_boundaryPoint p.2)
      have hx0 := (chordSide_eq_zero_iff hne (F t)).mpr hxC
      have hz0 : chordSide p z ≠ 0 := fun he =>
        hz (Or.inr (mem_iUnion.2 ⟨p, mem_iUnion.2
          ⟨hpR, (chordSide_eq_zero_iff hne z).mp he⟩⟩))
      have hpos : 0 < (1 - (t : ℝ)) * (chordSide p z * chordSide p z) :=
        mul_pos (sub_pos.mpr ht.2) (mul_self_pos.mpr hz0)
      have hnonneg : 0 ≤ (t : ℝ) * (chordSide p z * chordSide p w) :=
        mul_nonneg t.2.1 (hw p hpR hne)
      have he : chordSide p z * chordSide p (F t) =
          (1 - (t : ℝ)) * (chordSide p z * chordSide p z) +
            (t : ℝ) * (chordSide p z * chordSide p w) := by
        change chordSide p z * chordSide p (AffineMap.lineMap (z : ℂ) (w : ℂ) (t : ℝ)) = _
        rw [chordSide_lineMap]
        ring
      rw [hx0, mul_zero] at he
      linarith
    have hpre : IsPreconnected (F '' V) :=
      isPreconnected_Ico.image _ (continuous_diskLineMap z w).continuousOn
    have hU : F '' V ⊆ U := hpre.subset_connectedComponentIn
      ⟨0, ⟨le_rfl, zero_lt_one⟩, hF0⟩ hV
    have h1 : (1 : unitInterval) ∈ closure V := by
      rw [show V = Ico 0 1 from rfl, closure_Ico zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩
    have h : F 1 ∈ closure (F '' V) :=
      mem_closure_image (continuous_diskLineMap z w).continuousAt h1
    rw [hF1] at h
    exact closure_mono hU h

/-- Any circle point in a chord is one of its two endpoints. -/
public theorem boundary_endpoints_of_mem_chord {a b c : unitInterval}
    (hc : boundaryPoint c ∈ chord a b) : boundaryPoint c = boundaryPoint a ∨
      boundaryPoint c = boundaryPoint b :=
  (BrownianAux.endpoint_mem_segment_of_norm_one (BrownianAux.norm_boundaryPoint a)
    (BrownianAux.norm_boundaryPoint b) (BrownianAux.norm_boundaryPoint c) hc).imp
    Subtype.ext Subtype.ext

private theorem chord_eq_of_endpoint_mem {p q : unitInterval × unitInterval}
    (hp : boundaryPoint p.1 ≠ boundaryPoint p.2)
    (ha : boundaryPoint p.1 ∈ chord q.1 q.2) (hb : boundaryPoint p.2 ∈ chord q.1 q.2) :
    chord p.1 p.2 = chord q.1 q.2 := by
  rcases boundary_endpoints_of_mem_chord ha with ha' | ha' <;>
    rcases boundary_endpoints_of_mem_chord hb with hb' | hb'
  · exact (hp (ha'.trans hb'.symm)).elim
  · simp only [chord, ha', hb']
  · rw [BrownianAux.chord_comm q.1 q.2]
    simp only [chord, ha', hb']
  · exact (hp (ha'.trans hb'.symm)).elim

/-- The endpoints of a compatible chord lie in a common closed half-plane. -/
public theorem nonCrossingPair_iff_chordSide {p q : unitInterval × unitInterval}
    (hq : boundaryPoint q.1 ≠ boundaryPoint q.2) :
    NonCrossingPair p q ↔
      0 ≤ chordSide q (boundaryPoint p.1) * chordSide q (boundaryPoint p.2) := by
  let a := boundaryPoint p.1
  let b := boundaryPoint p.2
  let x := chordSide q a
  let y := chordSide q b
  change NonCrossingPair p q ↔ 0 ≤ x * y
  constructor
  · intro hn
    by_contra! h
    have hp : a ≠ b := by
      intro he
      have he' : x = y := congrArg (fun u : ClosedDisk => chordSide q u) he
      rw [he'] at h
      exact h.not_ge (mul_self_nonneg y)
    rcases hn with hn | hn
    · have ha : a ∈ chord q.1 q.2 := hn ▸ left_mem_segment ℝ _ _
      have hx := (chordSide_eq_zero_iff hq a).mpr ha
      rw [show x = 0 from hx, zero_mul] at h
      exact (lt_irrefl _) h
    let F := diskLineMap a b
    let G (t : unitInterval) := chordSide q (F t)
    have hG : Continuous G := (continuous_chordSide q).comp
      (continuous_subtype_val.comp (continuous_diskLineMap a b))
    have h0 : G 0 = x := by
      change chordSide q (AffineMap.lineMap (a : ℂ) (b : ℂ) 0) = x
      rw [AffineMap.lineMap_apply_zero]
    have h1 : G 1 = y := by
      change chordSide q (AffineMap.lineMap (a : ℂ) (b : ℂ) 1) = y
      rw [AffineMap.lineMap_apply_one]
    have hx : x ∈ range G := ⟨0, h0⟩
    have hy : y ∈ range G := ⟨1, h1⟩
    have ho : (range G).OrdConnected := (isPreconnected_range hG).ordConnected
    have hz : (0 : ℝ) ∈ range G := by
      rcases mul_neg_iff.mp h with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
      · exact ho.out hy hx ⟨hy'.le, hx'.le⟩
      · exact ho.out hx hy ⟨hx'.le, hy'.le⟩
    obtain ⟨t, ht⟩ := hz
    have ht₀ : (0 : unitInterval) < t := lt_of_le_of_ne bot_le fun he => by
      rw [← he, h0] at ht
      rw [ht, zero_mul] at h
      exact (lt_irrefl _) h
    have ht₁ : t < 1 := lt_of_le_of_ne le_top fun he => by
      rw [he, h1] at ht
      rw [ht, mul_zero] at h
      exact (lt_irrefl _) h
    have hp' : F t ∈ openChord p.1 p.2 := by
      change AffineMap.lineMap (a : ℂ) (b : ℂ) (t : ℝ) ∈ openSegment ℝ (a : ℂ) (b : ℂ)
      rw [openSegment_eq_image_lineMap]
      exact ⟨(t : ℝ), ⟨ht₀, ht₁⟩, rfl⟩
    have hq' := chord_mem_openChord_of_norm_lt
      ((chordSide_eq_zero_iff hq (F t)).mp ht) (norm_lt_of_mem_openChord hp hp')
    exact Set.disjoint_left.mp hn hp' hq'
  · intro h
    by_cases hp : a = b
    · exact BrownianAux.nonCrossingPair_of_boundaryPoint_eq hp q
    · by_cases hd : Disjoint (openChord p.1 p.2) (openChord q.1 q.2)
      · exact Or.inr hd
      obtain ⟨z, hpz, hqz⟩ := Set.not_disjoint_iff.mp hd
      have hz : chordSide q z = 0 := (chordSide_eq_zero_iff hq z).mpr
        (openSegment_subset_segment ℝ _ _ hqz)
      change (z : ℂ) ∈ openSegment ℝ (a : ℂ) (b : ℂ) at hpz
      rw [openSegment_eq_image_lineMap] at hpz
      obtain ⟨t, ht, he⟩ := hpz
      rw [← he, chordSide_lineMap] at hz
      change (1 - t) * x + t * y = 0 at hz
      have htx : 0 < 1 - t := sub_pos.mpr ht.2
      have hx : x = 0 := by
        rcases lt_trichotomy x 0 with hx | hx | hx
        · have hy := nonpos_of_mul_nonneg_right h hx
          linarith [mul_neg_of_pos_of_neg htx hx, mul_nonpos_of_nonneg_of_nonpos ht.1.le hy]
        · exact hx
        · have hy := nonneg_of_mul_nonneg_right h hx
          linarith [mul_pos htx hx, mul_nonneg ht.1.le hy]
      have hy : y = 0 := by
        rw [hx, mul_zero, zero_add] at hz
        exact (mul_eq_zero.mp hz).resolve_left ht.1.ne'
      exact Or.inl (chord_eq_of_endpoint_mem hp
        ((chordSide_eq_zero_iff hq a).mp hx) ((chordSide_eq_zero_iff hq b).mp hy))

private theorem chordSide_endpoint_mul {p q : unitInterval × unitInterval} {x : ClosedDisk}
    (ht : x ∈ openChord p.1 p.2)
    (hpair : 0 ≤ chordSide q (boundaryPoint p.1) * chordSide q (boundaryPoint p.2))
    {k : ℝ} (hk : 0 ≤ k * chordSide q x) :
    0 ≤ k * chordSide q (boundaryPoint p.1) ∧ 0 ≤ k * chordSide q (boundaryPoint p.2) := by
  change (x : ℂ) ∈ openSegment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) at ht
  rw [openSegment_eq_image_lineMap] at ht
  obtain ⟨t, ht, htx⟩ := ht
  rw [← htx, chordSide_lineMap] at hk
  let A := chordSide q (boundaryPoint p.1)
  let B := chordSide q (boundaryPoint p.2)
  change 0 ≤ A * B at hpair
  change 0 ≤ k * ((1 - t) * A + t * B) at hk
  have ht' : 0 < 1 - t := sub_pos.mpr ht.2
  have hAB : 0 ≤ (k * A) * (k * B) := by
    nlinarith only [mul_nonneg (mul_self_nonneg k) hpair]
  have hh : 0 ≤ (1 - t) * (k * A) + t * (k * B) := by linarith only [hk]
  constructor <;> by_contra! h
  · have hB := nonpos_of_mul_nonneg_right hAB h
    linarith only [hh, mul_neg_of_pos_of_neg ht' h, mul_nonpos_of_nonneg_of_nonpos ht.1.le hB]
  · have hA := nonpos_of_mul_nonneg_left hAB h
    linarith only [hh, mul_neg_of_pos_of_neg ht.1 h, mul_nonpos_of_nonneg_of_nonpos ht'.le hA]

private theorem sameSide_trans {a b c : ℝ}
    (hab : 0 ≤ a * b) (hbc : 0 ≤ b * c) (hb : b ≠ 0) : 0 ≤ a * c := by
  rcases lt_or_gt_of_ne hb with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (nonpos_of_mul_nonneg_left hab h)
      (nonpos_of_mul_nonneg_right hbc h)
  · exact mul_nonneg (nonneg_of_mul_nonneg_left hab h) (nonneg_of_mul_nonneg_right hbc h)

public theorem closedComponent_pair_compatible {R : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ R) {z : ClosedDisk}
    (hz : z ∈ (codedSet R)ᶜ) {a b : unitInterval}
    (ha : boundaryPoint a ∈ closure (connectedComponentIn (codedSet R)ᶜ z))
    (hb : boundaryPoint b ∈ closure (connectedComponentIn (codedSet R)ᶜ z)) :
    ∀ q ∈ R, NonCrossingPair (a, b) q := by
  intro q hq
  by_cases hne : boundaryPoint q.1 = boundaryPoint q.2
  · exact NonCrossingPair.symm (BrownianAux.nonCrossingPair_of_boundaryPoint_eq hne (a, b))
  apply (nonCrossingPair_iff_chordSide hne).mpr
  have hA := (mem_closure_component_iff hdiag hz _).mp ha q hq hne
  have hB := (mem_closure_component_iff hdiag hz _).mp hb q hq hne
  have hZ := component_sameSide hz (mem_connectedComponentIn hz) hq hne
  nlinarith [mul_nonneg hA hB]

private theorem diskComponent_interior {R : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ R) (hclosed : IsClosed (codedSet R))
    {z w : ClosedDisk} (hw : w ∈ connectedComponentIn (codedSet R)ᶜ z) :
    (w : ℂ) ∈ interior ((Subtype.val : ClosedDisk → ℂ) ''
      closure (connectedComponentIn (codedSet R)ᶜ z)) := by
  let : LocallyPathConnectedSpace ClosedDisk :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have hU : IsOpen (connectedComponentIn (codedSet R)ᶜ z) :=
    hclosed.isOpen_compl.connectedComponentIn
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU w hw
  have hn : ‖(w : ℂ)‖ < 1 := lt_of_le_of_ne (disk_norm_le w) fun he => by
    obtain ⟨t, rfl⟩ := (norm_eq_one_iff w).mp he
    exact connectedComponentIn_subset _ _ hw
      (Or.inr (mem_iUnion.2 ⟨(t, t), mem_iUnion.2 ⟨hdiag t, left_mem_segment ℝ _ _⟩⟩))
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨min ε (1 - ‖(w : ℂ)‖), lt_min hε (sub_pos.mpr hn), ?_⟩)
  intro x hx
  have hdist : dist x (w : ℂ) < 1 - ‖(w : ℂ)‖ :=
    (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)
  have hxD : x ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall]
    linarith [dist_triangle x (w : ℂ) 0, dist_zero_right (w : ℂ)]
  let v : ClosedDisk := ⟨x, hxD⟩
  have hv : v ∈ Metric.ball w ε := (Metric.mem_ball.mp hx).trans_le (min_le_left _ _)
  exact ⟨v, subset_closure (hεU hv), rfl⟩

public theorem closure_component_segment {R : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ R) {z a b w : ClosedDisk}
    (hz : z ∈ (codedSet R)ᶜ)
    (ha : a ∈ closure (connectedComponentIn (codedSet R)ᶜ z))
    (hb : b ∈ closure (connectedComponentIn (codedSet R)ᶜ z))
    (hw : (w : ℂ) ∈ segment ℝ (a : ℂ) (b : ℂ)) :
    w ∈ closure (connectedComponentIn (codedSet R)ᶜ z) := by
  apply (mem_closure_component_iff hdiag hz _).mpr
  rw [segment_eq_image_lineMap] at hw
  obtain ⟨t, ht, htw⟩ := hw
  intro p hp hpne
  rw [← htw]
  rw [chordSide_lineMap, mul_add]
  have hA := (mem_closure_component_iff hdiag hz _).mp ha p hp hpne
  have hB := (mem_closure_component_iff hdiag hz _).mp hb p hp hpne
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hA, mul_nonneg ht.1 hB]

public theorem mem_component_of_mem_closure {R : Set (unitInterval × unitInterval)}
    (hclosed : IsClosed (codedSet R)) {z w : ClosedDisk}
    (hw : w ∈ closure (connectedComponentIn (codedSet R)ᶜ z))
    (hwR : w ∈ (codedSet R)ᶜ) : w ∈ connectedComponentIn (codedSet R)ᶜ z := by
  let : LocallyPathConnectedSpace ClosedDisk :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let V := connectedComponentIn (codedSet R)ᶜ w
  have hV : IsOpen V := hclosed.isOpen_compl.connectedComponentIn
  obtain ⟨x, hxV, hxU⟩ := mem_closure_iff.mp hw V hV (mem_connectedComponentIn hwR)
  change x ∈ connectedComponentIn (codedSet R)ᶜ w at hxV
  rw [connectedComponentIn_eq hxU, ← connectedComponentIn_eq hxV]
  exact mem_connectedComponentIn hwR

private theorem geomComponent_hull_data {R : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ R) (hclosed : IsClosed (codedSet R))
    (hNC : NonCrossingFamily R) {z : ClosedDisk} (hz : z ∈ (codedSet R)ᶜ) :
    let U := connectedComponentIn (codedSet R)ᶜ z
    let K := (Subtype.val : ClosedDisk → ℂ) '' closure U
    let S := {a : unitInterval | boundaryPoint a ∈ closure U}
    IsClosed K ∧ Convex ℝ K ∧ closure (convexHull ℝ (K.extremePoints ℝ)) = K ∧
      K.extremePoints ℝ ⊆ (fun t : unitInterval => (boundaryPoint t : ℂ)) '' S := by
  let U := connectedComponentIn (codedSet R)ᶜ z
  let K := (Subtype.val : ClosedDisk → ℂ) '' closure U
  let S := {a : unitInterval | boundaryPoint a ∈ closure U}
  have hK : IsCompact K := by
    let : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isClosed_closure.isCompact.image continuous_subtype_val
  have hconv : Convex ℝ K := by
    apply convex_iff_segment_subset.mpr
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ hw
    rw [segment_eq_image_lineMap] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    exact ⟨diskLineMap a b ⟨t, ht⟩, closure_component_segment hdiag hz ha hb
      (lineMap_mem_segment ℝ _ _ ht), rfl⟩
  have hExt : K.extremePoints ℝ ⊆ (fun t : unitInterval => (boundaryPoint t : ℂ)) '' S := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := hx.1
    by_cases hnorm : ‖(w : ℂ)‖ = 1
    · obtain ⟨a, rfl⟩ := (norm_eq_one_iff w).mp hnorm
      exact ⟨a, hw, rfl⟩
    exfalso
    have hlt := (disk_norm_le w).lt_of_ne hnorm
    by_cases hwR : w ∈ codedSet R
    · have hpt : ∃ p ∈ R, w ∈ chord p.1 p.2 := by
        rcases hwR with h | h
        · exact ⟨(0, 0), hdiag 0, h⟩
        · obtain ⟨p, hp⟩ := mem_iUnion.mp h
          obtain ⟨hpR, hpw⟩ := mem_iUnion.mp hp
          exact ⟨p, hpR, hpw⟩
      obtain ⟨p, hp, hpw⟩ := hpt
      have hpw' := chord_mem_openChord_of_norm_lt hpw hlt
      have hend (v : unitInterval) (hv : v = p.1 ∨ v = p.2) :
          boundaryPoint v ∈ closure U := by
        apply (mem_closure_component_iff hdiag hz _).mpr
        intro q hq hqne
        have hw' := (mem_closure_component_iff hdiag hz _).mp hw q hq hqne
        rcases hNC p hp q hq with he | hd
        · have hv' : boundaryPoint v ∈ chord p.1 p.2 := by
            rcases hv with rfl | rfl
            · exact left_mem_segment ℝ _ _
            · exact right_mem_segment ℝ _ _
          have hvq : boundaryPoint v ∈ chord q.1 q.2 := he ▸ hv'
          rw [(chordSide_eq_zero_iff hqne (boundaryPoint v)).mpr hvq, mul_zero]
        · have hab := (nonCrossingPair_iff_chordSide hqne).mp (Or.inr hd)
          have hends := chordSide_endpoint_mul (p := p) hpw' hab hw'
          rcases hv with rfl | rfl
          · exact hends.1
          · exact hends.2
      have hp1 : (boundaryPoint p.1 : ℂ) ∈ K := ⟨_, hend _ (Or.inl rfl), rfl⟩
      have hp2 : (boundaryPoint p.2 : ℂ) ∈ K := ⟨_, hend _ (Or.inr rfl), rfl⟩
      have he := (mem_extremePoints.mp hx).2 _ hp1 _ hp2 hpw'
      rw [← he.1, BrownianAux.norm_boundaryPoint] at hlt
      exact (lt_irrefl _) hlt
    · exact Set.disjoint_left.mp (disjoint_interior_extremePoints K)
        (diskComponent_interior hdiag hclosed (mem_component_of_mem_closure hclosed hw hwR)) hx
  exact ⟨hK.isClosed, hconv, closure_convexHull_extremePoints hK hconv, hExt⟩

/-- The closure of a complementary component is the closed convex hull of its circle points. -/
public theorem geomComponent_closure_eq_convexHull {R : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ R) (hclosed : IsClosed (codedSet R))
    (hNC : NonCrossingFamily R) {z : ClosedDisk} (hz : z ∈ (codedSet R)ᶜ) :
    let K := (Subtype.val : ClosedDisk → ℂ) '' closure (connectedComponentIn (codedSet R)ᶜ z)
    closure (convexHull ℝ (K ∩ Metric.sphere (0 : ℂ) 1)) = K := by
  intro K
  obtain ⟨hK, hconv, hHull, hExt⟩ := geomComponent_hull_data hdiag hclosed hNC hz
  change closure (convexHull ℝ (K.extremePoints ℝ)) = K at hHull
  apply Subset.antisymm
  · exact closure_minimal (convexHull_min inter_subset_left hconv) hK
  · have hsub : K.extremePoints ℝ ⊆ K ∩ Metric.sphere (0 : ℂ) 1 := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := hExt hx
      exact ⟨⟨boundaryPoint a, ha, rfl⟩,
        by simpa [Metric.mem_sphere, dist_zero_right] using BrownianAux.norm_boundaryPoint a⟩
    exact hHull.symm.le.trans (closure_mono (convexHull_mono hsub))

public theorem geomComponent_vertices {R : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ R) (hclosed : IsClosed (codedSet R))
    (hNC : NonCrossingFamily R) {z : ClosedDisk} (hz : z ∈ (codedSet R)ᶜ) :
    let U := connectedComponentIn (codedSet R)ᶜ z
    ∃ a b c : unitInterval,
      boundaryPoint a ∈ closure U ∧ boundaryPoint b ∈ closure U ∧
      boundaryPoint c ∈ closure U ∧
      boundaryPoint a ≠ boundaryPoint b ∧ boundaryPoint a ≠ boundaryPoint c ∧
      boundaryPoint b ≠ boundaryPoint c := by
  let U := connectedComponentIn (codedSet R)ᶜ z
  let K := (Subtype.val : ClosedDisk → ℂ) '' closure U
  have hzK : (z : ℂ) ∈ interior K :=
    diskComponent_interior hdiag hclosed (mem_connectedComponentIn hz)
  obtain ⟨_, _, hHull, hExt⟩ := geomComponent_hull_data hdiag hclosed hNC hz
  change closure (convexHull ℝ (K.extremePoints ℝ)) = K at hHull
  have hnotTwo (a b : ℂ) : ¬K.extremePoints ℝ ⊆ {a, b} := by
    intro hab
    have hseg : K ⊆ segment ℝ a b := by
      have hclosed' := ((Set.finite_singleton b).insert a).isClosed_convexHull (𝕜 := ℝ)
      rw [← convexHull_pair, ← hHull]
      exact closure_minimal (convexHull_mono hab) hclosed'
    have hd := dimH_mono hseg
    rw [Real.dimH_of_mem_nhds (mem_interior_iff_mem_nhds.mp hzK),
      Complex.finrank_real_complex] at hd
    by_cases he : a = b
    · subst b
      rw [segment_same, dimH_singleton] at hd
      norm_num at hd
    · rw [Real.dimH_segment he] at hd
      norm_num at hd
  have hne : (K.extremePoints ℝ).Nonempty := by
    by_contra! he
    exact hnotTwo 0 0 (by simp [he])
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, ha, rfl⟩ := hExt hx
  obtain ⟨y, hy, hya⟩ := Set.not_subset.mp (hnotTwo (boundaryPoint a) (boundaryPoint a))
  obtain ⟨b, hb, rfl⟩ := hExt hy
  obtain ⟨w, hw, hwab⟩ := Set.not_subset.mp (hnotTwo (boundaryPoint a) (boundaryPoint b))
  obtain ⟨c, hc, rfl⟩ := hExt hw
  refine ⟨a, b, c, ha, hb, hc, fun he => hya (Or.inl (congrArg Subtype.val he).symm),
    fun he => hwab (Or.inl (congrArg Subtype.val he).symm),
    fun he => hwab (Or.inr (congrArg Subtype.val he).symm)⟩

public theorem boundaryPoint_interior_inj {a b : unitInterval}
    (ha : 0 < a ∧ a < 1) (h : boundaryPoint a = boundaryPoint b) : a = b := by
  have hdist := dist_boundaryPoint_eq a b
  rw [h, dist_self] at hdist
  have ha₀ : (0 : ℝ) < a := ha.1
  have ha₁ : (a : ℝ) < 1 := ha.2
  have hB : -1 < (a : ℝ) - b ∧ (a : ℝ) - b < 1 := by
    constructor <;> linarith [b.2.1, b.2.2]
  have hs := (Real.sin_eq_zero_iff_of_lt_of_lt (x := Real.pi * ((a : ℝ) - b))
    (by nlinarith [mul_lt_mul_of_pos_left hB.1 Real.pi_pos])
    (by nlinarith [mul_lt_mul_of_pos_left hB.2 Real.pi_pos])).mp
      (abs_eq_zero.mp (by linarith only [hdist]))
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left Real.pi_ne_zero))

public theorem face_jump_interior (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t) (hbefore : DropsBeforePositiveJump Z)
    {u : unitInterval} (hu : 0 < Z u - Function.leftLim Z u) :
    0 < u ∧ jumpLabelPoint Z u 1 < 1 := by
  have hu₀ : 0 < u := by
    by_contra! h
    have e : u = 0 := le_antisymm h bot_le
    rw [e, leftLim_eq_of_isBot (f := Z) (a := (0 : unitInterval)) isBot_bot, sub_self] at hu
    exact (lt_irrefl _) hu
  have hleft : 0 ≤ Function.leftLim Z u := by
    let : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu₀⟩
    apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim u)
    filter_upwards [Ioo_mem_nhdsLT hu₀] with r hr
    exact (hpos r hr.1 (hr.2.trans_le le_top)).le
  have hu₁ : u < 1 := by
    apply lt_of_le_of_ne le_top
    intro e
    have e' : u = (1 : unitInterval) := e
    rw [e', hZ1] at hu
    exact (sub_nonpos.mpr (e' ▸ hleft)).not_gt hu
  refine ⟨hu₀, lt_of_le_of_ne le_top ?_⟩
  intro e
  have hhit := jumpLabelPoint_hit Z hZ1 hpos hj u 1
  rw [e, hZ1] at hhit
  have he : Function.leftLim Z u = 0 := by simpa using hhit.symm
  have hdrop := hbefore u hu₀ hu₁ hu (u : ℝ) hu₀ le_rfl
  rw [sub_self, he] at hdrop
  have hwin : 0 ≤ cadlagWindowInf Z 0 (u : ℝ) := by
    apply le_cadlagWindowInf Z ⟨u, u.2.1, le_rfl⟩
    intro r hr
    rcases (bot_le (a := r)).eq_or_lt with h | h
    · have he : (0 : unitInterval) = r := h
      rw [← he, hZ0]
    · exact (hpos r h ((show r ≤ u from hr.2).trans_lt hu₁)).le
  exact hdrop.not_ge hwin

public theorem faceCircle_eq_of_fan (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0) (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t)
    (hafter : DropsAfterPositiveJump Z) (hbefore : DropsBeforePositiveJump Z)
    (hcoe : (cadlagCompacts Z : Set ClosedDisk) = codedSet (cadlagChordRelation Z))
    {z : ClosedDisk} (hz : z ∈ ((cadlagCompacts Z : Set ClosedDisk)ᶜ))
    {u r : unitInterval} (hu : 0 < Z u - Function.leftLim Z u) (hr : r ∈ faceBoundary Z u)
    (hzfan : z ∈ openChord u r) :
    closure (connectedComponentIn ((cadlagCompacts Z : Set ClosedDisk)ᶜ) z) ∩
      range boundaryPoint = boundaryPoint '' faceBoundary Z u := by
  let R := cadlagChordRelation Z
  let v := jumpLabelPoint Z u 1
  let U := connectedComponentIn (codedSet R)ᶜ z
  let F := faceBoundary Z u
  have hzd : z ∈ (codedSet R)ᶜ := hcoe ▸ hz
  have hdiag := cadlagChordRelation_refl Z
  have huv := isFirstReturn_jumpLabelPoint_one Z hZ1 hpos hu
  have ⟨hu₀, hv₁⟩ := face_jump_interior Z hZ0 hZ1 hpos hj hbefore hu
  have hvr : (u, v) ∈ R := Or.inr (Or.inl huv)
  have hraw {a b : unitInterval} (hab : (a, b) ∈ R) :
      chord a b ⊆ codedSet R := fun _ hx =>
    Or.inr (mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨hab, hx⟩⟩)
  have hur : u < r := lt_of_le_of_ne hr.1 fun he => by
    rw [← he] at hzfan
    exact hzd (hraw (hdiag u) (openSegment_subset_segment ℝ _ _ hzfan))
  have hrv : r < v := lt_of_le_of_ne hr.2.1 fun he => by
    rw [he] at hzfan
    exact hzd (hraw hvr (openSegment_subset_segment ℝ _ _ hzfan))
  have hfan (l : unitInterval) {x : unitInterval} (hx : x ∈ F) (q) (hq : q ∈ R) :
      NonCrossingPair (jumpLabelPoint Z u l, x) q :=
    nonCrossingFamily_triangulatedChordRelation Z hZ1 hpos hj (fun _ => l) _
      (Or.inr (mem_faceFanRelation_of_mem_faceBoundary Z _ hu hx)) q (Or.inl hq)
  have hs₀ {x : unitInterval} (hx : x ∈ F) (q) (hq : q ∈ R) :
      NonCrossingPair (u, x) q := by simpa only [jumpLabelPoint_zero] using hfan 0 hx q hq
  have hpair (q) (hq : q ∈ R) (hn : boundaryPoint q.1 ≠ boundaryPoint q.2) :=
    chordSide_endpoint_mul (p := (u, r)) hzfan
      ((nonCrossingPair_iff_chordSide hn).mp (hs₀ hr q hq))
      (mul_self_nonneg (chordSide q z))
  have huC : boundaryPoint u ∈ closure U :=
    (mem_closure_component_iff hdiag hzd _).mpr fun q hq hn => (hpair q hq hn).1
  have hrC : boundaryPoint r ∈ closure U :=
    (mem_closure_component_iff hdiag hzd _).mpr fun q hq hn => (hpair q hq hn).2
  change closure (connectedComponentIn ((cadlagCompacts Z : Set ClosedDisk)ᶜ) z) ∩
    range boundaryPoint = _
  rw [hcoe]
  change closure U ∩ range boundaryPoint = boundaryPoint '' F
  apply Set.Subset.antisymm
  · rintro _ ⟨hxC, x, rfl⟩
    have hcompat {a b : unitInterval} (ha : boundaryPoint a ∈ closure U)
        (hb : boundaryPoint b ∈ closure U) := closedComponent_pair_compatible hdiag hzd ha hb
    have hspan {a b : unitInterval} (h : 0 < a ∨ b < 1) : (b : ℝ) - a < 1 := by
      rcases h with h | h
      · have ha : (0 : ℝ) < a := h
        linarith [b.2.2]
      · exact (sub_le_self _ a.2.1).trans_lt h
    have hux : u ≤ x := le_of_not_gt fun h =>
      BrownianAux.not_nonCrossingPair_of_alternating h hur hrv (hspan (Or.inr hv₁))
        (hcompat hxC hrC _ hvr)
    have hxv : x ≤ v := le_of_not_gt fun h =>
      BrownianAux.not_nonCrossingPair_of_alternating hur hrv h (hspan (Or.inl hu₀))
        ((hcompat hrC hxC _ hvr).symm)
    refine ⟨x, ?_, rfl⟩
    by_contra hx
    have hF := isClosed_faceBoundary Z hZ1 hpos hbefore u
    obtain ⟨a, ha, ham⟩ := (hF.inter isClosed_Iic).isCompact.exists_isGreatest
      ⟨u, left_mem_faceBoundary Z u, hux⟩
    obtain ⟨b, hb, hbm⟩ := (hF.inter isClosed_Ici).isCompact.exists_isLeast
      ⟨v, jumpLabelPoint_mem_faceBoundary Z hZ1 hpos hj u 1, hxv⟩
    have hax : a < x := lt_of_le_of_ne ha.2 fun e => hx (e ▸ ha.1)
    have hxb : x < b := lt_of_le_of_ne hb.2 fun e => hx (e.symm ▸ hb.1)
    have hgap : Disjoint (Ioo a b) F := by
      apply Set.disjoint_left.mpr
      intro t ht htF
      rcases le_total t x with h | h
      · exact ht.1.not_ge (ham ⟨htF, h⟩)
      · exact ht.2.not_ge (hbm ⟨htF, h⟩)
    have habR : (a, b) ∈ R := Or.inr (Or.inl
      (firstReturn_of_faceBoundary_gap Z hZ1 hpos hj hafter hbefore hu (hax.trans hxb)
        ha.1 hb.1 hgap))
    rcases ha.1.1.eq_or_lt with e | h
    · have hrb : b < r := by
        by_contra! h
        have he : r = b := le_antisymm h (le_of_not_gt fun h' =>
          Set.disjoint_left.mp hgap ⟨e ▸ hur, h'⟩ hr)
        rw [he, e] at hzfan
        exact hzd (hraw habR (openSegment_subset_segment ℝ _ _ hzfan))
      exact BrownianAux.not_nonCrossingPair_of_alternating hax hxb hrb
        (hspan (Or.inl (hu₀.trans_le ha.1.1))) (hcompat hxC hrC _ habR).symm
    · exact BrownianAux.not_nonCrossingPair_of_alternating h hax hxb (hspan (Or.inl hu₀))
        (hcompat huC hxC _ habR)
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨(mem_closure_component_iff hdiag hzd _).mpr ?_, ⟨x, rfl⟩⟩
    intro q hq hn
    have h₀ := (nonCrossingPair_iff_chordSide hn).mp (hs₀ hx q hq)
    have h₁ := (nonCrossingPair_iff_chordSide hn).mp (hfan 1 hx q hq)
    have hur' := hpair q hq hn
    by_cases hu' : chordSide q (boundaryPoint u) = 0
    swap
    · exact sameSide_trans hur'.1 h₀ hu'
    have hr' : chordSide q (boundaryPoint r) ≠ 0 := by
      intro h
      have hnur : boundaryPoint u ≠ boundaryPoint r := fun e =>
        hur.ne (boundaryPoint_interior_inj ⟨hu₀, hur.trans_le le_top⟩ e)
      have e := chord_eq_of_endpoint_mem (p := (u, r)) hnur
        ((chordSide_eq_zero_iff hn _).mp hu') ((chordSide_eq_zero_iff hn _).mp h)
      exact hzd (Or.inr (mem_iUnion.2 ⟨q, mem_iUnion.2
        ⟨hq, e ▸ openSegment_subset_segment ℝ _ _ hzfan⟩⟩))
    have hvr' := (nonCrossingPair_iff_chordSide hn).mp (hfan 1 hr q hq)
    by_cases hv' : chordSide q (boundaryPoint v) = 0
    · have hvq := (chordSide_eq_zero_iff hn _).mp hv'
      have huq := (chordSide_eq_zero_iff hn _).mp hu'
      have hnuv : boundaryPoint u ≠ boundaryPoint v := fun e =>
        huv.1.ne (boundaryPoint_interior_inj ⟨hu₀, huv.1.trans_le le_top⟩ e)
      have he := chord_eq_of_endpoint_mem (p := (u, v)) hnuv huq hvq
      have hxr : NonCrossingPair (r, x) (u, v) := by
        rcases lt_trichotomy r x with h | h | h
        · exact nonCrossingPair_of_ordered h huv.1 (Or.inr (Or.inr (Or.inr ⟨hr.1, hx.2.1⟩)))
        · subst x
          exact BrownianAux.nonCrossingPair_of_boundaryPoint_eq rfl _
        · exact BrownianAux.nonCrossingPair_swap_left
            (nonCrossingPair_of_ordered h huv.1 (Or.inr (Or.inr (Or.inr ⟨hx.1, hr.2.1⟩))))
      have hxq : NonCrossingPair (r, x) q := by
        rcases hxr with h | h
        · exact Or.inl (h.trans he)
        · have h₁ : boundaryPoint u ∈ chord q.1 q.2 := by
            rw [← he]
            exact left_mem_segment ℝ _ _
          have h₂ : boundaryPoint v ∈ chord q.1 q.2 := by
            rw [← he]
            exact right_mem_segment ℝ _ _
          rcases boundary_endpoints_of_mem_chord h₁ with h₁ | h₁ <;>
            rcases boundary_endpoints_of_mem_chord h₂ with h₂ | h₂
          · exact (hnuv (h₁.trans h₂.symm)).elim
          · exact Or.inr (by simpa only [openChord, h₁, h₂] using h)
          · have he' : openChord u v = openChord q.1 q.2 := by
              unfold openChord
              rw [h₁, h₂, openSegment_symm]
            exact Or.inr (he' ▸ h)
          · exact (hnuv (h₁.trans h₂.symm)).elim
      exact sameSide_trans hur'.2 ((nonCrossingPair_iff_chordSide hn).mp hxq) hr'
    · have hvz : 0 ≤ chordSide q z * chordSide q (boundaryPoint v) :=
        sameSide_trans hur'.2 (by simpa only [mul_comm] using hvr') hr'
      exact sameSide_trans hvz h₁ hv'

public theorem mem_codedSet_iff {R : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ R) {z : ClosedDisk} :
    z ∈ codedSet R ↔ ∃ p ∈ R, z ∈ chord p.1 p.2 := by
  constructor
  · rintro (h | h)
    · exact ⟨(0, 0), hdiag 0, h⟩
    · obtain ⟨p, hp⟩ := mem_iUnion.mp h
      obtain ⟨hpR, hpz⟩ := mem_iUnion.mp hp
      exact ⟨p, hpR, hpz⟩
  · rintro ⟨p, hp, h⟩
    exact Or.inr (mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨hp, h⟩⟩)

public theorem exists_mem_openChord (a b : unitInterval) : (openChord a b).Nonempty := by
  let x : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨diskLineMap (boundaryPoint a) (boundaryPoint b) x, ?_⟩
  change AffineMap.lineMap (boundaryPoint a : ℂ) (boundaryPoint b : ℂ) (x : ℝ) ∈
    openSegment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ)
  apply lineMap_mem_openSegment
  change (1 / 2 : ℝ) ∈ Ioo 0 1
  constructor <;> norm_num

public theorem compatibleChord_eq_of_mem {R : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ R)
    {p : unitInterval × unitInterval} (hne : boundaryPoint p.1 ≠ boundaryPoint p.2)
    (hcompat : ∀ q ∈ R, NonCrossingPair p q)
    {z : ClosedDisk} (hp : z ∈ openChord p.1 p.2) (hz : z ∈ codedSet R) :
    ∃ q ∈ R, chord p.1 p.2 = chord q.1 q.2 := by
  obtain ⟨q, hq, hzq⟩ := (mem_codedSet_iff hdiag).mp hz
  rcases hcompat q hq with he | hd
  · exact ⟨q, hq, he⟩
  · exact (Set.disjoint_left.mp hd hp
      (chord_mem_openChord_of_norm_lt hzq (norm_lt_of_mem_openChord hne hp))).elim

public theorem firstReturn_of_compatibleChord_eq (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t) (hbefore : DropsBeforePositiveJump Z)
    {a b : unitInterval} (hab : a < b) (hn : boundaryPoint a ≠ boundaryPoint b)
    {q : unitInterval × unitInterval} (hq : q ∈ cadlagChordRelation Z)
    (he : chord a b = chord q.1 q.2) : IsFirstReturn Z a b := by
  have hordered {s t : unitInterval} (h : IsFirstReturn Z s t)
      (hne : boundaryPoint s ≠ boundaryPoint t) : 0 < s ∧ t < 1 := by
    have hv := (isFirstReturn_iff Z hj).mp h
    have hs : 0 < s := by
      by_contra! hn
      have e : s = (0 : unitInterval) := le_antisymm hn bot_le
      rw [e, leftLim_eq_of_isBot (f := Z) (a := (0 : unitInterval)) isBot_bot, hZ0] at hv
      have ht : t = 1 := by
        refine eq_of_le_of_not_lt le_top fun ht => ?_
        exact (hpos t hv.1 ht).ne' hv.2.1
      exact hne (e ▸ ht ▸ boundaryPoint_zero_eq_one)
    have ht : t < 1 := by
      by_contra! hn
      have e : t = (1 : unitInterval) := le_antisymm le_top hn
      have hleft : Function.leftLim Z s = 0 := hv.2.1.symm.trans (e ▸ hZ1)
      have hs1 := h.1.trans_le le_top
      have hJump : 0 < Z s - Function.leftLim Z s := by
        rw [hleft, sub_zero]
        exact hpos s hs hs1
      have hv' := isFirstReturn_jumpLabelPoint_one Z hZ1 hpos hJump
      have heq : t = jumpLabelPoint Z s 1 := Subtype.ext (h.2.trans hv'.2.symm)
      exact (face_jump_interior Z hZ0 hZ1 hpos hj hbefore hJump).2.ne (heq.symm.trans e)
    exact ⟨hs, ht⟩
  have ha : boundaryPoint a ∈ chord q.1 q.2 := he ▸ left_mem_segment ℝ _ _
  have hb : boundaryPoint b ∈ chord q.1 q.2 := he ▸ right_mem_segment ℝ _ _
  have hnq : boundaryPoint q.1 ≠ boundaryPoint q.2 := by
    intro e
    have h := (boundary_endpoints_of_mem_chord ha).elim id (fun h => h.trans e.symm)
    exact hn (h.trans ((boundary_endpoints_of_mem_chord hb).elim id
      (fun h => h.trans e.symm)).symm)
  have hmatch {s t : unitInterval} (h : IsFirstReturn Z s t)
      (hn : boundaryPoint s ≠ boundaryPoint t)
      (ha : boundaryPoint a ∈ chord s t) (hb : boundaryPoint b ∈ chord s t) :
      IsFirstReturn Z a b := by
    obtain ⟨hs, ht⟩ := hordered h hn
    have hinj₁ {v : unitInterval} := boundaryPoint_interior_inj (b := v) ⟨hs, h.1.trans ht⟩
    have hinj₂ {v : unitInterval} := boundaryPoint_interior_inj (b := v) ⟨hs.trans h.1, ht⟩
    rcases boundary_endpoints_of_mem_chord ha with e | e <;>
      rcases boundary_endpoints_of_mem_chord hb with e' | e'
    · exact (hab.ne ((hinj₁ e.symm).symm.trans (hinj₁ e'.symm))).elim
    · exact hinj₁ e.symm ▸ hinj₂ e'.symm ▸ h
    · exact (hab.not_gt ((hinj₁ e'.symm) ▸ (hinj₂ e.symm) ▸ h.1)).elim
    · exact (hab.ne ((hinj₂ e.symm).symm.trans (hinj₂ e'.symm))).elim
  rcases hq with hq | hq | hq
  · exact (hnq (congrArg boundaryPoint hq)).elim
  · exact hmatch hq hnq ha hb
  · rw [BrownianAux.chord_comm] at ha hb
    exact hmatch hq hnq.symm ha hb

end BGW.Laminations.StableLaminationDimension
