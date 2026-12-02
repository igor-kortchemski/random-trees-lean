/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.RootedSampledReconstructionAuxArcs
public import Mathlib.Topology.Order.Compact
import BGW.ContinuumTrees.RootedSampledReconstructionAuxGeometry

/-!
# Tripods and rooted arc isometries

The last common point of two segments from a root determines their overlap.
-/

open Filter Metric Set Topology
open BGW.ContinuumTrees.RealTree

public section

namespace BGW.MetricMeasure.RootedSampledReconstruction

variable {X : Type*} [MetricSpace X]

private theorem segment_dist {s t : X} {γ : ℝ → X} (h : IsSegment s t γ)
    {a b : ℝ} (ha : a ∈ Icc 0 (dist s t)) (hb : b ∈ Icc 0 (dist s t)) :
    dist (γ a) (γ b) = dist a b := by
  rw [h.2.2 _ ha _ hb, Real.dist_eq]

private theorem segment_continuousOn {s t : X} {γ : ℝ → X} (h : IsSegment s t γ) :
    ContinuousOn γ (Icc 0 (dist s t)) :=
  (LipschitzOnWith.of_dist_le_mul (K := 1) fun _ ha _ hb ↦ by
    simpa only [NNReal.coe_one, one_mul] using (segment_dist h ha hb).le).continuousOn

private theorem segment_prefix {s t : X} {γ : ℝ → X} (h : IsSegment s t γ)
    {b : ℝ} (hb : b ∈ Icc 0 (dist s t)) : IsSegment s (γ b) γ := by
  rw [IsSegment, h.dist_left hb]
  exact ⟨h.1, rfl, fun a ha c hc ↦ h.2.2 a ⟨ha.1, ha.2.trans hb.2⟩ c
    ⟨hc.1, hc.2.trans hb.2⟩⟩

private theorem segment_suffix_distance {r x y : X} {g h : ℝ → X}
    (ht : IsRealTree X) (hg : IsSegment r x g) (hh : IsSegment r y h) {b : ℝ}
    (hb : b ∈ Icc 0 (min (dist r x) (dist r y))) (he : g b = h b)
    (hmax : ∀ t ∈ Icc 0 (min (dist r x) (dist r y)), g t = h t → t ≤ b) :
    dist x y = dist r x + dist r y - 2 * b := by
  let a := dist r x - b
  let c := dist r y - b
  have ha : 0 ≤ a := sub_nonneg.mpr (hb.2.trans (min_le_left _ _))
  have hc : 0 ≤ c := sub_nonneg.mpr (hb.2.trans (min_le_right _ _))
  let p : ℝ → X := fun s ↦ if s ≤ a then g (dist r x - s) else h (b + (s - a))
  have hleft {s : ℝ} (hs : s ∈ Icc 0 (a + c)) (hs' : s ≤ a) :
      dist r x - s ∈ Icc 0 (dist r x) := by
    have := hs.1
    have := hb.1
    dsimp [a] at hs'
    exact ⟨by linarith, by linarith⟩
  have hright {s : ℝ} (hs : s ∈ Icc 0 (a + c)) (hs' : a < s) :
      b + (s - a) ∈ Icc 0 (dist r y) := by
    have hsc := hs.2
    have := hb.1
    dsimp [c] at hsc
    exact ⟨by linarith, by linarith⟩
  have hpb : p a = g b := by
    simp only [p, ite_eq_left le_rfl]
    congr 1
    dsimp [a]
    ring
  have hp0 : p 0 = x := by simp only [p, ite_eq_left ha, sub_zero, hg.2.1]
  have hp1 : p (a + c) = y := by
    by_cases hz : 0 < c
    · have hnot : ¬ a + c ≤ a := by linarith
      simp only [p, ite_eq_right hnot, show b + (a + c - a) = dist r y by dsimp [c]; ring,
        hh.2.1]
    · have hcz : c = 0 := le_antisymm (le_of_not_gt hz) hc
      rw [hcz, add_zero, hpb, he]
      have hby : b = dist r y := by dsimp [c] at hcz; linarith
      rw [hby, hh.2.1]
  have hordered {s t : ℝ} (hs : s ∈ Icc 0 (a + c)) (ht' : t ∈ Icc 0 (a + c))
      (hst : s ≤ t) : dist (p s) (p t) ≤ t - s ∧ (p s = p t → s = t) := by
    by_cases htleft : t ≤ a
    · simp only [p, ite_eq_left (hst.trans htleft), ite_eq_left htleft]
      have hd := hg.2.2 _ (hleft hs (hst.trans htleft)) _ (hleft ht' htleft)
      rw [show (dist r x - s) - (dist r x - t) = t - s by ring,
        abs_of_nonneg (sub_nonneg.mpr hst)] at hd
      exact ⟨hd.le, fun heq ↦ by rw [heq, dist_self] at hd; linarith⟩
    · simp only [p, ite_eq_right htleft]
      by_cases hsleft : s ≤ a
      · rw [ite_eq_left hsleft]
        have hgb : b ∈ Icc 0 (dist r x) := ⟨hb.1, hb.2.trans (min_le_left _ _)⟩
        have hhb : b ∈ Icc 0 (dist r y) := ⟨hb.1, hb.2.trans (min_le_right _ _)⟩
        have hd₁ := hg.2.2 _ (hleft hs hsleft) b hgb
        have hd₂ := hh.2.2 b hhb _ (hright ht' (lt_of_not_ge htleft))
        rw [show dist r x - s - b = a - s by dsimp [a]; ring,
          abs_of_nonneg (sub_nonneg.mpr hsleft)] at hd₁
        rw [show b - (b + (t - a)) = a - t by ring,
          abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge htleft)))] at hd₂
        constructor
        · have tri := dist_triangle (g (dist r x - s)) (g b) (h (b + (t - a)))
          rw [he] at hd₁
          rw [he, hd₁, hd₂] at tri
          linarith
        · intro heq
          have hgs := hg.dist_left (hleft hs hsleft)
          have hht := hh.dist_left (hright ht' (lt_of_not_ge htleft))
          rw [heq] at hgs
          have heq' : dist r x - s = b + (t - a) := hgs.symm.trans hht
          have ht_mem : b + (t - a) ∈ Icc 0 (min (dist r x) (dist r y)) := by
            refine ⟨(hright ht' (lt_of_not_ge htleft)).1, le_min ?_
              (hright ht' (lt_of_not_ge htleft)).2⟩
            rw [← heq']
            exact (hleft hs hsleft).2
          have hsame : g (b + (t - a)) = h (b + (t - a)) := by
            simpa only [heq'] using heq
          have hle := hmax _ ht_mem hsame
          exact (htleft (by linarith)).elim
      · rw [ite_eq_right hsleft]
        have hd := hh.2.2 _ (hright hs (lt_of_not_ge hsleft)) _
          (hright ht' (lt_of_not_ge htleft))
        rw [show b + (s - a) - (b + (t - a)) = s - t by ring,
          abs_of_nonpos (sub_nonpos.mpr hst)] at hd
        exact ⟨by linarith, fun heq ↦ by rw [heq, dist_self] at hd; linarith⟩
  have hpcont : ContinuousOn p (Icc 0 (a + c)) := by
    apply LipschitzOnWith.continuousOn (K := 1)
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht'
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total s t with hst | hts
    · rw [abs_of_nonpos (sub_nonpos.mpr hst)]
      linarith [(hordered hs ht' hst).1]
    · rw [abs_of_nonneg (sub_nonneg.mpr hts), dist_comm]
      exact (hordered ht' hs hts).1
  have hpinj : InjOn p (Icc 0 (a + c)) := by
    intro s hs t ht' heq
    rcases le_total s t with hst | hts
    · exact (hordered hs ht' hst).2 heq
    · exact ((hordered ht' hs hts).2 heq.symm).symm
  have hlen : dist x y = a + c := by
    rcases eq_or_lt_of_le (add_nonneg ha hc) with hzero | hpos
    · rw [← hzero] at hp1 ⊢
      rw [← hp1, hp0, dist_self]
    let q : ℝ → X := fun s ↦ p (s * (a + c))
    have hq_maps : MapsTo (fun s : ℝ ↦ s * (a + c)) (Icc 0 1) (Icc 0 (a + c)) :=
      fun s hs ↦ ⟨mul_nonneg hs.1 hpos.le, mul_le_of_le_one_left hpos.le hs.2⟩
    have hqcont : ContinuousOn q (Icc 0 1) :=
      hpcont.comp (continuous_id.mul continuous_const).continuousOn hq_maps
    have hqinj : InjOn q (Icc 0 1) := by
      intro s hs t ht' heq
      exact mul_right_cancel₀ hpos.ne' (hpinj (hq_maps hs) (hq_maps ht') heq)
    obtain ⟨γ, hγ⟩ := (ht x y).1
    have himage := (ht x y).2.2 γ q hγ hqcont hqinj
      (by simpa only [q, zero_mul] using hp0) (by simpa only [q, one_mul] using hp1)
    have hamem : a / (a + c) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ha hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    have hq_at : q (a / (a + c)) = g b := by
      simp only [q, div_mul_cancel₀ _ hpos.ne', hpb]
    have hmem : g b ∈ γ '' Icc 0 (dist x y) :=
      himage ▸ ⟨_, hamem, hq_at⟩
    obtain ⟨t, ht', htg⟩ := hmem
    have hdx := hγ.dist_left ht'
    have hdy := hγ.dist_right ht'
    rw [htg] at hdx hdy
    rw [he] at hdy
    have hgx := hg.dist_right ⟨hb.1, hb.2.trans (min_le_left _ _)⟩
    have hhy := hh.dist_right ⟨hb.1, hb.2.trans (min_le_right _ _)⟩
    rw [dist_comm x (g b)] at hdx
    dsimp [a, c]
    linarith
  dsimp [a, c] at hlen
  linarith

/-- Two root segments agree exactly up to the Gromov product of their endpoints. -/
private theorem segment_overlap {r x y : X} {g h : ℝ → X}
    (ht : IsRealTree X) (hg : IsSegment r x g) (hh : IsSegment r y h)
    {t : ℝ} (ht' : t ∈ Icc 0 (min (dist r x) (dist r y))) :
    g t = h t ↔ t ≤ gromovProduct r x y := by
  let I := Icc 0 (min (dist r x) (dist r y))
  have hgI : ContinuousOn g I := (segment_continuousOn hg).mono
    (Icc_subset_Icc_right (min_le_left _ _))
  have hhI : ContinuousOn h I := (segment_continuousOn hh).mono
    (Icc_subset_Icc_right (min_le_right _ _))
  let S : Set I := {p | g p = h p}
  have hSc : IsClosed S :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hgI)
      (continuousOn_iff_continuous_domRestrict.mp hhI)
  have hc : IsCompact I := isCompact_Icc
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp hc
  have hnonempty : S.Nonempty :=
    ⟨⟨0, ⟨le_rfl, le_min dist_nonneg dist_nonneg⟩⟩, hg.1.trans hh.1.symm⟩
  obtain ⟨b, hb⟩ := hSc.isCompact.exists_isGreatest hnonempty
  have hdist := segment_suffix_distance ht hg hh b.property hb.1
    (fun s hs he ↦ hb.2 (show (⟨s, hs⟩ : I) ∈ S from he))
  have hb_eq : (b : ℝ) = gromovProduct r x y := by
    rw [gromovProduct_eq]
    linarith
  rw [← hb_eq]
  refine ⟨fun he ↦ hb.2 (show (⟨t, ht'⟩ : I) ∈ S from he), fun htb ↦ ?_⟩
  have hgl := segment_prefix hg (show (b : ℝ) ∈ Icc 0 (dist r x) from
    ⟨b.property.1, b.property.2.trans (min_le_left _ _)⟩)
  have hhl := segment_prefix hh (show (b : ℝ) ∈ Icc 0 (dist r y) from
    ⟨b.property.1, b.property.2.trans (min_le_right _ _)⟩)
  have he : g b = h b := hb.1
  rw [← he] at hhl
  exact (ht r (g b)).2.1 g h hgl hhl
    (by rw [hg.dist_left ⟨b.property.1, b.property.2.trans (min_le_left _ _)⟩]
        exact ⟨ht'.1, htb⟩)

private theorem gromovProduct_min_le (ht : IsRealTree X) (r x y z : X) :
    min (gromovProduct r x y) (gromovProduct r y z) ≤ gromovProduct r x z := by
  obtain ⟨f, hf⟩ := (ht r x).1
  obtain ⟨g, hg⟩ := (ht r y).1
  obtain ⟨h, hh⟩ := (ht r z).1
  let t := min (gromovProduct r x y) (gromovProduct r y z)
  have h₀ : 0 ≤ t := le_min (gromovProduct_nonneg ..) (gromovProduct_nonneg ..)
  have hx : t ≤ gromovProduct r x y := min_le_left _ _
  have hz : t ≤ gromovProduct r y z := min_le_right _ _
  have htx := hx.trans (gromovProduct_le_dist_left r x y)
  have hty := hx.trans (gromovProduct_le_dist_right r x y)
  have htz := hz.trans (gromovProduct_le_dist_right r y z)
  have hfg := (segment_overlap ht hf hg ⟨h₀, le_min htx hty⟩).mpr hx
  have hgh := (segment_overlap ht hg hh ⟨h₀, le_min hty htz⟩).mpr hz
  exact (segment_overlap ht hf hh ⟨h₀, le_min htx htz⟩).mp (hfg.trans hgh)

/-- The tripod property implies the ordinary four-point condition. -/
theorem fourPoint_of_isRealTree (ht : IsRealTree X) : FourPoint X := by
  intro x y z w
  have h := gromovProduct_min_le ht w x z y
  rw [gromovProduct_comm w z y, min_le_iff] at h
  simp only [gromovProduct_eq] at h
  rw [le_max_iff]
  rcases h with h | h
  · left
    linarith only [h, dist_comm w y, dist_comm w z]
  · right
    linarith only [h, dist_comm w x, dist_comm w z]

private theorem gromovProduct_prefix (ht : IsRealTree X) {r x y : X} {g h : ℝ → X}
    (hg : IsSegment r x g) (hh : IsSegment r y h) {s t : ℝ}
    (hs : s ∈ Icc 0 (dist r x)) (ht' : t ∈ Icc 0 (dist r y)) :
    gromovProduct r (g s) (h t) = min s (min t (gromovProduct r x y)) := by
  have hg' := segment_prefix hg hs
  have hh' := segment_prefix hh ht'
  have hds := hg.dist_left hs
  have hdt := hh.dist_left ht'
  let a := gromovProduct r (g s) (h t)
  let b := min s (min t (gromovProduct r x y))
  have has : a ≤ s := (gromovProduct_le_dist_left ..).trans_eq hds
  have hat : a ≤ t := (gromovProduct_le_dist_right ..).trans_eq hdt
  have ha₀ : 0 ≤ a := gromovProduct_nonneg ..
  have hbs : b ≤ s := min_le_left _ _
  have hbt : b ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have hb₀ : 0 ≤ b := le_min hs.1 (le_min ht'.1 (gromovProduct_nonneg ..))
  apply le_antisymm
  · have he := (segment_overlap ht hg' hh'
      (t := a) ⟨ha₀, le_min (has.trans_eq hds.symm) (hat.trans_eq hdt.symm)⟩).mpr le_rfl
    exact le_min has (le_min hat ((segment_overlap ht hg hh
      ⟨ha₀, le_min (has.trans hs.2) (hat.trans ht'.2)⟩).mp he))
  · have he := (segment_overlap ht hg hh
      ⟨hb₀, le_min (hbs.trans hs.2) (hbt.trans ht'.2)⟩).mpr
        ((min_le_right _ _).trans (min_le_right _ _))
    exact (segment_overlap ht hg' hh'
      ⟨hb₀, le_min (hbs.trans_eq hds.symm) (hbt.trans_eq hdt.symm)⟩).mp he

/-- Root arcs embed isometrically by their parametrized segments in the sampled tree. -/
theorem exists_isometry_arcCompletion [CompleteSpace X] (ht : IsRealTree X)
    (A : RootedFourPointArray) (v : RootedSampleLabel → X)
    (hv : ∀ i j, A.distance i j = dist (v i) (v j))
    (hd : DenseRange v) :
    ∃ e : RootedArcCompletion A ≃ᵢ X, ∀ i, e (rootedLabelPoint A i) = v i := by
  classical
  choose g hg using fun i : RootedSampleLabel ↦ (ht (v none) (v i)).1
  have hheight (i : RootedSampleLabel) : A.height i = dist (v none) (v i) :=
    hv none i
  have hbranch (i j : RootedSampleLabel) :
      A.branchHeight i j = gromovProduct (v none) (v i) (v j) := by
    rw [RootedFourPointArray.branchHeight, hheight, hheight, hv, gromovProduct_eq]
  let f : RootedArc A → X := fun p ↦ g p.1.1 p.1.2
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro p q
    rw [RootedArc.dist_eq]
    obtain ⟨⟨i, s⟩, hs⟩ := p
    obtain ⟨⟨j, t⟩, ht'⟩ := q
    rw [hheight] at hs ht'
    have hprod := gromovProduct_prefix ht (hg i) (hg j) hs ht'
    rw [gromovProduct_eq, (hg i).dist_left hs, (hg j).dist_left ht', ← hbranch] at hprod
    change dist (g i s) (g j t) = s + t - 2 * min s (min t (A.branchHeight i j))
    linarith only [hprod]
  let F : RootedArcQuotient A → X := SeparationQuotient.lift' f
  have hF_mk (p : RootedArc A) : F (SeparationQuotient.mk p) = f p :=
    SeparationQuotient.lift'_mk hf.uniformContinuous p
  have hF : Isometry F := by
    apply Isometry.of_dist_eq
    intro p q
    obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk q
    rw [hF_mk, hF_mk, SeparationQuotient.dist_mk, hf.dist_eq]
  let E : RootedArcCompletion A → X := UniformSpace.Completion.extension F
  have hE : Isometry E := hF.completion_extension
  have hmark (i : RootedSampleLabel) : E (rootedLabelPoint A i) = v i := by
    let p : RootedArc A := ⟨(i, A.height i), A.height_nonneg i, le_rfl⟩
    change UniformSpace.Completion.extension F
      ((SeparationQuotient.mk p : RootedArcQuotient A) : RootedArcCompletion A) = v i
    rw [UniformSpace.Completion.extension_coe hF.uniformContinuous, hF_mk]
    change g i (A.height i) = v i
    rw [hheight, (hg i).2.1]
  have hsurj : Function.Surjective E := by
    intro x
    have hm : range v ⊆ range E := by
      rintro _ ⟨i, rfl⟩
      exact ⟨rootedLabelPoint A i, hmark i⟩
    exact closure_minimal hm hE.isClosedEmbedding.isClosed_range (hd x)
  choose e he using hsurj
  exact ⟨IsometryEquiv.mk' E e he hE, hmark⟩

end BGW.MetricMeasure.RootedSampledReconstruction
