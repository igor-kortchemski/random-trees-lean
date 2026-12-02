/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.VervaatBridge
public import BGW.ContinuumTrees.GluingSeparation

/-!
# Private deterministic helpers for Brownian CRT geometry

This module contains the time-fibre and connected-cover arguments used by the public geometry
results. All declarations are private to the geometry supplier.
-/

@[expose] public section

open MeasureTheory Set
open BGW.ContinuumTrees.RealTree

namespace BGW.ContinuumTrees.Coding

private theorem degree_eq_one_of_isConnected_compl {X : Type*} [MetricSpace X] (x : X)
    (hconn : IsConnected (({x} : Set X)ᶜ)) : degree x = 1 := by
  let _ : ConnectedSpace ↥(({x} : Set X)ᶜ) := isConnected_iff_connectedSpace.mp hconn
  rw [degree, ENat.card_eq_one_iff_unique]
  exact nonempty_unique _

private theorem enatCard_components_le_of_isPreconnected_cover
    {X : Type*} [TopologicalSpace X] {S : Set X} {ι : Type*} [Nonempty ι]
    (U : ι → Set X) (hUpre : ∀ i, IsPreconnected (U i)) (hUne : ∀ i, (U i).Nonempty)
    (hUS : ∀ i, U i ⊆ S) (hcover : ⋃ i, U i = S) :
    ENat.card (ConnectedComponents S) ≤ ENat.card ι := by
  classical
  let p : ι → X := fun i => (hUne i).choose
  have hpU (i : ι) : p i ∈ U i := (hUne i).choose_spec
  let p' : ι → ConnectedComponents S := fun i => ConnectedComponents.mk ⟨p i, hUS i (hpU i)⟩
  have hsurj : Function.Surjective p' := by
    intro c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    have hyU : y.1 ∈ ⋃ i, U i := by rw [hcover]; exact y.2
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hyU
    refine ⟨i, ?_⟩
    dsimp [p']
    rw [ConnectedComponents.coe_eq_coe]
    have hymem : y.1 ∈ connectedComponentIn S (p i) :=
      (hUpre i).subset_connectedComponentIn (hpU i) (hUS i) hyi
    rw [connectedComponentIn_eq_image (hUS i (hpU i))] at hymem
    obtain ⟨z, hz, hzy⟩ := hymem
    have hzeq : z = y := Subtype.ext hzy
    rw [← hzeq]
    exact connectedComponent_eq hz
  have hcard := ENat.card_le_card_of_injective (Function.rightInverse_invFun hsurj).injective
  exact hcard

private theorem values_and_intervalMin_of_projection_eq
    (e : C(unitInterval, ℝ)) {s t : unitInterval}
    (hst : projection e s = projection e t) : e s = e t ∧ intervalMin e s t = e t := by
  have hd : codingDist e s t = 0 := (projection_eq_iff e s t).mp hst
  have hmins := intervalMin_le_left e s t
  have hmint := intervalMin_le_right e s t
  rw [codingDist] at hd
  constructor <;> linarith

private theorem eq_of_projection_eq_of_twoSided_below
    (e : C(unitInterval, ℝ)) (t : unitInterval) (ht : t ∈ Ioo 0 1)
    (hbelow : ∀ ⦃a b : unitInterval⦄, a < t → t < b →
      (∃ s ∈ Ioo a t, e s < e t) ∧ (∃ u ∈ Ioo t b, e u < e t))
    {s : unitInterval} (hst : projection e s = projection e t) : s = t := by
  have hd : codingDist e s t = 0 := (projection_eq_iff e s t).mp hst
  by_contra hne
  rcases lt_or_gt_of_ne hne with hst' | hts'
  · obtain ⟨u, hu, hue⟩ := (hbelow hst' ht.2).1
    have hule : u ∈ uIcc s t := by
      rw [uIcc_of_le hst'.le]
      exact ⟨hu.1.le, hu.2.le⟩
    have hminu := intervalMin_le e s t hule
    have hmint := intervalMin_le_right e s t
    have hmins := intervalMin_le_left e s t
    rw [codingDist] at hd
    linarith
  · obtain ⟨u, hu, hue⟩ := (hbelow ht.1 hts').2
    have hule : u ∈ uIcc t s := by
      rw [uIcc_of_le hts'.le]
      exact ⟨hu.1.le, hu.2.le⟩
    have hminu := intervalMin_le e t s hule
    have hmint := intervalMin_le_left e t s
    have hmins := intervalMin_le_right e t s
    rw [codingDist_comm, codingDist] at hd
    linarith

private theorem degree_eq_one_of_projection_fibre
    (e : C(unitInterval, ℝ)) (hseam : e 0 = e 1)
    (hbase : ∀ u : unitInterval, e 0 ≤ e u)
    (t : unitInterval) (ht : t ∈ Ioo 0 1)
    (hfibre : ∀ s : unitInterval, projection e s = projection e t → s = t) :
    degree (projection e t) = 1 := by
  have hroot : projection e 0 = projection e 1 := by
    rw [projection_eq_iff, codingDist, ← hseam]
    have hmin : intervalMin e 0 1 = e 0 := by
      apply le_antisymm
      · exact intervalMin_le_left e 0 1
      · exact le_intervalMin e 0 1 (fun r _ => hbase r)
    rw [hmin]
    ring
  have hleft : IsPreconnected (projection e '' Ico 0 t) :=
    isPreconnected_Ico.image _ (continuous_projection e).continuousOn
  have hright : IsPreconnected (projection e '' Ioc t 1) :=
    isPreconnected_Ioc.image _ (continuous_projection e).continuousOn
  have hcover : projection e '' Ico 0 t ∪ projection e '' Ioc t 1 =
      ({projection e t} : Set (Space e))ᶜ := by
    ext y
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) hy
      · have := hfibre s hy
        exact (ne_of_lt hs.2) this
      · have := hfibre s hy
        exact (ne_of_gt hs.1) this
    · intro hy
      obtain ⟨s, rfl⟩ := projection_surjective e y
      have hne : s ≠ t := by
        intro h
        subst s
        exact hy rfl
      rcases lt_or_gt_of_ne hne with hst | hts
      · exact Or.inl ⟨s, ⟨s.2.1, hst⟩, rfl⟩
      · exact Or.inr ⟨s, ⟨hts, s.2.2⟩, rfl⟩
  have hrootmem : projection e 0 ∈
      projection e '' Ico 0 t ∩ projection e '' Ioc t 1 := by
    refine ⟨⟨0, ⟨le_rfl, ht.1⟩, rfl⟩, ?_⟩
    rw [hroot]
    exact ⟨1, ⟨ht.2, le_rfl⟩, rfl⟩
  have hpre : IsPreconnected (({projection e t} : Set (Space e))ᶜ) := by
    rw [← hcover]
    exact hleft.union' ⟨projection e 0, hrootmem⟩ hright
  have hnontrivial : ({projection e t} : Set (Space e))ᶜ.Nonempty := by
    refine ⟨projection e 0, ?_⟩
    simp only [mem_compl_iff, mem_singleton_iff]
    intro h
    have := hfibre 0 h
    exact (ne_of_lt ht.1) this
  exact degree_eq_one_of_isConnected_compl _ ⟨hnontrivial, hpre⟩

private theorem distinct_localMin_of_four_projection
    (e : C(unitInterval, ℝ)) {a b c d : unitInterval}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : projection e a = projection e d) (hb : projection e b = projection e d)
    (hc : projection e c = projection e d) :
    ∃ u v : unitInterval, a < u ∧ u ≤ b ∧ c ≤ v ∧ v < d ∧
      IsLocalMin e u ∧ IsLocalMin e v ∧ e u = e v := by
  have habval : e a = e b :=
    (values_and_intervalMin_of_projection_eq e (ha.trans hb.symm)).1
  have hacval : e a = e c :=
    (values_and_intervalMin_of_projection_eq e (ha.trans hc.symm)).1
  have hmina : intervalMin e a b = e a := by
    have h := (values_and_intervalMin_of_projection_eq e (ha.trans hb.symm)).2
    exact h.trans habval.symm
  have hminb : intervalMin e b c = e b := by
    have h := values_and_intervalMin_of_projection_eq e (hb.trans hc.symm)
    exact h.2.trans h.1.symm
  have hminc : intervalMin e c d = e c := by
    have h := values_and_intervalMin_of_projection_eq e hc
    exact h.2.trans h.1.symm
  obtain ⟨r, hr, hminr⟩ := exists_intervalMin e a b
  rw [uIcc_of_le hab.le] at hr
  rw [hmina] at hminr
  let u := if r = a then b else r
  have huval : e u = e a := by
    dsimp [u]
    split_ifs with hru
    · exact habval.symm
    · exact hminr.symm
  have hau : a < u := by
    dsimp [u]
    split_ifs with hru
    · exact hab
    · exact lt_of_le_of_ne hr.1 (Ne.symm hru)
  have hub : u ≤ b := by
    dsimp [u]
    split_ifs
    · exact le_rfl
    · exact hr.2
  have hu : IsLocalMin e u := by
    filter_upwards [Ioo_mem_nhds hau (hub.trans_lt hbc)] with z hz
    rcases le_total z b with hzb | hbz
    · calc
        e u = intervalMin e a b := huval.trans hmina.symm
        _ ≤ e z := intervalMin_le e a b (by rw [uIcc_of_le hab.le]; exact ⟨hz.1.le, hzb⟩)
    · calc
        e u = intervalMin e b c := by rw [hminb, huval, habval]
        _ ≤ e z := intervalMin_le e b c
          (by rw [uIcc_of_le hbc.le]; exact ⟨hbz, hz.2.le⟩)
  obtain ⟨r, hr, hminr⟩ := exists_intervalMin e c d
  rw [uIcc_of_le hcd.le] at hr
  rw [hminc] at hminr
  let v := if r = d then c else r
  have hvval : e v = e c := by
    dsimp [v]
    split_ifs with hrv
    · rfl
    · exact hminr.symm
  have hcv : c ≤ v := by
    dsimp [v]
    split_ifs
    · exact le_rfl
    · exact hr.1
  have hvd : v < d := by
    dsimp [v]
    split_ifs with hrv
    · exact hcd
    · exact lt_of_le_of_ne hr.2 hrv
  have hv : IsLocalMin e v := by
    filter_upwards [Ioo_mem_nhds (hbc.trans_le hcv) hvd] with z hz
    rcases le_total z c with hzc | hcz
    · calc
        e v = intervalMin e b c :=
          hvval.trans ((hacval.symm.trans habval).trans hminb.symm)
        _ ≤ e z := intervalMin_le e b c
          (by rw [uIcc_of_le hbc.le]; exact ⟨hz.1.le, hzc⟩)
    · calc
        e v = intervalMin e c d := hvval.trans hminc.symm
        _ ≤ e z := intervalMin_le e c d (by rw [uIcc_of_le hcd.le]; exact ⟨hcz, hz.2.le⟩)
  exact ⟨u, v, hau, hub, hcv, hvd, hu, hv, by rw [huval, hvval, hacval]⟩

private theorem degree_eq_one_root
    (e : C(unitInterval, ℝ)) (h0 : e 0 = 0) (h1 : e 1 = 0)
    (hpos : ∀ t : unitInterval, t ∈ Ioo 0 1 → 0 < e t) :
    degree (Coding.root e) = 1 := by
  have hnonneg : ∀ t : unitInterval, 0 ≤ e t := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [h0]
    rcases eq_or_ne t 1 with rfl | ht1
    · rw [h1]
    exact (hpos t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
      lt_of_le_of_ne t.2.2 ht1⟩).le
  have hroot : projection e 0 = projection e 1 := projection_zero_eq_one e hnonneg h0 h1
  have hnot : ∀ t ∈ Ioo (0 : unitInterval) 1, projection e t ≠ Coding.root e := by
    intro t ht heq
    have hd := dist_root_projection e hnonneg h0 t
    rw [heq, dist_self] at hd
    exact (ne_of_gt (hpos t ht)) hd.symm
  have hcover : projection e '' Ioo (0 : unitInterval) 1 =
      ({Coding.root e} : Set (Space e))ᶜ := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hnot t ht
    · intro hy
      obtain ⟨t, rfl⟩ := projection_surjective e y
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact hy rfl
      have ht1 : t ≠ 1 := by
        rintro rfl
        rw [Coding.root, ← hroot] at hy
        exact hy rfl
      exact ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩
  apply degree_eq_one_of_isConnected_compl
  rw [← hcover]
  refine ⟨?_, isPreconnected_Ioo.image _ (continuous_projection e).continuousOn⟩
  exact ⟨projection e ⟨1 / 2, by norm_num, by norm_num⟩,
    ⟨⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨by change (0 : ℝ) < 1 / 2; norm_num, by change (1 / 2 : ℝ) < 1; norm_num⟩, rfl⟩⟩

private theorem degree_le_encard_fibre_of_finite
    (e : C(unitInterval, ℝ)) (h0 : e 0 = 0) (h1 : e 1 = 0)
    (hnonneg : ∀ t : unitInterval, 0 ≤ e t) {x : Space e} (hx : x ≠ Coding.root e)
    (hfinite : (projection e ⁻¹' {x}).Finite) :
    degree x ≤ (projection e ⁻¹' {x}).encard := by
  classical
  let F := hfinite.toFinset
  let k := F.card
  let f : Fin k ↪o unitInterval := F.orderEmbOfFin rfl
  have hfS (i : Fin k) : projection e (f i) = x := by
    have hi : (f i : unitInterval) ∈ F := F.orderEmbOfFin_mem rfl i
    simpa [F] using hi
  have hf_interior (i : Fin k) : (f i : unitInterval) ∈ Ioo 0 1 := by
    have hi := hfS i
    have hi0 : (f i : unitInterval) ≠ 0 := by
      intro hi0
      apply hx
      change x = projection e 0
      rw [← hi, hi0]
    have hi1 : (f i : unitInterval) ≠ 1 := by
      intro hi1
      have hroot : projection e 1 = Coding.root e := by
        exact (projection_zero_eq_one e hnonneg h0 h1).symm
      rw [hi1] at hi
      rw [hroot] at hi
      exact hx hi.symm
    exact ⟨lt_of_le_of_ne (f i).2.1 (Ne.symm hi0), lt_of_le_of_ne (f i).2.2 hi1⟩
  have hFne : F.Nonempty := by
    obtain ⟨t, ht⟩ := projection_surjective e x
    exact ⟨t, by simpa [F] using ht⟩
  have hk : 0 < k := F.card_pos.mpr hFne
  let _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hf_image {z : unitInterval} (hz : z ∈ F) : ∃ i, f i = z := by
    have hz' : z ∈ Set.range (fun i => f i) := by
      rw [F.range_orderEmbOfFin rfl]
      exact hz
    exact hz'
  let last : Fin k := ⟨k - 1, by omega⟩
  let U : Fin k → Set (Space e) := fun i =>
    if hi : i.1 + 1 < k then
      projection e '' Ioo (f i) (f ⟨i.1 + 1, hi⟩)
    else
      projection e '' Ico 0 (f 0) ∪ projection e '' Ioc (f i) 1
  have hroot : projection e 0 = projection e 1 := projection_zero_eq_one e hnonneg h0 h1
  have hUpre : ∀ i, IsPreconnected (U i) := by
    intro i
    by_cases hi : i.1 + 1 < k
    · simp only [U, dite_eq_left hi]
      exact isPreconnected_Ioo.image _ (continuous_projection e).continuousOn
    · simp only [U, dite_eq_right hi]
      exact (isPreconnected_Ico.image _ (continuous_projection e).continuousOn).union'
        ⟨projection e 0, ⟨⟨0, ⟨le_rfl, (hf_interior 0).1⟩, rfl⟩,
          ⟨1, ⟨(hf_interior i).2, le_rfl⟩, hroot.symm⟩⟩⟩
        (isPreconnected_Ioc.image _ (continuous_projection e).continuousOn)
  have hUne : ∀ i, (U i).Nonempty := by
    intro i
    by_cases hi : i.1 + 1 < k
    · have hij : i < (⟨i.1 + 1, hi⟩ : Fin k) := by
        show i.1 < i.1 + 1
        omega
      obtain ⟨z, hz⟩ := Set.nonempty_Ioo.mpr ((F.orderEmbOfFin rfl).strictMono hij)
      exact ⟨projection e z, by simp only [U, dite_eq_left hi]; exact ⟨z, hz, rfl⟩⟩
    · exact ⟨projection e 0, by
        simp only [U, dite_eq_right hi]
        exact Or.inl ⟨0, ⟨le_rfl, (hf_interior 0).1⟩, rfl⟩⟩
  have hUS : ∀ i, U i ⊆ ({x} : Set (Space e))ᶜ := by
    intro i y hy
    change y ≠ x
    intro hyx
    by_cases hi : i.1 + 1 < k
    · simp only [U, dite_eq_left hi] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      rw [← hzy] at hyx
      have hzF : z ∈ F := by simpa [F] using hyx
      obtain ⟨j, hj⟩ := hf_image hzF
      rw [← hj] at hz
      have hij : i < j := ((F.orderEmbOfFin rfl).lt_iff_lt).mp hz.1
      have hji : j < (⟨i.1 + 1, hi⟩ : Fin k) :=
        ((F.orderEmbOfFin rfl).lt_iff_lt).mp hz.2
      have hij' : i.1 < j.1 := hij
      have hji' : j.1 < i.1 + 1 := hji
      omega
    · simp only [U, dite_eq_right hi] at hy
      rcases hy with ⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩
      · rw [← hzy] at hyx
        have hzF : z ∈ F := by simpa [F] using hyx
        obtain ⟨j, hj⟩ := hf_image hzF
        have hle : f 0 ≤ f j := (F.orderEmbOfFin rfl).monotone (Fin.zero_le j)
        rw [hj] at hle
        exact (not_lt_of_ge hle) hz.2
      · rw [← hzy] at hyx
        have hzF : z ∈ F := by simpa [F] using hyx
        obtain ⟨j, hj⟩ := hf_image hzF
        have hji : j ≤ i := by
          show j.1 ≤ i.1
          have hjbound := j.2
          have hibound := i.2
          omega
        have hle : f j ≤ f i := (F.orderEmbOfFin rfl).monotone hji
        rw [hj] at hle
        exact (not_lt_of_ge hle) hz.1
  have hcover : ⋃ i, U i = ({x} : Set (Space e))ᶜ := by
    apply Set.Subset.antisymm
    · exact iUnion_subset hUS
    · intro y hy
      obtain ⟨z, rfl⟩ := projection_surjective e y
      have hzF : z ∉ F := by
        intro hzF
        have hzx : projection e z = x := by simpa [F] using hzF
        exact hy hzx
      have hlast : ¬ last.1 + 1 < k := by dsimp [last]; omega
      by_cases hzfirst : z < f 0
      · refine mem_iUnion.mpr ⟨last, ?_⟩
        simp only [U, dite_eq_right hlast]
        exact Or.inl ⟨z, ⟨z.2.1, hzfirst⟩, rfl⟩
      by_cases hzlast : f last < z
      · refine mem_iUnion.mpr ⟨last, ?_⟩
        simp only [U, dite_eq_right hlast]
        exact Or.inr ⟨z, ⟨hzlast, z.2.2⟩, rfl⟩
      have hfirst : f 0 < z := by
        refine lt_of_le_of_ne (le_of_not_gt hzfirst) ?_
        intro heq
        apply hzF
        have hmem := F.orderEmbOfFin_mem rfl (0 : Fin k)
        rw [heq] at hmem
        exact hmem
      have hlast' : z < f last := by
        refine lt_of_le_of_ne (le_of_not_gt hzlast) ?_
        intro heq
        apply hzF
        have hmem := F.orderEmbOfFin_mem rfl last
        rw [← heq] at hmem
        exact hmem
      let I : Finset (Fin k) := Finset.univ.filter (fun i => f i < z)
      have h0I : (0 : Fin k) ∈ I := by simp [I, hfirst]
      let j : Fin k := I.max' ⟨0, h0I⟩
      have hjI : j ∈ I := I.max'_mem ⟨0, h0I⟩
      have hjz : f j < z := (Finset.mem_filter.mp hjI).2
      have hjsucc : j.1 + 1 < k := by
        by_contra hn
        have hlj : last ≤ j := by
          show last.1 ≤ j.1
          have hjbound := j.2
          dsimp [last]
          omega
        have hle : f last ≤ f j := (F.orderEmbOfFin rfl).monotone hlj
        exact (not_lt_of_ge hle) (hjz.trans hlast')
      let j' : Fin k := ⟨j.1 + 1, hjsucc⟩
      have hj'I : j' ∉ I := by
        intro hj'mem
        have hle := I.le_max' j' hj'mem
        have hle' : j'.1 ≤ j.1 := hle
        dsimp [j'] at hle'
        omega
      have hzj' : z < f j' := by
        have hnlt : ¬ f j' < z := by
          intro hlt
          exact hj'I (by simp [I, hlt])
        refine lt_of_le_of_ne (le_of_not_gt hnlt) ?_
        intro heq
        apply hzF
        have hmem := F.orderEmbOfFin_mem rfl j'
        rw [← heq] at hmem
        exact hmem
      refine mem_iUnion.mpr ⟨j, ?_⟩
      simp only [U, dite_eq_left hjsucc]
      exact ⟨z, ⟨hjz, hzj'⟩, rfl⟩
  have hcard := enatCard_components_le_of_isPreconnected_cover U hUpre hUne hUS hcover
  change ENat.card (ConnectedComponents ↥(({x} : Set (Space e))ᶜ)) ≤ _
  calc
    _ ≤ ENat.card (Fin k) := hcard
    _ = k := by simp [ENat.card_eq_coe_fintype_card]
    _ = (projection e ⁻¹' {x}).encard := by
      rw [hfinite.encard_eq_coe_toFinset_card]

private theorem encard_projection_fibre_le_three
    (e : C(unitInterval, ℝ))
    (hmin : ∀ ⦃s t : unitInterval⦄, s ∈ Ioo 0 1 → t ∈ Ioo 0 1 →
      IsLocalMin e s → IsLocalMin e t → e s = e t → s = t)
    (x : Space e) : (projection e ⁻¹' {x}).encard ≤ 3 := by
  classical
  by_contra hcard
  have h4 := Order.succ_le_of_lt (lt_of_not_ge hcard)
  norm_num at h4
  obtain ⟨g, hg, hginj⟩ := (le_encard_iff_exists_fin_injective
    (projection e ⁻¹' {x}) 4).mp h4
  let A : Finset unitInterval := Finset.univ.image g
  have hAcard : A.card = 4 := by
    simp [A, Finset.card_image_of_injective _ hginj]
  let f : Fin 4 ↪o unitInterval := A.orderEmbOfFin hAcard
  have hfproj (i : Fin 4) : projection e (f i) = x := by
    have hi : (f i : unitInterval) ∈ A := A.orderEmbOfFin_mem hAcard i
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hi
    rw [← hj]
    exact hg j
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  obtain ⟨u, v, hau, hub, hcv, hvd, hu, hv, huv⟩ :=
    distinct_localMin_of_four_projection e
      ((A.orderEmbOfFin hAcard).strictMono h01)
      ((A.orderEmbOfFin hAcard).strictMono h12)
      ((A.orderEmbOfFin hAcard).strictMono h23)
      ((hfproj 0).trans (hfproj 3).symm) ((hfproj 1).trans (hfproj 3).symm)
      ((hfproj 2).trans (hfproj 3).symm)
  have hui : u ∈ Ioo (0 : unitInterval) 1 :=
    ⟨(f 0).2.1.trans_lt hau, hub.trans_lt
      (((A.orderEmbOfFin hAcard).strictMono h12).trans
        (((A.orderEmbOfFin hAcard).strictMono h23).trans_le (f 3).2.2))⟩
  have hvi : v ∈ Ioo (0 : unitInterval) 1 :=
    ⟨(f 0).2.1.trans_lt (hau.trans_le (hub.trans
      (((A.orderEmbOfFin hAcard).strictMono h12).le.trans hcv))), hvd.trans_le (f 3).2.2⟩
  have heq := hmin hui hvi hu hv huv
  have hlt : u < v := hub.trans_lt
    (lt_of_lt_of_le ((A.orderEmbOfFin hAcard).strictMono h12) hcv)
  exact (ne_of_lt hlt) heq

end BGW.ContinuumTrees.Coding
