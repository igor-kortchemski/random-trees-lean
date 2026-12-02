/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxAbstract
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRenewal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor

/-!
# Upper and lower characteristics for interpolation in real time

An age cell uses a wider open window to cover the time between two adjacent grid
points. The countable graph separant computes the bounds on that window.
-/

noncomputable section

open BGW.LocallyFinite Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

private def ageCell (d x : ℝ) : ℤ := ⌊x / d⌋

private def ageWindow (d : ℝ) (j : ℤ) : Set ℝ :=
  Ioo (((j : ℝ) - 2) * d) (((j : ℝ) + 3) * d)

private theorem le_ageCell {d : ℝ} (hd : 0 < d) (x : ℝ) :
    ((ageCell d x : ℤ) : ℝ) * d ≤ x :=
  (le_div_iff₀ hd).mp (Int.floor_le (x / d))

private theorem lt_ageCell {d : ℝ} (hd : 0 < d) (x : ℝ) :
    x < (((ageCell d x : ℤ) : ℝ) + 1) * d :=
  (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x / d))

private theorem ageCell_eq {d x : ℝ} (hd : 0 < d) {j : ℤ}
    (hl : (j : ℝ) * d ≤ x) (hu : x < ((j : ℝ) + 1) * d) : ageCell d x = j :=
  Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hd).mpr hl, (div_lt_iff₀ hd).mpr hu⟩

private theorem mem_ageWindow {d x y : ℝ} (hd : 0 < d) (hxy : |y - x| ≤ d) :
    y ∈ ageWindow d (ageCell d x) := by
  have hl := le_ageCell hd x
  have hu := lt_ageCell hd x
  obtain ⟨h₁, h₂⟩ := abs_le.mp hxy
  constructor <;> linarith [sub_mul ((ageCell d x : ℤ) : ℝ) 2 d,
    add_mul ((ageCell d x : ℤ) : ℝ) 3 d, add_mul ((ageCell d x : ℤ) : ℝ) 1 d]

private theorem dist_le_of_mem_ageWindow {d x y : ℝ} (hd : 0 < d)
    (hy : y ∈ ageWindow d (ageCell d x)) : dist y x ≤ 3 * d := by
  have h₁ := le_ageCell hd x
  have h₂ := lt_ageCell hd x
  rw [Real.dist_eq, abs_le]
  obtain ⟨h₃, h₄⟩ := hy
  constructor <;> linarith [sub_mul ((ageCell d x : ℤ) : ℝ) 2 d,
    add_mul ((ageCell d x : ℤ) : ℝ) 3 d, add_mul ((ageCell d x : ℤ) : ℝ) 1 d]

private def windowMark (upper : Bool) (S : Set ℝ) (V : (ℝ → ℝ) → ℝ)
    (d : ℝ) (j : ℤ) (f : ℝ → ℝ) : ℝ :=
  let q (a : S) := min (V f) (max 0 (f a))
  if upper then ⨆ a : S, if (a : ℝ) ∈ ageWindow d j then q a else 0
  else ⨅ a : S, if (a : ℝ) ∈ ageWindow d j then q a else V f

private theorem windowMark_bounds (upper : Bool) (S : Set ℝ) [Nonempty S]
    {V : (ℝ → ℝ) → ℝ} (hV : ∀ f, 0 ≤ V f) (d : ℝ) (j : ℤ) (f : ℝ → ℝ) :
    0 ≤ windowMark upper S V d j f ∧ windowMark upper S V d j f ≤ V f := by
  let lo (a : S) : ℝ := if (a : ℝ) ∈ ageWindow d j then min (V f) (max 0 (f a)) else 0
  let hi (a : S) : ℝ := if (a : ℝ) ∈ ageWindow d j then min (V f) (max 0 (f a)) else V f
  have hlo (a : S) : 0 ≤ lo a ∧ lo a ≤ V f := by
    unfold lo
    split_ifs
    · exact ⟨le_min (hV f) (le_max_left _ _), min_le_left _ _⟩
    · exact ⟨le_rfl, hV f⟩
  have hhi (a : S) : 0 ≤ hi a ∧ hi a ≤ V f := by
    unfold hi
    split_ifs
    · exact ⟨le_min (hV f) (le_max_left _ _), min_le_left _ _⟩
    · exact ⟨hV f, le_rfl⟩
  cases upper
  · change 0 ≤ iInf hi ∧ iInf hi ≤ V f
    let a : S := Classical.choice inferInstance
    exact ⟨le_ciInf fun v => (hhi v).1,
      (ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact (hhi v).1⟩ a).trans (hhi a).2⟩
  · change 0 ≤ iSup lo ∧ iSup lo ≤ V f
    let a : S := Classical.choice inferInstance
    exact ⟨(hlo a).1.trans (le_ciSup ⟨V f, by rintro _ ⟨v, rfl⟩; exact (hlo v).2⟩ a),
      ciSup_le fun v => (hlo v).2⟩

private def envelopeMark (upper : Bool) (S : Set ℝ) (V : (ℝ → ℝ) → ℝ)
    (d : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then 0 else windowMark upper S V d (ageCell d x) f

private theorem envelopeMark_bounds (upper : Bool) (S : Set ℝ) [Nonempty S]
    {V : (ℝ → ℝ) → ℝ} (hV : ∀ f, 0 ≤ V f) (d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    0 ≤ envelopeMark upper S V d f x ∧ envelopeMark upper S V d f x ≤ V f := by
  unfold envelopeMark
  split_ifs
  · exact ⟨le_rfl, hV f⟩
  · exact windowMark_bounds upper S hV d _ f

private theorem measurable_windowMark (upper : Bool) (S : Set ℝ) [Countable S]
    {V : (ℝ → ℝ) → ℝ} (hV : Measurable V) (d : ℝ) (j : ℤ) :
    Measurable (windowMark upper S V d j) := by
  unfold windowMark
  cases upper
  · apply Measurable.iInf
    intro a
    by_cases h : (a : ℝ) ∈ ageWindow d j
    · simpa only [ite_eq_left h] using hV.min (measurable_const.max (measurable_pi_apply (a : ℝ)))
    · simpa only [ite_eq_right h] using hV
  · apply Measurable.iSup
    intro a
    by_cases h : (a : ℝ) ∈ ageWindow d j
    · simpa only [ite_eq_left h] using hV.min (measurable_const.max (measurable_pi_apply (a : ℝ)))
    · simpa only [ite_eq_right h] using (measurable_const (a := (0 : ℝ)))

private theorem measurable_uncurry_windowMark (upper : Bool) (S : Set ℝ) [Countable S]
    {V : (ℝ → ℝ) → ℝ} (hV : Measurable V) (d : ℝ) :
    Measurable (fun p : ℤ × (ℝ → ℝ) => windowMark upper S V d p.1 p.2) := by
  apply measurable_from_prod_countable_right
  exact measurable_windowMark upper S hV d

private theorem measurable_envelopeMark (upper : Bool) (S : Set ℝ) [Countable S]
    {V : (ℝ → ℝ) → ℝ} (hV : Measurable V) (d : ℝ) :
    Measurable (fun p : (ℝ → ℝ) × ℝ => envelopeMark upper S V d p.1 p.2) := by
  let J (p : (ℝ → ℝ) × ℝ) := (ageCell d p.2, p.1)
  have hj : Measurable J := (Int.measurable_floor.comp
    (measurable_snd.div_const d)).prodMk measurable_fst
  let W (p : (ℝ → ℝ) × ℝ) := windowMark upper S V d (J p).1 (J p).2
  have hw : Measurable W := (measurable_uncurry_windowMark upper S hV d).comp hj
  have hz : Measurable (fun _ : (ℝ → ℝ) × ℝ => (0 : ℝ)) := measurable_const
  have hneg : MeasurableSet {p : (ℝ → ℝ) × ℝ | p.2 < 0} :=
    measurableSet_lt measurable_snd measurable_const
  exact @Measurable.ite ((ℝ → ℝ) × ℝ) ℝ (fun _ => 0) W _ _ (fun p => p.2 < 0)
    (fun p => Classical.propDecidable (p.2 < 0)) hneg hz hw

private theorem envelopeMark_eventually_right (upper : Bool) (S : Set ℝ) (V : (ℝ → ℝ) → ℝ)
    {d : ℝ} (hd : 0 < d) (f : ℝ → ℝ) (x : ℝ) :
    ∀ᶠ y in 𝓝[>] x, envelopeMark upper S V d f y = envelopeMark upper S V d f x := by
  by_cases hx : x < 0
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with y hy
    simp [envelopeMark, (show y < 0 from hy), hx]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_ageCell hd x))]
    with y hy htop
  have hxy : x < y := hy
  have hc := ageCell_eq hd ((le_ageCell hd x).trans hxy.le) htop
  simp [envelopeMark, hx, not_lt.mpr ((le_of_not_gt hx).trans hxy.le), hc]

private theorem envelopeMark_dPath (upper : Bool) (S : Set ℝ) (V : (ℝ → ℝ) → ℝ)
    {d : ℝ} (hd : 0 < d) (f : ℝ → ℝ) :
    DPath (envelopeMark upper S V d f) := by
  apply (dPath_iff _).2
  intro x
  refine ⟨?_, ⟨_, tendsto_const_nhds.congr' ((envelopeMark_eventually_right upper S V hd f x).mono
    fun _ h => h.symm)⟩⟩
  by_cases hx : x ≤ 0
  · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (ite_eq_left ((show y < x from hy).trans_le hx)).symm
  let j := ageCell d x
  have hx₀ : 0 < x := lt_of_not_ge hx
  by_cases hb : (j : ℝ) * d < x
  · refine ⟨windowMark upper S V d j f, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx₀),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb)] with y hy hy₀ hyb
    have hc := ageCell_eq hd hyb.le ((show y < x from hy).trans (lt_ageCell hd x))
    simp [envelopeMark, not_lt.mpr hy₀.le, hc]
  have he : (j : ℝ) * d = x := le_antisymm (le_ageCell hd x) (le_of_not_gt hb)
  refine ⟨windowMark upper S V d (j - 1) f, tendsto_const_nhds.congr' ?_⟩
  have hh : (((j - 1 : ℤ) : ℝ) * d) < x := by push_cast; rw [← he]; linarith
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx₀),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hh)] with y hy hy₀ hyb
  have htop : y < (((j - 1 : ℤ) : ℝ) + 1) * d := by
    push_cast
    simpa [he] using (show y < x from hy)
  have hc := ageCell_eq hd hyb.le htop
  simp [envelopeMark, not_lt.mpr hy₀.le, hc]

private theorem envelopeMark_separable (upper : Bool) (S : Set ℝ) (V : (ℝ → ℝ) → ℝ)
    {d : ℝ} (hd : 0 < d) (f : ℝ → ℝ) {D : Set ℝ} (hD : Dense D) :
    SeparableOn D (envelopeMark upper S V d f) := by
  apply (separableOn_iff _ _).2
  intro x
  have hfreq : ∃ᶠ y in 𝓝[>] x, y ∈ D := by
    rw [frequently_nhdsWithin_iff]
    have hx : x ∈ closure (Ioi x) := by rw [closure_Ioi]; exact le_rfl
    have hsub : Ioi x ⊆ closure (D ∩ Ioi x) := by
      simpa only [inter_comm (Ioi x)] using hD.open_subset_closure_inter (isOpen_Ioi (a := x))
    exact mem_closure_iff_frequently.mp (closure_minimal hsub isClosed_closure hx)
  obtain ⟨a, ha, haD⟩ := exists_seq_forall_of_frequently hfreq
  exact ⟨a, haD, ha.mono_right nhdsWithin_le_nhds,
    tendsto_const_nhds.congr' ((ha.eventually
      (envelopeMark_eventually_right upper S V hd f x)).mono fun _ h => h.symm)⟩

private theorem windowMark_le_bounds {S : Set ℝ} {V : (ℝ → ℝ) → ℝ}
    {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ V f)
    {d : ℝ} {j : ℤ} {y : ℝ} (hsep : SeparableOn S f) (hy : y ∈ ageWindow d j) :
    windowMark false S V d j f ≤ f y ∧ f y ≤ windowMark true S V d j f := by
  obtain ⟨a, ha, hya, hfa⟩ := (separableOn_iff _ _).mp hsep y
  have he := hya.eventually ((isOpen_Ioo : IsOpen (ageWindow d j)).mem_nhds hy)
  have hlo : ∀ᶠ k in atTop, windowMark false S V d j f ≤ f (a k) := by
    filter_upwards [he] with k hk
    change a k ∈ ageWindow d j at hk
    unfold windowMark
    simp only [Bool.false_eq_true, ite_false]
    have h := ciInf_le (f := fun q : S => if (q : ℝ) ∈ ageWindow d j
      then min (V f) (max 0 (f q)) else V f)
      (show BddBelow _ from ⟨0, by
        rintro _ ⟨q, rfl⟩
        dsimp only
        split_ifs
        · exact le_min ((hf 0).1.trans (hf 0).2) (le_max_left _ _)
        · exact (hf 0).1.trans (hf 0).2⟩) ⟨a k, ha k⟩
    simpa only [ite_eq_left hk, max_eq_right (hf (a k)).1, min_eq_right (hf (a k)).2] using h
  have hhi : ∀ᶠ k in atTop, f (a k) ≤ windowMark true S V d j f := by
    filter_upwards [he] with k hk
    change a k ∈ ageWindow d j at hk
    unfold windowMark
    simp only [ite_true]
    have h := le_ciSup (f := fun q : S => if (q : ℝ) ∈ ageWindow d j
      then min (V f) (max 0 (f q)) else 0)
      (show BddAbove _ from ⟨V f, by
        rintro _ ⟨q, rfl⟩
        dsimp only
        split_ifs
        · exact min_le_left _ _
        · exact (hf 0).1.trans (hf 0).2⟩) ⟨a k, ha k⟩
    simpa only [ite_eq_left hk, max_eq_right (hf (a k)).1, min_eq_right (hf (a k)).2] using h
  exact ⟨ge_of_tendsto hfa hlo, le_of_tendsto hfa hhi⟩

private theorem tendsto_envelopeMark (upper : Bool) {S : Set ℝ} [Nonempty S]
    {V : (ℝ → ℝ) → ℝ} {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ V f)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hsep : SeparableOn S f) {x : ℝ} (hx : 0 < x) (hc : ContinuousAt f x) :
    Tendsto (fun n => envelopeMark upper S V (d n) f x) atTop (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually (Metric.ball_mem_nhds (f x) (half_pos hε)))
  filter_upwards [hd₀.eventually (Iio_mem_nhds (show 0 < δ / 3 by positivity))] with n hn
  have hj (y : ℝ) (hy : y ∈ ageWindow (d n) (ageCell (d n) x)) :
      |f y - f x| < ε / 2 := by
    rw [← Real.dist_eq]
    exact hball ((dist_le_of_mem_ageWindow (hd n) hy).trans_lt (by linarith))
  have hle := windowMark_le_bounds hf hsep (mem_ageWindow (hd n)
    (x := x) (y := x) (by simpa using (hd n).le))
  rw [Real.dist_eq, envelopeMark, ite_eq_right (not_lt_of_ge hx.le)]
  cases upper
  · have hlow : f x - ε / 2 ≤ windowMark false S V (d n) (ageCell (d n) x) f := by
      change _ ≤ iInf _
      apply le_ciInf
      intro y
      by_cases hy : (y : ℝ) ∈ ageWindow (d n) (ageCell (d n) x)
      · simp only [ite_eq_left hy, max_eq_right (hf y).1, min_eq_right (hf y).2]
        linarith [(abs_lt.mp (hj y hy)).1]
      · rw [ite_eq_right hy]
        linarith [(hf x).2]
    apply abs_lt.mpr
    exact ⟨by linarith, by linarith [hle.1]⟩
  · have hhigh : windowMark true S V (d n) (ageCell (d n) x) f ≤ f x + ε / 2 := by
      change iSup _ ≤ _
      apply ciSup_le
      intro y
      by_cases hy : (y : ℝ) ∈ ageWindow (d n) (ageCell (d n) x)
      · simp only [ite_eq_left hy, max_eq_right (hf y).1, min_eq_right (hf y).2]
        linarith [(abs_lt.mp (hj y hy)).2]
      · rw [ite_eq_right hy]
        linarith [(hf x).1]
    apply abs_lt.mpr
    exact ⟨by linarith [hle.2], by linarith⟩

variable {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)

private theorem time_envelope_regular (χ : AddressedReproduction.Characteristic Ω)
    (hχ : M.RegularCharacteristic χ) {S : Set ℝ} [Countable S] [Nonempty S] (hSc : S.Countable)
    (hSd : Dense S) {V : (ℝ → ℝ) → ℝ} (hVm : Measurable V) (hV : ∀ f, 0 ≤ V f)
    (hVi : Integrable (fun ω => V (χ ω [])) M.law) (upper : Bool) {d : ℝ} (hd : 0 < d) :
    M.RegularCharacteristic (fun ω u => envelopeMark upper S V d (χ ω u)) := by
  have h := (regularCharacteristic_iff M χ).mp hχ
  let H := envelopeMark upper S V d
  have hm := measurable_envelopeMark upper S hVm d
  have hH : Measurable H := Measurable.of_eval fun x =>
    hm.comp (measurable_id.prodMk measurable_const)
  let F (p : Reproduction × (ℝ → ℝ)) : Reproduction × (ℝ → ℝ) := (p.1, H p.2)
  have hF : Measurable F := measurable_fst.prodMk (hH.comp measurable_snd)
  apply (regularCharacteristic_iff M _).mpr
  refine ⟨fun ω u t => (envelopeMark_bounds upper S hV d (χ ω u) t).1,
    fun ω u t ht => ite_eq_left ht,
    fun u => hm.comp (((measurable_snd.comp (h.2.2.2.1 u)).comp measurable_fst).prodMk
      measurable_snd),
    fun u => hF.comp (h.2.2.2.1 u),
    h.2.2.2.2.1.comp (fun _ => F) (fun _ => hF), ?_,
    ae_of_all _ fun ω u => envelopeMark_dPath upper S V hd (χ ω u),
    (separable_iff _).mpr ⟨S, hSc, hSd, ae_of_all _ fun ω u =>
      envelopeMark_separable upper S V hd (χ ω u) hSd⟩, ?_⟩
  · apply (sameJointLaw_iff M _).mpr
    intro u
    change M.law.map (F ∘ fun ω => (M.reproduction u ω, χ ω u)) =
      M.law.map (F ∘ fun ω => (M.reproduction [] ω, χ ω []))
    rw [← Measure.map_map hF (h.2.2.2.1 u), ← Measure.map_map hF (h.2.2.2.1 []),
      (sameJointLaw_iff M χ).mp h.2.2.2.2.2.1 u]
  · refine ne_top_of_le_ne_top ((lintegral_ofReal_ne_top_iff_integrable hVi.aestronglyMeasurable
      (ae_of_all _ fun _ => hV _)).mpr hVi) (lintegral_mono ?_)
    intro ω
    rw [characteristicEnvelope_eq]
    exact iSup_le fun t => ENNReal.ofReal_le_ofReal
      (envelopeMark_bounds upper S hV d (χ ω []) t).2

private theorem tendsto_discountedExpectation_envelope [IsProbabilityMeasure M.law]
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    {S : Set ℝ} [Countable S] [Nonempty S] (hsep : ∀ᵐ ω ∂M.law, ∀ u, SeparableOn S (χ ω u))
    {V : (ℝ → ℝ) → ℝ} (hVm : Measurable V) (hV : ∀ f, 0 ≤ V f)
    (hVi : Integrable (fun ω => V (χ ω [])) M.law)
    (hVb : ∀ᵐ ω ∂M.law, ∀ u t, χ ω u t ≤ V (χ ω u))
    (upper : Bool) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => M.discountedExpectation (fun ω u => envelopeMark upper S V (d n) (χ ω u)))
      atTop (𝓝 (M.discountedExpectation χ)) := by
  have h := (regularCharacteristic_iff M χ).mp hχ
  let Q := volume.restrict (Ioi (0 : ℝ))
  let W (ω : Ω) := V (χ ω [])
  let m (n : ℕ) (p : Ω × ℝ) := envelopeMark upper S V (d n) (χ p.1 []) p.2
  let f (p : Ω × ℝ) := χ p.1 [] p.2
  have hme (n : ℕ) : Measurable (m n) :=
    (measurable_envelopeMark upper S hVm (d n)).comp
      (((measurable_snd.comp (h.2.2.2.1 [])).comp measurable_fst).prodMk measurable_snd)
  have hmeas : MeasurableSet {p : Ω × ℝ |
      Tendsto (fun n => m n p) atTop (𝓝 (f p))} := measurableSet_tendsto_fun hme (h.2.2.1 [])
  have hlim : ∀ᵐ x ∂Q, ∀ᵐ ω ∂M.law,
      Tendsto (fun n => m n (ω, x)) atTop (𝓝 (f (ω, x))) := by
    apply (Measure.ae_ae_comm hmeas).1
    filter_upwards [hsep, h.2.2.2.2.2.2.1, hVb] with ω hs hD hv
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      (countable_dPath_discontinuities (hD [])).ae_notMem Q] with x hx hcont
    exact tendsto_envelopeMark upper (fun t => ⟨h.1 ω [] t, hv [] t⟩) hd hd₀ (hs []) hx
      (not_not.mp hcont)
  simp_rw [M.discountedExpectation_eq]
  have houter (n : ℕ) :
      Measurable (fun x => Real.exp (-x) * ∫ ω, m n (ω, x) ∂M.law) :=
    measurable_id.neg.exp.mul ((hme n).stronglyMeasurable.integral_prod_left'
      (μ := M.law)).measurable
  have hW : 0 ≤ ∫ ω, W ω ∂M.law := integral_nonneg fun _ => hV _
  refine tendsto_integral_of_dominated_convergence
    (fun x => Real.exp (-x) * (∫ ω, W ω ∂M.law)) (fun n => (houter n).aestronglyMeasurable)
    ((integrableOn_exp_neg_Ioi 0).mul_const _) (fun n => ae_of_all _ fun x => ?_) ?_
  · have hle (ω : Ω) : 0 ≤ m n (ω, x) ∧ m n (ω, x) ≤ W ω :=
      envelopeMark_bounds upper S hV (d n) (χ ω []) x
    have hmi : Integrable (fun ω => m n (ω, x)) M.law :=
      hVi.mono' ((hme n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs, abs_of_nonneg (hle ω).1] using (hle ω).2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _)
      (integral_nonneg fun ω => (hle ω).1))]
    exact mul_le_mul_of_nonneg_left (integral_mono hmi hVi fun ω => (hle ω).2) (Real.exp_nonneg _)
  · filter_upwards [hlim] with x hx
    refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence W
      (fun n => ((hme n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      hVi (fun n => ae_of_all _ fun ω => ?_) hx)
    obtain ⟨hn, hb⟩ := envelopeMark_bounds upper S hV (d n) (χ ω []) x
    simpa [Real.norm_eq_abs, abs_of_nonneg hn] using hb

/-- Construct regular upper and lower characteristics whose discounted expectations tend to
the original one. Applying these path transforms preserves the chronological sampling law. -/
public theorem exists_characteristic_time_envelopes [IsProbabilityMeasure M.law]
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0)) :
    ∃ H : Bool → ℕ → (ℝ → ℝ) → ℝ → ℝ,
      (∀ b n, Measurable (H b n)) ∧
      (∀ b n, M.RegularCharacteristic (fun ω u => H b n (χ ω u))) ∧
      (∀ b, Tendsto (fun n => M.discountedExpectation (fun ω u => H b n (χ ω u)))
        atTop (𝓝 (M.discountedExpectation χ))) ∧
      ∀ᵐ ω ∂M.law, ∀ n u x y, |y - x| ≤ d n →
        H false n (χ ω u) x ≤ χ ω u y ∧
          (y ≤ x → χ ω u y ≤ H true n (χ ω u) x) := by
  have h := (regularCharacteristic_iff M χ).mp hχ
  obtain ⟨S, hS, hSd, hs⟩ := (separable_iff χ).mp h.2.2.2.2.2.2.2.1
  let _ : Countable S := hS.to_subtype
  let _ : Nonempty S := hSd.nonempty.to_subtype
  obtain ⟨V, hVm, hV, hVi, hVb⟩ := exists_measurable_markEnvelope M χ hχ
  refine ⟨fun b n => envelopeMark b S V (d n),
    fun b n => Measurable.of_eval fun x =>
      (measurable_envelopeMark b S hVm (d n)).comp (measurable_id.prodMk measurable_const),
    fun b n => time_envelope_regular M χ hχ hS hSd hVm hV hVi b (hd n),
    fun b => tendsto_discountedExpectation_envelope M χ hχ hs hVm hV hVi hVb b hd hd₀, ?_⟩
  filter_upwards [hs, hVb] with ω hω hv n u x y hy
  by_cases hx : x < 0
  · simp only [envelopeMark, ite_eq_left hx]
    exact ⟨h.1 ω u y, fun hxy => (h.2.1 ω u y (hxy.trans_lt hx)).le⟩
  obtain ⟨hl, hh⟩ := windowMark_le_bounds (fun t => ⟨h.1 ω u t, hv u t⟩)
    (hω u) (mem_ageWindow (hd n) hy)
  simpa only [envelopeMark, ite_eq_right hx] using And.intro hl (fun _ : y ≤ x => hh)

/-- Keep just the values at ages up to the cutoff, including the endpoint. -/
@[expose] public def cutoffMark (A : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ A then f x else 0

/-- The deterministic cutoff is a measurable transformation of the sampled mark. -/
public theorem measurable_cutoffMark (A : ℝ) : Measurable (cutoffMark A) := by
  apply Measurable.of_eval
  intro x
  by_cases h : x ≤ A
  · simpa only [cutoffMark, ite_eq_left h] using measurable_pi_apply x
  · simpa only [cutoffMark, ite_eq_right h] using (measurable_const (a := (0 : ℝ)))

private theorem cutoffMark_dPath (A : ℝ) {f : ℝ → ℝ} (hf : DPath f) :
    DPath (cutoffMark A f) := by
  apply (dPath_iff _).mpr
  intro x
  obtain ⟨⟨l, hl⟩, r, hr⟩ := (dPath_iff f).mp hf x
  constructor
  · by_cases hx : x ≤ A
    · refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (ite_eq_left ((show y < x from hy).le.trans hx)).symm
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge hx))] with y hy
      exact (ite_eq_right (not_le_of_gt (show A < y from hy))).symm
  · by_cases hx : x < A
    · refine ⟨r, hr.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with y hy
      exact (ite_eq_left (show y < A from hy).le).symm
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (ite_eq_right (not_le_of_gt ((le_of_not_gt hx).trans_lt (show x < y from hy)))).symm

private theorem cutoffMark_separable (A : ℝ) {S : Set ℝ} {f : ℝ → ℝ}
    (hf : SeparableOn S f) : SeparableOn (insert A S) (cutoffMark A f) := by
  apply (separableOn_iff _ _).mpr
  intro x
  by_cases hx : x = A
  · subst x
    exact ⟨fun _ => A, fun _ => mem_insert _ _, tendsto_const_nhds, tendsto_const_nhds⟩
  obtain ⟨a, ha, ht, hf⟩ := (separableOn_iff _ _).mp hf x
  refine ⟨a, fun n => mem_insert_of_mem _ (ha n), ht, ?_⟩
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [cutoffMark, ite_eq_left hlt.le]
    apply hf.congr'
    filter_upwards [ht.eventually (Iio_mem_nhds hlt)] with n hn
    exact (ite_eq_left (show a n < A from hn).le).symm
  · rw [cutoffMark, ite_eq_right hgt.not_ge]
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (Ioi_mem_nhds hgt)] with n hn
    exact (ite_eq_right (show A < a n from hn).not_ge).symm

/-- A finite age cutoff preserves characteristic regularity. -/
public theorem regular_cutoffMark (χ : AddressedReproduction.Characteristic Ω)
    (hχ : M.RegularCharacteristic χ) (A : ℝ) :
    M.RegularCharacteristic (fun ω u => cutoffMark A (χ ω u)) := by
  have h := (regularCharacteristic_iff M χ).mp hχ
  obtain ⟨S, hSc, hSd, hs⟩ := (separable_iff χ).mp h.2.2.2.2.2.2.2.1
  let F (p : Reproduction × (ℝ → ℝ)) := (p.1, cutoffMark A p.2)
  have hF : Measurable F := measurable_fst.prodMk ((measurable_cutoffMark A).comp measurable_snd)
  apply (regularCharacteristic_iff M _).mpr
  refine ⟨fun ω u x => by
      unfold cutoffMark
      split_ifs
      · exact h.1 ω u x
      · exact le_rfl,
    fun ω u x hx => by
      unfold cutoffMark
      split_ifs
      · exact h.2.1 ω u x hx
      · rfl,
    fun u => (h.2.2.1 u).ite (measurableSet_le measurable_snd measurable_const) measurable_const,
    fun u => hF.comp (h.2.2.2.1 u), h.2.2.2.2.1.comp (fun _ => F) (fun _ => hF), ?_,
    h.2.2.2.2.2.2.1.mono (fun _ hω u => cutoffMark_dPath A (hω u)),
    (separable_iff _).mpr ⟨insert A S, hSc.insert _, hSd.mono (subset_insert _ _),
      hs.mono fun _ hω u => cutoffMark_separable A (hω u)⟩, ?_⟩
  · apply (sameJointLaw_iff M _).mpr
    intro u
    change M.law.map (F ∘ fun ω => (M.reproduction u ω, χ ω u)) =
      M.law.map (F ∘ fun ω => (M.reproduction [] ω, χ ω []))
    rw [← Measure.map_map hF (h.2.2.2.1 u), ← Measure.map_map hF (h.2.2.2.1 []),
      (sameJointLaw_iff M χ).mp h.2.2.2.2.2.1 u]
  · refine ne_top_of_le_ne_top h.2.2.2.2.2.2.2.2 (lintegral_mono fun ω => ?_)
    rw [characteristicEnvelope_eq, characteristicEnvelope_eq]
    refine iSup_le fun x => le_iSup_of_le x (ENNReal.ofReal_le_ofReal ?_)
    unfold cutoffMark
    split_ifs
    · rfl
    · exact h.1 ω [] x

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
