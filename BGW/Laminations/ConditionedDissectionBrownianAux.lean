/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.BrownianWalkApproximation
public import BGW.StableTrees.BrownianExcursion
import BGW.Laminations.BrownianWalkApproximationAux
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # First returns of continuous paths and the Brownian path law -/

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open BGW.Skorokhod
open scoped BGW.Laminations

namespace BGW.Laminations.ConditionedDissection

noncomputable section

private theorem leftLim_ofContinuous (f : C(unitInterval, ℝ)) (s : unitInterval) :
    Function.leftLim (ofContinuous (T := 1) f) s = f s := by
  exact f.continuous.continuousAt.continuousWithinAt.leftLim_eq

private theorem firstReturn_iff_continuous (f : C(unitInterval, ℝ)) {s t : unitInterval} :
    IsFirstReturn (ofContinuous (T := 1) f) s t ↔
      s < t ∧ f t = f s ∧ ∀ r ∈ Ioo s t, f s < f r := by
  rw [isFirstReturn_iff _ (fun u => (leftLim_ofContinuous f u).le), leftLim_ofContinuous]
  rfl

private theorem firstReturn_mem_continuous (f : C(unitInterval, ℝ)) {s t : unitInterval}
    (h : IsFirstReturn (ofContinuous (T := 1) f) s t) :
    (s, t) ∈ continuousChordRelation f := by
  obtain ⟨hst, heq, hmid⟩ := (firstReturn_iff_continuous f).mp h
  apply (ordered_chord_iff f hst.le).mpr
  refine ⟨heq.symm, fun u hu => ?_⟩
  rcases hu.1.lt_or_eq with hsu | rfl
  · rcases hu.2.lt_or_eq with hut | rfl
    · exact (hmid u ⟨hsu, hut⟩).le
    · exact heq.ge
  · exact le_rfl

private theorem exists_firstReturn_of_window (f : C(unitInterval, ℝ))
    {a b c d : unitInterval} (hab : a < b) (hbc : b ≤ c) (hcd : c < d) {L : ℝ}
    (ha : f a < L) (hd : f d < L) (hmid : ∀ u ∈ Icc b c, L < f u) :
    ∃ s ∈ Icc a b, ∃ t ∈ Icc c d, IsFirstReturn (ofContinuous (T := 1) f) s t := by
  let A := Icc a b ∩ {u | f u ≤ L}
  let D := Icc c d ∩ {u | f u ≤ L}
  have hclosed : IsClosed {u | f u ≤ L} := isClosed_le f.continuous continuous_const
  obtain ⟨s, hs, hmax⟩ := (isCompact_Icc.inter_right hclosed :
    IsCompact A).exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le, ha.le⟩ continuous_id.continuousOn
  obtain ⟨t, ht, hmin⟩ := (isCompact_Icc.inter_right hclosed :
    IsCompact D).exists_isMinOn ⟨d, right_mem_Icc.mpr hcd.le, hd.le⟩ continuous_id.continuousOn
  have hbs := hmid b (left_mem_Icc.mpr hbc)
  have hct := hmid c (right_mem_Icc.mpr hbc)
  have hsb : s < b := lt_of_le_of_ne hs.1.2 fun he => hbs.not_ge (he ▸ hs.2)
  have htc : c < t := lt_of_le_of_ne ht.1.1 fun he => hct.not_ge (he.symm ▸ ht.2)
  have hsL : f s = L := by
    apply hs.2.antisymm
    by_contra! h
    obtain ⟨v, hv, hfv⟩ := intermediate_value_Icc hsb.le f.continuous.continuousOn
      (show L ∈ Icc (f s) (f b) from ⟨h.le, hbs.le⟩)
    have hsv : s < v := lt_of_le_of_ne hv.1 fun he => h.ne ((congrArg f he).trans hfv)
    exact hsv.not_ge (hmax (show v ∈ A from ⟨⟨hs.1.1.trans hv.1, hv.2⟩, hfv.le⟩))
  have htL : f t = L := by
    apply ht.2.antisymm
    by_contra! h
    obtain ⟨v, hv, hfv⟩ := intermediate_value_Icc' htc.le f.continuous.continuousOn
      (show L ∈ Icc (f t) (f c) from ⟨h.le, hct.le⟩)
    have hvt : v < t := lt_of_le_of_ne hv.2 fun he => h.ne ((congrArg f he).symm.trans hfv)
    exact hvt.not_ge (hmin (show v ∈ D from ⟨⟨hv.1, hv.2.trans ht.1.2⟩, hfv.le⟩))
  refine ⟨s, hs.1, t, ht.1, (firstReturn_iff_continuous f).mpr
    ⟨hsb.trans (hbc.trans_lt htc), htL.trans hsL.symm, ?_⟩⟩
  intro u hu
  rw [hsL]
  by_contra! h
  by_cases hub : u ≤ b
  · exact hu.1.not_ge (hmax (show u ∈ A from ⟨⟨hs.1.1.trans hu.1.le, hub⟩, h⟩))
  by_cases hcu : c ≤ u
  · exact hu.2.not_ge (hmin (show u ∈ D from ⟨⟨hcu, hu.2.le.trans ht.1.2⟩, h⟩))
  exact (hmid u ⟨le_of_not_ge hub, le_of_not_ge hcu⟩).not_ge h

/-- First returns and the two root orientations generate the continuous compact coding. -/
public theorem continuous_coding_eq_firstReturns (f : C(unitInterval, ℝ))
    (hf : DistinctLocalMinima f) (hloop : f 0 = f 1) (hmin : ∀ t, f 0 ≤ f t) :
    cadlagCompacts (ofContinuous (T := 1) f) = continuousCompacts f := by
  let R := cadlagChordRelation (ofContinuous (T := 1) f)
  let E := insert ((0, 1) : unitInterval × unitInterval) (insert (1, 0) R)
  have hsub : E ⊆ continuousChordRelation f := by
    rintro ⟨s, t⟩ hp
    change (s, t) = (0, 1) ∨ (s, t) = (1, 0) ∨ (s, t) ∈ R at hp
    have hroot : ((0, 1) : unitInterval × unitInterval) ∈ continuousChordRelation f :=
      (ordered_chord_iff f zero_le_one).mpr ⟨hloop, fun u _ => hmin u⟩
    rcases hp with hp | hp | hp
    · rwa [hp]
    · rw [hp]
      exact (continuousChordRelation_symm f).mp hroot
    · change s = t ∨ IsFirstReturn _ s t ∨ IsFirstReturn _ t s at hp
      rcases hp with rfl | h | h
      · exact continuousChordRelation_refl f _
      · exact firstReturn_mem_continuous f h
      · exact (continuousChordRelation_symm f).mp (firstReturn_mem_continuous f h)
  have hdense : ApproximatesRelation (continuousChordRelation f) (fun _ => E) := by
    have hnear {s t : unitInterval} (hst : s < t) (hp : (s, t) ∈ continuousChordRelation f)
        {ε : ℝ} (hε : 0 < ε) :
        ∃ q ∈ E, dist (s, t) q < ε := by
      by_cases hroot : (s, t) = (0, 1)
      · exact ⟨(s, t), Or.inl hroot, by simpa⟩
      obtain ⟨a, b, c, d, hab, hbc, hcd, hs, ht, L, ha, hd, hmid⟩ :=
        chord_windows f hf hmin (fun u => hloop ▸ hmin u) hst hroot hp hε
      obtain ⟨u, hu, v, hv, huv⟩ := exists_firstReturn_of_window f hab hbc hcd ha hd hmid
      exact ⟨(u, v), Or.inr (Or.inr (Or.inr (Or.inl huv))), max_lt (hs u hu) (ht v hv)⟩
    rintro ⟨s, t⟩ hp ε hε
    apply Eventually.of_forall
    intro _
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact hnear hst hp hε
    · exact ⟨(s, s), Or.inr (Or.inr (Or.inl rfl)), by simpa⟩
    · obtain ⟨⟨v, u⟩, hq, hd⟩ := hnear hts ((continuousChordRelation_symm f).mp hp) hε
      have hdist := max_lt_iff.mp hd
      refine ⟨(u, v), ?_, max_lt hdist.2 hdist.1⟩
      change (v, u) = (0, 1) ∨ (v, u) = (1, 0) ∨ (v, u) ∈ R at hq
      rcases hq with hq | hq | hq
      · exact Or.inr (Or.inl (congrArg Prod.swap hq))
      · exact Or.inl (congrArg Prod.swap hq)
      · exact Or.inr (Or.inr ((cadlagChordRelation_symm _).mp hq))
  have hnonCross : NonCrossingFamily E :=
    fun _ hp _ hq => nonCrossingFamily_continuousChordRelation f hf _ (hsub hp) _ (hsub hq)
  have hlim := tendsto_codedCompactsOfRelation_of_maximal _ _ hdense
    (fun _ => hnonCross) (continuousCompacts_maximal f hloop hmin)
  have heq : codedCompactsOfRelation E = continuousCompacts f :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  have hchord01 : chord 0 1 = chord 0 0 := by simp [chord, ← boundaryPoint_zero_eq_one]
  have hchord10 : chord 1 0 = chord 0 0 := by simp [chord, ← boundaryPoint_zero_eq_one]
  have hraw : codedSet E = codedSet R := by
    ext z
    simp [E, codedSet, hchord01, hchord10]
  change codedCompactsOfRelation R = continuousCompacts f
  rw [← heq]
  exact NonemptyCompacts.ext (congrArg closure hraw.symm)


private theorem regular_smul (f : C(unitInterval, ℝ)) {c : ℝ}
    (hc : 0 < c) (hf : RegularLocalMinima f) : RegularLocalMinima (c • f) := by
  have hloc (t : unitInterval) : IsLocalMin (c • f) t ↔ IsLocalMin f t := by
    constructor <;> intro h
    · exact h.mono fun u hu => (mul_le_mul_iff_right₀ hc).mp hu
    · exact h.mono fun u hu => mul_le_mul_of_nonneg_left hu hc.le
  refine ⟨?_, ?_⟩
  · intro s t hs ht hsl htl he
    exact hf.1 hs ht ((hloc s).mp hsl) ((hloc t).mp htl) (mul_left_cancel₀ hc.ne' he)
  · intro a b hab
    obtain ⟨u, hu, hmin⟩ := hf.2 hab
    exact ⟨u, hu, (hloc u).mpr hmin⟩

private def brownianEmbed (f : C(unitInterval, ℝ)) : D 1 ℝ :=
  ofContinuous (T := 1) (Real.sqrt 2 • f)

private theorem measurableEmbedding_brownianEmbed : MeasurableEmbedding brownianEmbed := by
  apply Continuous.measurableEmbedding
  · exact lipschitzWith_one_ofContinuous.continuous.comp
      (continuous_id.const_smul (Real.sqrt 2))
  · intro f g h
    ext t
    exact mul_left_cancel₀ (by positivity : (Real.sqrt 2 : ℝ) ≠ 0)
      (congrArg (fun p : D 1 ℝ => p t) h)

/-- The Brownian endpoint admits a measurable recovery of the unscaled Vervaat path. -/
public theorem exists_brownian_path_section :
    ∃ g : D 1 ℝ → C(unitInterval, ℝ), Measurable g ∧
      Measure.map g (BGW.StableTrees.levyExcLaw 2 : Measure (D 1 ℝ)) =
        (BGW.ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)) ∧
      ∀ᵐ Z ∂(BGW.StableTrees.levyExcLaw 2 : Measure (D 1 ℝ)),
        Z = ofContinuous (T := 1) (Real.sqrt 2 • g Z) ∧ RegularLocalMinima (Real.sqrt 2 • g Z) ∧
        (Real.sqrt 2 • g Z) 0 = (Real.sqrt 2 • g Z) 1 ∧
        ∀ t, (Real.sqrt 2 • g Z) 0 ≤ (Real.sqrt 2 • g Z) t := by
  obtain ⟨g, hg, hleft⟩ := measurableEmbedding_brownianEmbed.exists_measurable_extend
    measurable_id (fun _ => inferInstance)
  refine ⟨g, hg, ?_, ?_⟩
  · rw [BGW.StableTrees.BrownianIdentification.levyExcLaw_two]
    change Measure.map g (Measure.map brownianEmbed _) = _
    rw [Measure.map_map hg measurableEmbedding_brownianEmbed.measurable, hleft, Measure.map_id]
  · rw [BGW.StableTrees.BrownianIdentification.levyExcLaw_two]
    change ∀ᵐ Z ∂Measure.map brownianEmbed (↑BGW.ContinuumTrees.VervaatBridge.law), _
    rw [ae_iff, measurableEmbedding_brownianEmbed.map_apply]
    apply ae_iff.mp
    have hgood : ∀ᵐ f ∂(BGW.ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)),
        f 0 = 0 ∧ f 1 = 0 ∧ ∀ t : unitInterval, 0 ≤ f t := by
      rw [BGW.ContinuumTrees.VervaatBridge.coe_law]
      have heval (t : unitInterval) : Continuous (fun f : C(unitInterval, ℝ) => f t) :=
        continuous_eval_const t
      have h0 : IsClosed {f : C(unitInterval, ℝ) | f 0 = 0} :=
        isClosed_eq (heval 0) continuous_const
      have h1 : IsClosed {f : C(unitInterval, ℝ) | f 1 = 0} :=
        isClosed_eq (heval 1) continuous_const
      have hp : IsClosed (⋂ t : unitInterval, {f : C(unitInterval, ℝ) | 0 ≤ f t}) :=
        isClosed_iInter fun t => isClosed_le continuous_const (heval t)
      have hm : MeasurableSet {f : C(unitInterval, ℝ) | f 0 = 0 ∧ f 1 = 0 ∧ ∀ t, 0 ≤ f t} := by
        convert (h0.inter (h1.inter hp)).measurableSet using 1
        ext f
        simp
      apply (ae_map_iff BGW.ContinuumTrees.VervaatBridge.measurable_path.aemeasurable hm).mpr
      exact Eventually.of_forall fun ω =>
        ⟨BGW.ContinuumTrees.VervaatBridge.path_zero ω,
          BGW.ContinuumTrees.VervaatBridge.path_one ω,
          BGW.ContinuumTrees.VervaatBridge.path_nonneg ω⟩
    filter_upwards [ae_regularLocalMinima_vervaatBridge, hgood] with f hf hgood
    have hf' : g (brownianEmbed f) = f := congrFun hleft f
    have hc : 0 < Real.sqrt 2 := by positivity
    rw [hf']
    refine ⟨rfl, regular_smul f hc hf, ?_, fun t => ?_⟩
    · simp [hgood.1, hgood.2.1]
    · simpa [hgood.1] using mul_nonneg hc.le (hgood.2.2 t)

/-- Almost-sure convergence of samples implies weak convergence of their compact laws. -/
public theorem tendsto_of_compact_sample_laws
    {Y : ℕ → unitInterval → NonemptyCompacts ClosedDisk}
    {V : unitInterval → NonemptyCompacts ClosedDisk}
    {P : ℕ → ProbabilityMeasure (NonemptyCompacts ClosedDisk)}
    {Q : ProbabilityMeasure (NonemptyCompacts ClosedDisk)}
    (hY : ∀ n, AEMeasurable (Y n) (volume : Measure unitInterval))
    (hV : AEMeasurable V (volume : Measure unitInterval))
    (hP : ∀ n, Measure.map (Y n) volume = (P n : Measure (NonemptyCompacts ClosedDisk)))
    (hQ : Measure.map V volume = (Q : Measure (NonemptyCompacts ClosedDisk)))
    (hconv : ∀ᵐ ω ∂(volume : Measure unitInterval), Tendsto (fun n => Y n ω) atTop (𝓝 (V ω))) :
    Tendsto P atTop (𝓝 Q) := by
  have heq (n : ℕ) : (⟨Measure.map (Y n) volume,
      inferInstance⟩ : ProbabilityMeasure _) = P n :=
    ProbabilityMeasure.toMeasure_injective (hP n)
  have heqQ : (⟨Measure.map V volume,
      inferInstance⟩ : ProbabilityMeasure _) = Q :=
    ProbabilityMeasure.toMeasure_injective hQ
  simpa only [heq, heqQ] using (tendstoInDistribution_of_ae_tendsto hY hV hconv).tendsto

end

end BGW.Laminations.ConditionedDissection
