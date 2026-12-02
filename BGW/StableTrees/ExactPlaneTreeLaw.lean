/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.FiniteTreeDecode
public import BGW.StableTrees.VervaatIto
public import BGW.StableTrees.ExactContourJoint
public import BGW.StableTrees.DiscreteBridgeBasic
public import BGW.StableTrees.DiscreteForestTreeLaws
public import BGW.Tree.Height
public import BGW.Skorokhod.VervaatStep

/-!
# Exact-size plane-tree law and its limits

Decoding the exact-size locally finite tree law gives a plane-tree law with an exact walk-law
bridge and tight normalized heights along admissible sizes.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical NNReal ENNReal
open BGW.Skorokhod BGW.StableTrees

attribute [local instance] planeTreeMeasurableSpace

namespace BGW.Looptrees
open BGW.PlaneTree BGW.StableTrees.DiscreteForest

private theorem ae_exactTreeLaw_finite {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n) :
    ∀ᵐ τ ∂(exactTreeLaw μ n : Measure LocallyFinite.Tree),
      LocallyFinite.FiniteVertices τ := by
  rw [exactTreeLaw_toMeasure μ n hn]
  filter_upwards [ae_cond_mem (LocallyFinite.measurableSet_sizeEvent n)] with τ hτ
  exact hτ.1

/-- Exact-size law is supported on the finite carrier and retains vertex size;
[CurienKortchemski2014], thm:continuity l. 993–1000. -/
theorem ae_exactTreeLaw_finite_size {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n) :
    ∀ᵐ τ ∂(exactTreeLaw μ n : Measure LocallyFinite.Tree),
      LocallyFinite.FiniteVertices τ ∧ (finiteTreeOrLeaf τ).size = n := by
  rw [exactTreeLaw_toMeasure μ n hn]
  filter_upwards [ae_cond_mem (LocallyFinite.measurableSet_sizeEvent n)] with τ hτ
  obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ.1
  have ht : t.size = n := (LocallyFinite.toLocallyFinite_mem_sizeEvent_iff t n).mp hτ
  exact ⟨t.finiteVertices_toLocallyFinite, by rw [finiteTreeOrLeaf_toLocallyFinite, ht]⟩

/-- Genuine plane-tree transport of the existing exactTreeLaw;
[CurienKortchemski2014], thm:continuity l. 993–1000, cor:discretencstable l. 1156–1163. -/
def exactPlaneTreeLaw (μ : PMF ℕ) (n : ℕ) : ProbabilityMeasure PlaneTree :=
  (exactTreeLaw μ n).map finiteTreeOrLeaf

/-- Path-law bridge through finite decoding to the proved exactWalkLaw;
[CurienKortchemski2014], thm:continuity (i) l. 995–998; DiscreteBridgeBasic l. 248,299. -/
theorem map_stepPath_exactPlaneTreeLaw {μ : PMF ℕ} {B : ℕ → ℝ} {n : ℕ}
    (hn : Admissible μ n) :
    (exactPlaneTreeLaw μ n).map (fun τ => stepPath τ.increments (B n)) =
      BGW.StableTrees.DiscreteBridge.exactWalkLaw μ B n hn := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun τ : PlaneTree => stepPath τ.increments (B n))
    (Measure.map finiteTreeOrLeaf (exactTreeLaw μ n : Measure LocallyFinite.Tree)) = _
  rw [Measure.map_map measurable_from_top measurable_finiteTreeOrLeaf]
  calc
    _ = (exactTreeLaw μ n : Measure LocallyFinite.Tree).map
        (BGW.StableTrees.DiscreteBridge.treePath B n) := by
      apply Measure.map_congr
      filter_upwards [ae_exactTreeLaw_finite hn] with τ hτ
      simp only [Function.comp_apply, finiteTreeOrLeaf,
        BGW.StableTrees.DiscreteBridge.treePath, dite_eq_left hτ]
    _ = _ := BGW.StableTrees.DiscreteBridge.map_treePath_exactTreeLaw hn

private theorem admissible_pos {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n) : 0 < n := by
  by_contra hn0
  have hz : n = 0 := by omega
  exact hn (by simp [hz, LocallyFinite.sizeEvent_zero])

/-- Positivity needed for the actual ScaledMetric type: admissibility excludes
size zero, so StableDomain.pos applies. [CurienKortchemski2014], thm:continuity l. 993–998. -/
theorem norming_pos_of_admissible {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) {n : ℕ} (hn : Admissible μ n) : 0 < B n := by
  exact h.pos n (admissible_pos hn)

/-- Exact vertex-conditioned input (i), from VervaatIto using the same μ,B,q;
no additional aperiodicity premise. [CurienKortchemski2014], thm:continuity l. 995–998. -/
theorem tendsto_exactPlaneTree_stepPath {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => (exactPlaneTreeLaw μ (q k)).map
      (fun τ => stepPath τ.increments (B (q k)))) atTop (𝓝 (levyExcLaw θ)) := by
  let w : BGW.StableTrees.VervaatIto.DiscreteWitness θ := ⟨μ, B, h, q, hqtop, hq⟩
  have hlim := BGW.StableTrees.VervaatIto.tendsto_exactWalkLaw_vervaatImage
    ⟨h.alpha_mem.1, h.alpha_mem.2⟩ w
  rw [BGW.StableTrees.VervaatIto.vervaatImage_eq_levyExcLaw
    ⟨h.alpha_mem.1, h.alpha_mem.2⟩] at hlim
  apply hlim.congr'
  filter_upwards with k
  exact (map_stepPath_exactPlaneTreeLaw (hq k)).symm

private theorem treeHeight_eq_height_max (t : PlaneTree) :
    ∃ i : Fin t.size, t.height i = t.treeHeight := by
  let _ : Nonempty (Fin t.size) := ⟨⟨0, t.size_pos⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max t.height
  refine ⟨i, le_antisymm (Finset.le_sup (Finset.mem_univ i)) ?_⟩
  exact Finset.sup_le fun j _ => hi j

private theorem normalized_treeHeight_le_norm (t : PlaneTree) (B : ℕ → ℝ) :
    B t.size * (t.treeHeight : ℝ) / (t.size : ℝ) ≤
      ‖BGW.StableTrees.TailPair.treeHeightPath B t.size (1 : ℝ≥0) t.toLocallyFinite‖ := by
  obtain ⟨i, hi⟩ := treeHeight_eq_height_max t
  have hn : (0 : ℝ) < t.size := by exact_mod_cast t.size_pos
  let x : Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) := ⟨(i : ℝ) / (t.size : ℝ),
    div_nonneg (Nat.cast_nonneg _) hn.le,
    (div_le_one hn).mpr (by exact_mod_cast i.isLt.le)⟩
  have heval : BGW.StableTrees.TailPair.treeHeightPath B t.size (1 : ℝ≥0) t.toLocallyFinite x =
      B t.size * (t.height i : ℝ) / (t.size : ℝ) := by
    rw [BGW.StableTrees.TailPair.treeHeightPath_toLocallyFinite]
    dsimp [x]
    rw [show (t.size : ℝ) * ((i : ℝ) / (t.size : ℝ)) = (i : ℝ) by
      field_simp [hn.ne']]
    rw [PlaneTree.heightLin_natCast, PlaneTree.heightSeq_of_lt _ i.isLt]
    ring
  rw [← hi, ← heval]
  calc
    _ ≤ |BGW.StableTrees.TailPair.treeHeightPath B t.size (1 : ℝ≥0)
        t.toLocallyFinite x| := le_abs_self _
    _ = ‖BGW.StableTrees.TailPair.treeHeightPath B t.size (1 : ℝ≥0)
        t.toLocallyFinite x‖ := (Real.norm_eq_abs _).symm
    _ ≤ _ := ContinuousMap.norm_coe_le_norm _ _

/-- Height tightness: B_n H/n has eventually uniformly small tails,
from ExactContourJoint's height/contour convergence and the supremum functional.
[CurienKortchemski2014], thm:continuity (ii) l. 997, cor:discretencstable l. 1162. -/
theorem exactTree_normalized_height_tight {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) :
    ∀ ε > 0, ∃ M > 0, ∀ᶠ k in atTop,
      (exactTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
        {τ | M < B (q k) * ((finiteTreeOrLeaf τ).treeHeight : ℝ) / (q k : ℝ)} < ε := by
  intro ε hε
  let P := fun k => (exactTreeLaw μ (q k)).map
    (BGW.StableTrees.TailPair.treeHeightPath B (q k) (1 : ℝ≥0))
  let Q := (BGW.StableTrees.excLaw θ).map Prod.snd
  have heq (k : ℕ) : (BGW.StableTrees.ExactContour.exactHeightContourLaw
      μ B (q k) (hq k)).map Prod.fst = P k := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((exactTreeLaw μ (q k) : Measure LocallyFinite.Tree).map
      (BGW.StableTrees.ExactContour.heightContourPath B (q k))).map Prod.fst = _
    rw [Measure.map_map measurable_fst
      (BGW.StableTrees.ExactContour.measurable_heightContourPath B (q k))]
    rfl
  have hlim : (((BGW.StableTrees.excLaw θ).map
      (fun p => (p.2, p.2))).map Prod.fst) = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst (measurable_snd.prodMk measurable_snd)]
    rfl
  have hheight : Tendsto P atTop (𝓝 Q) := by
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (BGW.StableTrees.ExactContour.tendsto_exactHeightContourLaw h hqtop hq) continuous_fst
    rw [hlim] at ht
    exact ht.congr' (Filter.Eventually.of_forall heq)
  have hcompact : IsCompact (insert Q (range P)) := hheight.isCompact_insert_range
  have htight := isTightMeasureSet_of_isCompact_closure
    (S := insert Q (range P)) (by rw [hcompact.isClosed.closure_eq]; exact hcompact)
  obtain ⟨K, hK, hp⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  obtain ⟨C, hC⟩ := hK.bddAbove_image continuous_norm.continuousOn
  let M := max C 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hCM : C < M := by dsimp [M]; linarith [le_max_left C 0]
  refine ⟨M, hM, Filter.Eventually.of_forall fun k => ?_⟩
  have hnorm (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (hf : f ∈ K) : ‖f‖ ≤ C :=
    hC ⟨f, hf, rfl⟩
  have hsub : {τ | M < B (q k) * ((finiteTreeOrLeaf τ).treeHeight : ℝ) /
      (q k : ℝ)} ≤ᵐ[(exactTreeLaw μ (q k) : Measure LocallyFinite.Tree)]
      {τ | BGW.StableTrees.TailPair.treeHeightPath B (q k) (1 : ℝ≥0) τ ∉ K} := by
    filter_upwards [ae_exactTreeLaw_finite_size (hq k)] with τ hτ hbad
    intro hmem
    obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ.1
    have hsize : t.size = q k := by
      simpa only [finiteTreeOrLeaf_toLocallyFinite] using hτ.2
    rw [finiteTreeOrLeaf_toLocallyFinite] at hbad
    have hle := normalized_treeHeight_le_norm t B
    rw [hsize] at hle
    have hknorm := hnorm _ hmem
    exact (not_lt_of_ge (hle.trans (hknorm.trans hCM.le))) hbad
  have hpK := hp (P k).toMeasure
    ⟨P k, mem_insert_of_mem _ (mem_range_self k), rfl⟩
  change (P k).toMeasure Kᶜ ≤ _ at hpK
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply
    (BGW.StableTrees.TailPair.measurable_treeHeightPath B (q k) (1 : ℝ≥0))
    hK.measurableSet.compl] at hpK
  have hpKreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpK
  rw [ENNReal.toReal_ofReal (half_pos hε).le] at hpKreal
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans_lt
    (hpKreal.trans_lt (half_lt_self hε))

end BGW.Looptrees
