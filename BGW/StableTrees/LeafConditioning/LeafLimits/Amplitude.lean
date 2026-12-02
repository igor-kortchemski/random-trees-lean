/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.Coding.Defs
import BGW.StableTrees.LeafConditioning.Vervaat.Discrete
import BGW.StableTrees.RealAttraction
import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.LeafConditioning.LeafLimits.TreeSizeRatio
import BGW.StableTrees.LeafConditioning.Coding.Norming
import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.JointLattice
import BGW.StableTrees.NormingRatio
public import BGW.StableTrees.RealAttractionInteger

/-!
# Support and amplitude for leaf-conditioned trees

This module supplies estimates for leaf-conditioned looptrees with aperiodic offspring laws
in [CurienKortchemski2014].
Provides measurable size, finite support, and the random-to-deterministic norming ratio.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
open BGW.Skorokhod BGW.StableTrees
open ProbabilityTheory BGW.LocallyFinite

namespace BGW.StableTrees.LeafConditioning
open BGW.StableTrees.Attraction (Aperiodic)

/-- Support of the leaf-conditioned law: at an admissible leaf count `n`, almost
every tree is finite and has at least `n` vertices (vertices ≥ leaves). Compare
`ae_exactTreeLaw_finite_size` (`StableConvergence.lean:75`). It is the "`ζ ≥ q k` surely"
step of the leaf-conditioned looptree theorems and makes their positive-scale fallback
inert. -/
theorem ae_leafTreeLaw_finite_le_treeSize {μ : PMF ℕ} {n : ℕ} (hn : LeafAdmissible μ n) :
    ∀ᵐ τ ∂(leafTreeLaw μ n : Measure LocallyFinite.Tree),
      LocallyFinite.FiniteVertices τ ∧ n ≤ treeSize τ := by
  have h : (leafTreeLaw μ n : Measure LocallyFinite.Tree) =
      (bienaymeLaw μ.toMeasure)[|leafCountEvent n] := by
    simp [leafTreeLaw, hn]
  rw [h]
  filter_upwards [ae_cond_mem (Vervaat.Discrete.measurableSet_leafCountEvent n)] with τ hτ
  obtain ⟨t, rfl, ht⟩ := hτ
  refine ⟨t.finiteVertices_toLocallyFinite, ?_⟩
  have := BGW.PlaneTree.degreeCount_le_size t 0
  have hs : treeSize t.toLocallyFinite = t.size :=
    ((LocallyFinite.toLocallyFinite_mem_sizeEvent_iff t _).mp
      ⟨t.finiteVertices_toLocallyFinite, rfl⟩).symm
  rw [hs, ← ht]; exact this

-- Uniformity is obtained from the sequential ratio theorem by selecting bad indices.
-- The size window is expressed relative to q, so its complement is the known size tail.
private theorem norming_window {ν : ProbabilityMeasure ℝ} {θ : ℝ} {B : ℕ → ℝ}
    (hB : IsRealStableAttracted ν θ B) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) {p : ℝ} (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ m : ℕ,
      |(m : ℝ) / q k - 1 / p| ≤ δ →
        |B m / B ⌊(q k : ℝ) / p⌋₊ - 1| ≤ ε := by
  let r : ℕ → ℕ := fun k => ⌊(q k : ℝ) / p⌋₊
  have hrTop : Tendsto r atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp hqtop).atTop_div_const hp)
  have hr : Tendsto (fun k => (r k : ℝ) / q k) atTop (𝓝 (1 / p)) := by
    simpa only [r, Function.comp_def, one_div_mul_eq_div] using
      ((tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / p)
        (one_div_pos.mpr hp).le).comp tendsto_natCast_atTop_atTop).comp hqtop
  by_contra h
  push Not at h
  have hbad (j : ℕ) := h (1 / ((j : ℝ) + 1)) (by positivity) j
  choose k hk m hm hBm using hbad
  have hkTop : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hmq : Tendsto (fun j => (m j : ℝ) / q (k j)) atTop (𝓝 (1 / p)) := by
    apply tendsto_sub_nhds_zero_iff.mp
    apply squeeze_zero_norm (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Real.norm_eq_abs] using hm j
  have hmr : Tendsto (fun j => (m j : ℝ) / r (k j)) atTop (𝓝 1) := by
    have ht := hmq.div (hr.comp hkTop) (one_div_ne_zero hp.ne')
    rw [div_self (one_div_ne_zero hp.ne')] at ht
    apply ht.congr'
    filter_upwards [(hqtop.comp hkTop).eventually (eventually_ne_atTop 0)] with j hj
    exact div_div_div_cancel_right₀
      (by exact_mod_cast hj : (q (k j) : ℝ) ≠ 0) _ _
  have hlim := hB.tendsto_norming_ratio one_pos (hrTop.comp hkTop) hmr
  simp only [Real.one_rpow] at hlim
  have hclose := (Metric.tendsto_nhds.mp hlim) ε hε
  obtain ⟨j, hj⟩ := (hclose.and (Eventually.of_forall hBm)).exists
  have hjClose : |B (m j) / B ⌊(q (k j) : ℝ) / p⌋₊ - 1| < ε := by
    simpa only [Real.dist_eq, Function.comp_apply, r] using hj.1
  exact (not_lt_of_ge hjClose.le) hj.2

set_option linter.unusedVariables false in
/-- Amplitude ratio for leaf conditioning, conditional on size concentration: if, under
the leaf-conditioned law with `q k` leaves, `ζ(τ) / q k → 1 / μ₀` in probability (`hsize`, the
size-concentration hypothesis, `μ₀ = μ 0`), then `B_{ζ(τ)} / B_{⌊q k / μ₀⌋}`
converges to `1` in probability. Unlike `tendsto_leafTree_norming_ratio_of_aperiodic`, this result
assumes `hsize` in place of `hap`. The proof uses `hsize hδ` and the uniform near-diagonal
norming control `norming_window` from `IsRealStableAttracted.tendsto_norming_ratio` at `c = 1`.
The size-concentration hypothesis follows from
`tendsto_treeSize_div_leaf_of_aperiodic` (aperiodic) and by `tendsto_treeSize_div_leaf`
(periodic laws allowed), each at
`hDA := (stableDomain_of_isRealStableAttracted hc hne hB).1`. `hq` is retained to match the
aperiodic statement; the proof does not need it. -/
theorem tendsto_leafTree_norming_ratio_of_size_concentration {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k))
    (hsize : ∀ {ε : ℝ} (hε : 0 < ε), Tendsto (fun k => (leafTreeLaw μ (q k)).toMeasure.real
      {τ | ε < |(treeSize τ : ℝ) / q k - 1 / (μ 0).toReal|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun k =>
      (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
        {τ | ε < |B (treeSize τ) / B ⌊(q k : ℝ) / (μ 0).toReal⌋₊ - 1|}) atTop (𝓝 0) := by
  intro ε hε
  have hp : 0 < (μ 0).toReal :=
    ENNReal.toReal_pos (hc.apply_zero_ne_zero hne) (PMF.apply_ne_top μ 0)
  obtain ⟨δ, hδ, K, hK⟩ := norming_window hB hqtop hp hε
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) _ (hsize hδ)
  filter_upwards [eventually_ge_atTop K] with k hk
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro τ hτ
  exact lt_of_not_ge (fun hle => (not_lt_of_ge (hK k hk (treeSize τ) hle)) hτ)

/-- Amplitude ratio for leaf conditioning with an aperiodic offspring law:
under the leaf-conditioned law with `q k` leaves, `B_{ζ(τ)} / B_{⌊q k / μ₀⌋}` converges to
`1` in probability, where `ζ(τ)` is the number of vertices and `μ₀ = μ 0`. Strict tails in
`Measure.real`. The proof uses `tendsto_treeSize_div_leaf_of_aperiodic` (`ζ / q k → 1/μ₀` in
probability, `Aperiodic`; its `StableDomain` hypothesis from
`Coding.Norming.stableDomain_of_isRealStableAttracted`) and
`IsRealStableAttracted.tendsto_norming_ratio` (at `c = 1`). The proof uses uniform
near-diagonal control of the norming (`sup` of `|B m / B (q k / μ₀) - 1|` over
`|m μ₀ / q k - 1| ≤ δ_k`, from the ratio theorem along all index sequences); substituting the
random size into a sequential limit pointwise would not suffice. -/
theorem tendsto_leafTree_norming_ratio_of_aperiodic {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1) (hap : Aperiodic μ)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    ∀ ε > 0, Tendsto (fun k =>
      (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
        {τ | ε < |B (treeSize τ) / B ⌊(q k : ℝ) / (μ 0).toReal⌋₊ - 1|}) atTop (𝓝 0) := by
  exact tendsto_leafTree_norming_ratio_of_size_concentration hc hne hB hqtop hq
    (tendsto_treeSize_div_leaf_of_aperiodic hc hne hap
      (Coding.Norming.stableDomain_of_isRealStableAttracted hc hne hB).1 hqtop hq)


private theorem treeHeight_eq_height_max (t : PlaneTree) :
    ∃ i : Fin t.size, t.height i = t.treeHeight := by
  let _ : Nonempty (Fin t.size) := ⟨⟨0, t.size_pos⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max t.height
  refine ⟨i, le_antisymm (Finset.le_sup (Finset.mem_univ i)) ?_⟩
  exact Finset.sup_le fun j _ => hi j

private theorem normalized_treeHeight_le_norm (t : PlaneTree) (B : ℕ → ℝ) :
    B t.size * (t.treeHeight : ℝ) / (t.size : ℝ) ≤
      ‖rescaledHeight t.size (B t.size / t.size) t.toLocallyFinite‖ := by
  obtain ⟨i, hi⟩ := treeHeight_eq_height_max t
  have hn : (0 : ℝ) < t.size := by exact_mod_cast t.size_pos
  let x : Set.Icc (0 : ℝ) 1 := ⟨(i : ℝ) / (t.size : ℝ),
    div_nonneg (Nat.cast_nonneg _) hn.le,
    (div_le_one hn).mpr (by exact_mod_cast i.isLt.le)⟩
  have heval : rescaledHeight t.size (B t.size / t.size) t.toLocallyFinite x =
      B t.size * (t.height i : ℝ) / (t.size : ℝ) := by
    change B t.size / t.size * TailPair.treeHeightLin t.toLocallyFinite
      ((t.size : ℝ) * (x : ℝ)) = _
    rw [TailPair.treeHeightLin, dite_eq_left t.finiteVertices_toLocallyFinite]
    change B t.size / t.size *
      (PlaneTree.equivFiniteVertices.symm (PlaneTree.equivFiniteVertices t)).heightLin _ = _
    rw [Equiv.symm_apply_apply]
    dsimp [x]
    rw [show (t.size : ℝ) * ((i : ℝ) / (t.size : ℝ)) = (i : ℝ) by
      field_simp [hn.ne']]
    rw [PlaneTree.heightLin_natCast, PlaneTree.heightSeq_of_lt _ i.isLt]
    ring
  rw [← hi, ← heval]
  calc
    _ ≤ |rescaledHeight t.size (B t.size / t.size) t.toLocallyFinite x| := le_abs_self _
    _ = ‖rescaledHeight t.size (B t.size / t.size) t.toLocallyFinite x‖ := (Real.norm_eq_abs _).symm
    _ ≤ _ := ContinuousMap.norm_coe_le_norm _ _

private theorem leaf_normalized_height_tight {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    {q : ℕ → ℕ} (hq : ∀ k, LeafAdmissible μ (q k))
    (hcoding : Tendsto (fun k => (leafTreeLaw μ (q k)).map (codingTriple B)) atTop
      (𝓝 (excTripleLaw θ))) :
    ∀ ε > 0, ∃ M > 0, ∀ k,
      (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
        {τ | M < B (treeSize τ) * ((toPlaneTree τ).treeHeight : ℝ) / treeSize τ} < ε := by
  intro ε hε
  let H := fun τ => rescaledHeight (treeSize τ) (B (treeSize τ) / treeSize τ) τ
  have hH : Measurable H := measurable_rescaledHeight_treeSize (fun n => B n / n)
  let P := fun k => (leafTreeLaw μ (q k)).map H
  let Q := (excTripleLaw θ).map (fun p => p.2.2)
  have hlim : Tendsto P atTop (𝓝 Q) := by
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      hcoding (continuous_snd.comp continuous_snd)
    apply ht.congr'
    exact Eventually.of_forall fun k => by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_map (measurable_snd.comp measurable_snd) (measurable_codingTriple B)
  have hcompact : IsCompact (insert Q (range P)) := hlim.isCompact_insert_range
  have htight := isTightMeasureSet_of_isCompact_closure
    (S := insert Q (range P)) (by rw [hcompact.isClosed.closure_eq]; exact hcompact)
  obtain ⟨K, hK, hp⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  obtain ⟨C, hC⟩ := hK.bddAbove_image continuous_norm.continuousOn
  let M := max C 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hCM : C < M := by dsimp [M]; linarith [le_max_left C 0]
  refine ⟨M, hM, fun k => ?_⟩
  have hsub : {τ | M < B (treeSize τ) * ((toPlaneTree τ).treeHeight : ℝ) / treeSize τ}
      ≤ᵐ[(leafTreeLaw μ (q k) : Measure LocallyFinite.Tree)]
      {τ | H τ ∉ K} := by
    filter_upwards [ae_leafTreeLaw_finite_le_treeSize (hq k)] with τ hτ hbad
    intro hmem
    obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ.1
    rw [toPlaneTree_toLocallyFinite, treeSize_toLocallyFinite] at hbad
    have hle := normalized_treeHeight_le_norm t B
    have hknorm := hC ⟨H t.toLocallyFinite, hmem, rfl⟩
    change ‖rescaledHeight (treeSize t.toLocallyFinite)
      (B (treeSize t.toLocallyFinite) / treeSize t.toLocallyFinite) t.toLocallyFinite‖ ≤ C
      at hknorm
    rw [treeSize_toLocallyFinite] at hknorm
    exact (not_lt_of_ge (hle.trans (hknorm.trans hCM.le))) hbad
  have hpK := hp (P k).toMeasure
    ⟨P k, mem_insert_of_mem _ (mem_range_self k), rfl⟩
  change (P k).toMeasure Kᶜ ≤ _ at hpK
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply
    hH hK.measurableSet.compl] at hpK
  have hpKreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpK
  rw [ENNReal.toReal_ofReal (half_pos hε).le] at hpKreal
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans_lt
    (hpKreal.trans_lt (half_lt_self hε))

/-- Height negligibility for leaf conditioning, `θ < 2`, conditional on coding
convergence: if the coding triple `(W_{⌊ζ t⌋}/B_ζ, (B_ζ/ζ) C_{2ζt}, (B_ζ/ζ) H_{ζt})` of the
leaf-conditioned tree converges in law to `excTripleLaw θ` (`hcoding`), then `H(τ) / B_{ζ(τ)} → 0`
in probability (strict tails in `Measure.real`).
Unlike `tendsto_leafTree_height_div_norming_of_aperiodic`, this result assumes `hcoding`
in place of `hap`. The proof multiplies the tight factor `(B_ζ/ζ) H` (from the third coordinate
of `hcoding`, via the private lemma `leaf_normalized_height_tight`) by `ζ / B_ζ²`, which tends
to zero uniformly on `ζ ≥ q k` by `tendsto_natCast_div_norming_sq_of_isRealStableAttracted`;
see [CurienKortchemski2014], l. 1162–1163. The coding hypothesis follows from
`tendsto_leafCodingTriple_of_aperiodic` (aperiodic) and `tendsto_leafCodingTriple` (periodic laws
allowed). -/
theorem tendsto_leafTree_height_div_norming_of_coding_convergence {μ : PMF ℕ} {θ : ℝ}
    {B : ℕ → ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) (hθ : θ < 2)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k))
    (hcoding : Tendsto (fun k => (leafTreeLaw μ (q k)).map (codingTriple B)) atTop
      (𝓝 (excTripleLaw θ))) :
    ∀ ε > 0, Tendsto (fun k =>
      (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
        {τ | ε < ((toPlaneTree τ).treeHeight : ℝ) / B (treeSize τ)}) atTop (𝓝 0) := by
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨M, hM, htail⟩ := leaf_normalized_height_tight hq hcoding
    (η / 2) (half_pos hη)
  have hsmall := (tendsto_natCast_div_norming_sq_of_isRealStableAttracted
    hc hne hB hθ).eventually_lt_const (div_pos hε hM)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall.and hB.pos)
  filter_upwards [hqtop.eventually (eventually_ge_atTop N),
    hqtop.eventually (eventually_ge_atTop 1)] with k hk hk1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {τ | ε < ((toPlaneTree τ).treeHeight : ℝ) / B (treeSize τ)}
      ≤ᵐ[(leafTreeLaw μ (q k) : Measure LocallyFinite.Tree)]
      {τ | M < B (treeSize τ) * ((toPlaneTree τ).treeHeight : ℝ) / treeSize τ} := by
    filter_upwards [ae_leafTreeLaw_finite_le_treeSize (hq k)] with τ hτ hbad
    have hn : (0 : ℝ) < treeSize τ := by exact_mod_cast (hk1.trans hτ.2)
    obtain ⟨hsmall, hpos⟩ := hN (treeSize τ) (hk.trans hτ.2)
    by_contra hnot
    have hle := le_of_not_gt hnot
    have hid : ((toPlaneTree τ).treeHeight : ℝ) / B (treeSize τ) =
        (B (treeSize τ) * ((toPlaneTree τ).treeHeight : ℝ) / treeSize τ) *
          ((treeSize τ : ℝ) / (B (treeSize τ)) ^ 2) := by
      field_simp [hpos.ne', hn.ne']
    have hprod := (mul_le_mul_of_nonneg_right hle
      (by positivity : 0 ≤ (treeSize τ : ℝ) / (B (treeSize τ)) ^ 2)).trans_lt
      (mul_lt_mul_of_pos_left hsmall hM)
    have hMe : M * (ε / M) = ε := by field_simp [hM.ne']
    rw [hMe] at hprod
    rw [hid] at hbad
    exact (not_lt_of_ge hprod.le) hbad
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans_lt
    ((htail k).trans (half_lt_self hη))

/-- Height negligibility for leaf conditioning, `θ < 2`: under the leaf-conditioned
law with `q k` leaves, the height of the tree divided by the random amplitude `B_{ζ(τ)}`
converges to `0` in probability. Strict tails in `Measure.real`, as in
`tendsto_exactTree_height_div_norming` (`StableConvergence.lean:237`). Since `ζ ≥ q k`
a.s. and `B` is eventually positive, the sign of `B` at small sizes plays no role for
large `k`. The proof uses tightness of `(B_ζ/ζ) H` from the third coordinate of
`tendsto_leafCodingTriple_of_aperiodic`, times `ζ / B_ζ^2 → 0` uniformly on `ζ ≥ q k`
(`tendsto_natCast_div_norming_sq_of_isRealStableAttracted`); [CurienKortchemski2014], l. 1162–1163.
-/
theorem tendsto_leafTree_height_div_norming_of_aperiodic {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1) (hap : Aperiodic μ)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) (hθ : θ < 2)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    ∀ ε > 0, Tendsto (fun k =>
      (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
        {τ | ε < ((toPlaneTree τ).treeHeight : ℝ) / B (treeSize τ)}) atTop (𝓝 0) := by
  exact tendsto_leafTree_height_div_norming_of_coding_convergence hc hne hB hθ hqtop hq
    (tendsto_leafCodingTriple_of_aperiodic hc hne hap hB hqtop hq)


end BGW.StableTrees.LeafConditioning
