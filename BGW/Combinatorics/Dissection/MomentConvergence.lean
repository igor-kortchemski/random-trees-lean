/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.GaussianLimit
import BGW.Spine.LeafCountCut
import BGW.StableTrees.LeafConditioning.ForestLeafTail
import all BGW.Combinatorics.Dissection.MomentsAuxNormalizer
import all BGW.Combinatorics.Dissection.MomentsAuxCut
import all BGW.Combinatorics.Dissection.MomentsAuxIntegrals

/-!
# [CurienHaasKortchemski2015] dissection height tails and GH moment convergence

The representative-independent diameter on compact GH classes and its global Lipschitz estimate
yield continuity and Borel measurability. The leaf-conditioned height tail gives uniform diameter
moment bounds, hence finite-size and limiting integrability. Diameter powers and nonnegative
continuous functionals dominated by them converge along admissible polygon sizes.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW.LocallyFinite BGW.MetricMeasure
open scoped BoundedContinuousFunction ENNReal Topology

namespace BGW.Combinatorics.Dissection

attribute [local instance] ghMeasurableSpace ghBorelSpace

/-- Generic diameter of a compact metric isometry class, computed on its canonical representative
and used here for [CurienHaasKortchemski2015].. -/
noncomputable def ghDiam (X : GromovHausdorff.GHSpace) : ℝ :=
  Metric.diam (Set.univ : Set X.Rep)

/-- The GH diameter agrees with the diameter of any representing compact metric space.. -/
@[simp] theorem ghDiam_toGHSpace (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ghDiam (GromovHausdorff.toGHSpace X) = Metric.diam (Set.univ : Set X) := by
  obtain ⟨e : (GromovHausdorff.toGHSpace X).Rep ≃ᵢ X⟩ :=
    GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp
      (GromovHausdorff.toGHSpace X).toGHSpace_rep
  rw [ghDiam, ← e.surjective.range_eq]
  exact e.isometry.diam_range.symm

private theorem diam_range_le_diam_range_add_hausdorffDist
    {γ X Y : Type*} [MetricSpace γ] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Nonempty X] [Nonempty Y] [CompactSpace X] [CompactSpace Y] {Φ : X → γ} {Ψ : Y → γ}
    (hΦ : Isometry Φ) (hΨ : Isometry Ψ) :
    Metric.diam (Set.range Φ) ≤ Metric.diam (Set.range Ψ) +
      2 * Metric.hausdorffDist (Set.range Φ) (Set.range Ψ) := by
  let H := Metric.hausdorffDist (Set.range Φ) (Set.range Ψ)
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (Set.range_nonempty Φ) (Set.range_nonempty Ψ)
    (isCompact_range hΦ.continuous).isBounded (isCompact_range hΨ.continuous).isBounded
  have hH : 0 ≤ H := Metric.hausdorffDist_nonneg
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  obtain ⟨x', hx', hx''⟩ := (isCompact_range hΨ.continuous).exists_infDist_eq_dist
    (Set.range_nonempty Ψ) (Φ x)
  obtain ⟨y', hy', hy''⟩ := (isCompact_range hΨ.continuous).exists_infDist_eq_dist
    (Set.range_nonempty Ψ) (Φ y)
  have hx : dist (Φ x) x' ≤ H := by
    rw [← hx'']
    exact Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self x) hfin
  have hy : dist (Φ y) y' ≤ H := by
    rw [← hy'']
    exact Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self y) hfin
  calc
    dist (Φ x) (Φ y) ≤ dist (Φ x) x' + dist x' y' + dist y' (Φ y) :=
      dist_triangle4 _ _ _ _
    _ ≤ H + dist x' y' + H :=
      add_le_add (add_le_add hx le_rfl) (by simpa only [dist_comm] using hy)
    _ ≤ H + Metric.diam (Set.range Ψ) + H := by
      exact add_le_add (add_le_add le_rfl
        (Metric.dist_le_diam_of_mem (isCompact_range hΨ.continuous).isBounded hx' hy')) le_rfl
    _ = _ := by ring

/-- GH diameter satisfies `|diam X - diam Y| ≤ 2 * ghDist X Y` by
[BuragoBuragoIvanov2001], 7.3.14, hence is continuous and Borel measurable. The constant two is
sharp: a singleton and a two-point space of diameter `r` have GH distance `r / 2`.. -/
theorem lipschitzWith_ghDiam : LipschitzWith 2 ghDiam := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  obtain ⟨Φ, Ψ, hΦ, hΨ, hdist⟩ := GromovHausdorff.ghDist_eq_hausdorffDist X.Rep Y.Rep
  rw [Real.dist_eq, GromovHausdorff.dist_ghDist, hdist]
  have hxy := diam_range_le_diam_range_add_hausdorffDist hΦ hΨ
  have hyx := diam_range_le_diam_range_add_hausdorffDist hΨ hΦ
  rw [Metric.hausdorffDist_comm (s := Set.range Ψ) (t := Set.range Φ)] at hyx
  rw [hΦ.diam_range, hΨ.diam_range] at hxy hyx
  change |Metric.diam (Set.univ : Set X.Rep) - Metric.diam (Set.univ : Set Y.Rep)| ≤ _
  simp only [NNReal.coe_ofNat]
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩ <;> linarith



open BGW.PlaneTree BGW.Spine BGW.StableTrees
open BGW.StableTrees.LeafConditioning BGW.StableTrees.Survival

/-- [CurienHaasKortchemski2015], `lem:height`: for every positive power, leaf-conditioned tree
height divided by `sqrt n` has a uniform polynomial tail bound. The scale uses the leaf count,
while `treeHeight` is taken on the unplanted dual tree.. -/
theorem exists_leafConditionedHeight_polyTail (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h : 0 < leafOnlyNormalizer μ n)
      (s : ℝ), 0 < s →
        ((leafOnlyPMF μ n h).toOuterMeasure {t |
          s * Real.sqrt (n : ℝ) ≤ (t.1.treeHeight : ℝ)}).toReal ≤ C / s ^ q := by
  have leafHeightWeight_le_cut (μ : PMF ℕ) (hc : IsCritical μ)
      (hμ1 : μ 1 = 0) (n a b : ℕ) (M : ℝ≥0∞)
      (hM : ∀ r j : ℕ, r ≤ n → a ≤ j → psi μ r j ≤ M) :
      (∑' t : PlaneTree, if t.degreeCount 0 = n ∧ a + b ≤ t.treeHeight
          then weight μ t else 0) ≤
        M * ∑' s : PlaneTree, if b ≤ s.treeHeight then weight μ s else 0 := by
    classical
    let G : PlaneTree → List ℕ → PlaneTree → ℝ≥0∞ := fun t v s =>
      if (t.graft v s).degreeCount 0 = n ∧ b ≤ s.treeHeight then 1 else 0
    have hstart :
        (∑' t : PlaneTree, if t.degreeCount 0 = n ∧ a + b ≤ t.treeHeight
            then weight μ t else 0) ≤
          ∑' t : PlaneTree, weight μ t *
            ∑ v ∈ t.vertices.toFinset.filter (fun v => v.length = a),
              G (t.cut v) v ((t.fringe? v).getD leaf) := by
      apply ENNReal.tsum_le_tsum
      intro t
      split_ifs with ht
      · obtain ⟨v, s, hv, hlen, hs, hb⟩ := MomentsAuxCut.exists_high_fringe ht.2
        have hmem : v ∈ t.vertices.toFinset.filter (fun v => v.length = a) :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, hlen⟩
        have hG : G (t.cut v) v ((t.fringe? v).getD leaf) = 1 := by
          simp [G, hs, graft_cut hs, ht.1, hb]
        calc
          weight μ t = weight μ t * 1 := by rw [mul_one]
          _ ≤ _ := by
            gcongr
            rw [← hG]
            exact Finset.single_le_sum (f := fun u => G (t.cut u) u ((t.fringe? u).getD leaf))
              (fun _ _ => zero_le) hmem
      · exact bot_le
    rw [tsum_weight_sum_generation_eq] at hstart
    refine hstart.trans ?_
    let J : (LeafPointedAtHeight a) → PlaneTree → ℝ≥0∞ :=
      fun p s => pointedWeight μ p.1.1 p.1.2 * (weight μ s * G p.1.1 p.1.2 s)
    have hcomm :
        (∑' p : LeafPointedAtHeight a, pointedWeight μ p.1.1 p.1.2 *
            ∑' s : PlaneTree, weight μ s * G p.1.1 p.1.2 s) =
          ∑' s : PlaneTree, weight μ s *
            ∑' p : LeafPointedAtHeight a, pointedWeight μ p.1.1 p.1.2 * G p.1.1 p.1.2 s := by
      simp only [← ENNReal.tsum_mul_left]
      change (∑' p, ∑' s, J p s) = _
      rw [ENNReal.tsum_comm]
      simp only [J, mul_left_comm]
    -- Fixing the fringe determines the leaf count required from the lower cut.
    rw [hcomm, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro s
    by_cases hb : b ≤ s.treeHeight
    · rw [ite_eq_left hb, mul_comm M]
      gcongr
      by_cases hsn : s.degreeCount 0 ≤ n
      · let r := n - s.degreeCount 0
        have heq (p : LeafPointedAtHeight a) :
            G p.1.1 p.1.2 s = if p.1.1.degreeCount 0 = r + 1 then 1 else 0 := by
          have h := MomentsAuxCut.graft_leafCount_add_one p.2.1 s
          have hiff : (p.1.1.graft p.1.2 s).degreeCount 0 = n ↔
              p.1.1.degreeCount 0 = r + 1 := by dsimp [r]; omega
          simp [G, hiff, hb]
        have hsupport (p : LeafPointedAtHeight a) :
            pointedWeight μ p.1.1 p.1.2 ≠ 0 → a ≤ branchingOff p.1.1 p.1.2 := by
          intro hp
          refine p.2.2.ge.trans (MomentsAuxCut.length_le_branchingOff p.2.1.isVertex ?_)
          intro i hi hdeg
          apply hp
          unfold pointedWeight
          apply List.prod_eq_zero
          refine List.mem_map.mpr ⟨p.1.2.take i, ?_, by rw [hdeg, hμ1]⟩
          apply List.mem_filter.mpr
          refine ⟨(mem_vertices_iff _ _).mpr ?_, ?_⟩
          · apply IsVertex.prefix (v := p.1.2.drop i)
            simpa only [List.take_append_drop] using p.2.1.isVertex
          · simp only [decide_eq_true_eq]
            intro heq
            have hlen := congrArg List.length heq
            rw [List.length_take_of_le hi.le] at hlen
            omega
        let f : ℕ → ℝ≥0∞ := fun j => if a ≤ j then 1 else 0
        calc
          _ = ∑' p : LeafPointedAtHeight a,
              if p.1.1.degreeCount 0 = r + 1 then
                pointedWeight μ p.1.1 p.1.2 * f (branchingOff p.1.1 p.1.2) else 0 := by
            apply tsum_congr
            intro p
            rw [heq]
            by_cases hp : pointedWeight μ p.1.1 p.1.2 = 0
            · simp [hp]
            · by_cases hcount : p.1.1.degreeCount 0 = r + 1 <;>
                simp [hcount, f, hsupport p hp]
          _ = ∑' j : ℕ, spineBranchingLaw μ hc a {j} * psi μ r j * f j :=
            tsum_pointedWeight_leafCount_eq μ hc a r f
          _ ≤ ∑' j : ℕ, spineBranchingLaw μ hc a {j} * M := by
            apply ENNReal.tsum_le_tsum
            intro j
            by_cases hj : a ≤ j
            · simpa [f, hj] using
                mul_le_mul_right (hM r j (Nat.sub_le _ _) hj) (spineBranchingLaw μ hc a {j})
            · simp [f, hj]
          _ = M := by
            have htotal : (∑' j : ℕ, spineBranchingLaw μ hc a {j}) = 1 := by
              simpa only [lintegral_one, measure_univ, one_mul] using
                (lintegral_countable' (μ := spineBranchingLaw μ hc a) (fun _ => 1)).symm
            rw [ENNReal.tsum_mul_right, htotal, one_mul]
      · have hzero (p : LeafPointedAtHeight a) : G p.1.1 p.1.2 s = 0 := by
          have h := MomentsAuxCut.graft_leafCount_add_one p.2.1 s
          have hp := MomentsAuxCut.degreeCount_zero_pos p.1.1
          have hne : (p.1.1.graft p.1.2 s).degreeCount 0 ≠ n := by omega
          simp [G, hne]
        simp [hzero]
    · have hzero (p : LeafPointedAtHeight a) : G p.1.1 p.1.2 s = 0 := by simp [G, hb]
      simp [hb, hzero]

  have survival_reciprocal_bound (μ : PMF ℕ) (hc : IsCritical μ)
      (hμ1 : μ 1 ≠ 1) :
      ∃ D : ℝ, 0 < D ∧ ∀ b : ℕ, survivalProb μ b ≤ D / (b + 1 : ℝ) := by
    obtain ⟨j, hj, hμj⟩ := hc.exists_two_le_ne_zero hμ1
    let c := (μ j).toReal
    have hc0 : 0 < c := ENNReal.toReal_pos hμj (μ.apply_ne_top j)
    have hc1 : c ≤ 1 := by
      simpa [c] using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one j)
    have hm := (isCritical_iff_offspringMean_eq_one μ).mp hc
    let d : ℝ → ℕ → ℝ := fun x k => (1 - x) ^ k - 1 + (k : ℝ) * x
    have hmono (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Monotone (d x) := by
      apply monotone_nat_of_le_succ
      intro k
      have hp : (1 - x) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hk := mul_nonneg hx0 (sub_nonneg.mpr hp)
      dsimp [d]
      simp only [pow_succ, Nat.cast_succ]
      linarith
    have hsum0 : Summable (fun k : ℕ => (μ k).toReal) := ENNReal.summable_toReal (by simp)
    have hsum1 : (∑' k : ℕ, (μ k).toReal) = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun k => μ.apply_ne_top k), PMF.tsum_coe, ENNReal.toReal_one]
    have hsumk : Summable (fun k : ℕ => (μ k).toReal * (k : ℝ)) := by
      simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using
        summable_offspringMean μ.toMeasure (by rw [hm]; exact ENNReal.one_ne_top)
    have hsumk1 : (∑' k : ℕ, (μ k).toReal * (k : ℝ)) = 1 := by
      rw [← offspringMean_pmf_eq_tsum μ, hm, ENNReal.toReal_one]
    have hrec (b : ℕ) :
        survivalProb μ (b + 1) + c * survivalProb μ b ^ 2 ≤ survivalProb μ b := by
      let x := survivalProb μ b
      have hx0 : 0 ≤ x := (survivalProb_mem_Icc μ b).1
      have hx1 : x ≤ 1 := (survivalProb_mem_Icc μ b).2
      have hxg : Summable (fun k : ℕ => (μ k).toReal * (1 - x) ^ k) :=
        hsum0.of_nonneg_of_le (fun k => by positivity) (fun k => by
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg
            (pow_le_one₀ (by linarith) (by linarith)))
      have heq (k : ℕ) : (μ k).toReal * d x k =
          ((μ k).toReal * (1 - x) ^ k - (μ k).toReal) +
            ((μ k).toReal * (k : ℝ)) * x := by dsimp [d]; ring
      have hsd : Summable (fun k => (μ k).toReal * d x k) := by
        simp_rw [heq]
        exact (hxg.sub hsum0).add (hsumk.mul_right _)
      have hnonneg (k : ℕ) : 0 ≤ (μ k).toReal * d x k := by
        refine mul_nonneg ENNReal.toReal_nonneg ?_
        have h := hmono x hx0 hx1 (Nat.zero_le k)
        simpa [d] using h
      have hjx : x ^ 2 ≤ d x j := by
        calc
          x ^ 2 = d x 2 := by dsimp [d]; ring
          _ ≤ d x j := hmono x hx0 hx1 hj
      have hdiff : (∑' k, (μ k).toReal * d x k) = realGF μ (1 - x) - 1 + x := by
        simp_rw [heq]
        rw [Summable.tsum_add (hxg.sub hsum0) (hsumk.mul_right _),
          Summable.tsum_sub hxg hsum0, tsum_mul_right, hsum1, hsumk1, one_mul]
        rfl
      have hle := (mul_le_mul_of_nonneg_left hjx hc0.le).trans
        (hsd.le_tsum j (fun k _ => hnonneg k))
      rw [hdiff] at hle
      rw [survivalProb_succ]
      change 1 - realGF μ (1 - x) + c * x ^ 2 ≤ x
      linarith
    have hbound (b : ℕ) : survivalProb μ b ≤ 1 / (1 + c * b) := by
      induction b with
      | zero => simp [survivalProb_zero]
      | succ b ih =>
        let x := survivalProb μ b
        let y := survivalProb μ (b + 1)
        have hx0 : 0 ≤ x := (survivalProb_mem_Icc μ b).1
        have hyx : y ≤ x := antitone_survivalProb μ (Nat.le_succ b)
        have hrec' : y + c * x ^ 2 ≤ x := hrec b
        have hprod : y * (1 + c * x) ≤ x := by
          have hmul := mul_le_mul_of_nonneg_right hyx (mul_nonneg hc0.le hx0)
          nlinarith
        have hden : 0 < 1 + c * x := by positivity
        have hd : 0 < 1 + c * (b : ℝ) := by positivity
        calc
          y ≤ x / (1 + c * x) := (le_div_iff₀ hden).mpr hprod
          _ ≤ 1 / (1 + c * (b + 1 : ℕ)) := by
            rw [div_le_div_iff₀ hden (by positivity)]
            have hih := (le_div_iff₀ hd).mp ih
            push_cast
            nlinarith
    refine ⟨1 / c, by positivity, fun b => (hbound b).trans ?_⟩
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

  have leafHeightWeight_toReal_le_survival (μ : PMF ℕ) (b : ℕ) :
      (∑' s : PlaneTree, if b ≤ s.treeHeight then weight μ s else 0).toReal ≤
        survivalProb μ b := by
    classical
    let A : Set PlaneTree := {s | b ≤ s.treeHeight}
    let E : Set LocallyFinite.Tree := PlaneTree.toLocallyFinite '' A
    have hE : MeasurableSet E := ((Set.to_countable A).image _).measurableSet
    have hmem (s : PlaneTree) : s.toLocallyFinite ∈ E ↔ s ∈ A := by
      constructor
      · rintro ⟨t, ht, hts⟩
        simpa only [PlaneTree.toLocallyFinite_injective hts] using ht
      · exact fun hs => ⟨s, hs, rfl⟩
    have hrestrict : bienaymeLaw μ.toMeasure E =
        (bienaymeLaw μ.toMeasure).restrict {T | FiniteVertices T} E := by
      rw [Measure.restrict_apply hE, Set.inter_eq_left.mpr]
      rintro _ ⟨s, hs, rfl⟩
      exact s.finiteVertices_toLocallyFinite
    have hsum : (∑' s : PlaneTree, if b ≤ s.treeHeight then weight μ s else 0) =
        bienaymeLaw μ.toMeasure E := by
      rw [hrestrict, bienaymeLaw_restrict_finiteVertices, Measure.sum_apply _ hE]
      apply tsum_congr
      intro s
      rw [Measure.smul_apply, Measure.dirac_apply' _ hE, smul_eq_mul]
      simp only [Set.indicator, hmem]
      have hweight : weight (fun d => μ.toMeasure {d}) s = weight μ s := by
        simp only [weight, PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
      rw [hweight]
      change (if b ≤ s.treeHeight then weight μ s else 0) =
        weight μ s * (if b ≤ s.treeHeight then 1 else 0)
      split_ifs <;> simp
    rw [hsum, survivalProb]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    rintro _ ⟨s, hs, rfl⟩
    rwa [Set.mem_compl_iff, toLocallyFinite_mem_extinctBy_iff, not_lt]

  have exists_leafForestCutBound (μ : PMF ℕ)
      (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
      (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
      {m : ℝ} (hm : 3 ≤ m) :
      ∃ C : ℝ, 0 < C ∧ ∀ n a r j : ℕ, 1 ≤ a → r ≤ n → a ≤ j →
        psi μ r j ≤ ENNReal.ofReal (C * (n : ℝ) ^ ((m - 3) / 2) / (a : ℝ) ^ (m - 1)) := by
    obtain ⟨C, c, hC, hc, hforest⟩ := psi_le_exp_neg_div_sqrt μ hmean hμ1 hexp
    obtain ⟨K, hK, hbounded⟩ := MomentsAuxCut.exists_rpow_mul_exp_le
      (show 0 ≤ m by linarith) hc
    refine ⟨C * K, mul_pos hC hK, fun n a r j ha hr hj => ?_⟩
    have hj0 : 0 < j := by omega
    by_cases hr0 : r = 0
    · subst r
      suffices hempty : forestLeafCountEvent j 0 = ∅ by
        rw [psi, hempty, measure_empty]
        exact bot_le
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro F hF
      obtain ⟨p, ts, _, hts, _⟩ := Set.mem_iUnion.mp hF
      let i : Fin j := ⟨0, hj0⟩
      have hi : (ts i).degreeCount 0 ≤ ∑ k, (ts k).degreeCount 0 :=
        Finset.single_le_sum (f := fun k => (ts k).degreeCount 0) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have hp := MomentsAuxCut.degreeCount_zero_pos (ts i)
      omega
    have hrR : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
    have hjR : 0 < (j : ℝ) := by exact_mod_cast hj0
    have haR : 0 < (a : ℝ) := by exact_mod_cast ha
    let x := (j : ℝ) / Real.sqrt r
    have hx : 0 < x := by dsimp [x]; positivity
    have hb := hbounded x hx.le
    have hfactor :
        (j : ℝ) * (r : ℝ) ^ (-(3 : ℝ) / 2) =
          x ^ m * ((r : ℝ) ^ ((m - 3) / 2) / (j : ℝ) ^ (m - 1)) := by
      dsimp [x]
      rw [Real.div_rpow hjR.le (Real.sqrt_nonneg _), ← Real.rpow_div_two_eq_sqrt _ hrR.le]
      rw [div_mul_div_comm, show (j : ℝ) ^ m = (j : ℝ) ^ (m - 1) * j by
        conv_lhs => rw [show m = m - 1 + 1 by ring, Real.rpow_add hjR, Real.rpow_one]]
      rw [show (r : ℝ) ^ (m / 2) =
          (r : ℝ) ^ ((m - 3) / 2) / (r : ℝ) ^ (-(3 : ℝ) / 2) by
        rw [← Real.rpow_sub hrR]
        congr 1
        ring]
      have hr1 := (Real.rpow_pos_of_pos hrR ((m - 3) / 2)).ne'
      have hr2 := (Real.rpow_pos_of_pos hrR (-(3 : ℝ) / 2)).ne'
      have hj1 := (Real.rpow_pos_of_pos hjR (m - 1)).ne'
      field_simp
    rw [← ENNReal.ofReal_toReal (psi_ne_top μ r j)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ C * j * (r : ℝ) ^ (-(3 : ℝ) / 2) * Real.exp (-c * j / Real.sqrt r) :=
        hforest r j (Nat.pos_of_ne_zero hr0) hj0
      _ = C * (x ^ m * Real.exp (-c * x)) *
          ((r : ℝ) ^ ((m - 3) / 2) / (j : ℝ) ^ (m - 1)) := by
        have he : -c * (j : ℝ) / Real.sqrt r = -c * x := by dsimp [x]; ring
        rw [he, mul_assoc C (j : ℝ), hfactor]
        ring
      _ ≤ C * K * ((r : ℝ) ^ ((m - 3) / 2) / (j : ℝ) ^ (m - 1)) := by gcongr
      _ ≤ C * K * (n : ℝ) ^ ((m - 3) / 2) / (a : ℝ) ^ (m - 1) := by
        rw [← mul_div_assoc]
        gcongr
        linarith
  classical
  have hc := (isCritical_iff_offspringMean_eq_one μ).mpr hmean
  have hne : μ 1 ≠ 1 := by simp [hμ1]
  let m := q + 3
  have hm3 : 3 ≤ m := by dsimp [m]; linarith
  have hm : 0 < m := by linarith
  obtain ⟨D, hD, hsurv⟩ := survival_reciprocal_bound μ hc hne
  obtain ⟨A, hA, hforest⟩ := exists_leafForestCutBound μ hmean hμ1 hexp hm3
  obtain ⟨d, hd, hNorm⟩ := MomentsAuxNormalizer.uniform_leafNormalizer_lower μ hc hμ1 hexp
  refine ⟨max ((4 : ℝ) ^ q) (A * D / d * 4 ^ m), by positivity, ?_⟩
  intro n hn s hs
  let E : Set (LeafOnlyTree n) := {t | s * Real.sqrt (n : ℝ) ≤ (t.1.treeHeight : ℝ)}
  let P := leafOnlyPMF μ n hn
  have hP : P.toOuterMeasure E ≤ 1 := by
    rw [PMF.toOuterMeasure_apply, ← PMF.tsum_coe P]
    apply ENNReal.tsum_le_tsum
    intro t
    by_cases ht : t ∈ E <;> simp [ht]
  change (P.toOuterMeasure E).toReal ≤ _
  by_cases hs4 : s ≤ 4
  · have hreal : (P.toOuterMeasure E).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hP
    apply hreal.trans
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hs _), one_mul]
    exact (Real.rpow_le_rpow hs.le hs4 hq.le).trans (le_max_left _ _)
  have hs4' : 4 ≤ s := le_of_lt (lt_of_not_ge hs4)
  have hn' : 0 < n := by
    obtain ⟨t, _⟩ := (leafOnlyNormalizer_pos_iff μ n).mp hn
    exact t.2.1 ▸ MomentsAuxCut.degreeCount_zero_pos t.1
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn'
  let z := Real.sqrt (n : ℝ)
  have hz : 1 ≤ z := Real.le_sqrt_of_sq_le (by simpa using hnR)
  let a := ⌊s * z / 2⌋₊
  have haLo : s * z / 4 ≤ (a : ℝ) := by
    have hfloor := Nat.lt_floor_add_one (s * z / 2)
    have hsz : 4 ≤ s * z := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hz)]
    dsimp [a]
    linarith
  have haHi : (a : ℝ) ≤ s * z / 2 := Nat.floor_le (by positivity)
  have haR : 1 ≤ (a : ℝ) := by
    have hsz : 4 ≤ s * z := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hz)]
    linarith
  have ha : 1 ≤ a := by exact_mod_cast haR
  let M := ENNReal.ofReal (A * (n : ℝ) ^ ((m - 3) / 2) / (a : ℝ) ^ (m - 1))
  let U := ∑' t : PlaneTree, if a ≤ t.treeHeight then weight μ t else 0
  let N := leafOnlyNormalizer μ n
  let W : PlaneTree → ℝ≥0∞ := fun t =>
    if t.degreeCount 0 = n ∧ a + a ≤ t.treeHeight then weight μ t else 0
  have hUt : U ≠ ⊤ := by
    dsimp only [U]
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      _ ≤ ∑' t : PlaneTree, weight μ t :=
        ENNReal.tsum_le_tsum fun t => by split_ifs <;> simp
      _ ≤ 1 := by
        have hw (t : PlaneTree) : weight μ t = weight (fun k => μ.toMeasure {k}) t := by
          simp only [weight, PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
        simp_rw [hw]
        rw [← LocallyFinite.bienaymeLaw_finiteVertices]
        exact prob_le_one
  have hcut : (∑' t, W t) ≤ M * U :=
    leafHeightWeight_le_cut μ hc hμ1 n a a M fun r j hr hj => hforest n a r j ha hr hj
  have hnum : P.toOuterMeasure E ≤ (∑' t : PlaneTree, W t) / N := by
    rw [PMF.toOuterMeasure_apply, ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum ?_).trans
      (ENNReal.tsum_comp_le_tsum_of_injective
        (f := fun t : LeafOnlyTree n => t.1) Subtype.val_injective (fun t => N⁻¹ * W t))
    intro t
    by_cases ht : t ∈ E
    · have hheight : a + a ≤ t.1.treeHeight := by
        change s * z ≤ (t.1.treeHeight : ℝ) at ht
        exact_mod_cast (show (a : ℝ) + a ≤ (t.1.treeHeight : ℝ) by linarith)
      simp [Set.indicator_of_mem ht, P, leafOnlyPMF_apply, leafOnlyWeight_def,
        ENNReal.div_eq_inv_mul, W, hheight, t.2.1, N]
    · simp [Set.indicator_of_notMem ht]
  have hNormt := leafOnlyNormalizer_ne_top μ n
  have hN0 : 0 < N.toReal := ENNReal.toReal_pos hn.ne' hNormt
  have hMt : M ≠ ⊤ := ENNReal.ofReal_ne_top
  have hbound : P.toOuterMeasure E ≤ M * U / N := hnum.trans (ENNReal.div_le_div_right hcut _)
  have hboundR := ENNReal.toReal_mono (ENNReal.div_ne_top
    (ENNReal.mul_ne_top hMt hUt) hn.ne') hbound
  rw [ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at hboundR
  have hUV := (leafHeightWeight_toReal_le_survival μ a).trans (hsurv a)
  have hUV' : U.toReal ≤ D / a := hUV.trans
    (div_le_div_of_nonneg_left hD.le (by positivity) (by linarith))
  have hNa : d / (n : ℝ) ^ (3 / 2 : ℝ) ≤ N.toReal := by
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using hNorm n hn
  have hpower : (a : ℝ) ^ (m - 1) * a = (a : ℝ) ^ m := by
    rw [show (a : ℝ) ^ (m - 1) * a = (a : ℝ) ^ (m - 1) * (a : ℝ) ^ (1 : ℝ) by
      rw [Real.rpow_one]]
    rw [← Real.rpow_add (show 0 < (a : ℝ) by positivity), sub_add_cancel]
  have hpowerN : (n : ℝ) ^ ((m - 3) / 2) * (n : ℝ) ^ (3 / 2 : ℝ) =
      z ^ m := by
    rw [← Real.rpow_add (by positivity), show (m - 3) / 2 + 3 / 2 = m / 2 by ring]
    exact Real.rpow_div_two_eq_sqrt _ (by positivity)
  have hratio : z / (a : ℝ) ≤ 4 / s := by
    apply (div_le_div_iff₀ (by positivity) hs).mpr
    linarith
  calc
    _ ≤ A * (n : ℝ) ^ ((m - 3) / 2) / (a : ℝ) ^ (m - 1) * U.toReal / N.toReal := hboundR
    _ ≤ A * (n : ℝ) ^ ((m - 3) / 2) / (a : ℝ) ^ (m - 1) * (D / a) /
        (d / (n : ℝ) ^ (3 / 2 : ℝ)) := by gcongr
    _ = A * D / d * (z / (a : ℝ)) ^ m := by
      rw [Real.div_rpow (by positivity) (by positivity)]
      field_simp
      rw [← hpower, ← hpowerN]
      ring
    _ ≤ A * D / d * (4 / s) ^ m := by gcongr
    _ ≤ A * D / d * 4 ^ m / s ^ q := by
      rw [Real.div_rpow (by positivity) hs.le, ← mul_div_assoc]
      have hsq : s ^ q ≤ s ^ m :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [m]; linarith)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Uniform `2 * p` moment control for the normalized dissection diameter. On the good event,
the diameter of the planted dual is bounded by its height. The stretched-exponential estimate
controls the contribution from the exceptional event.. -/
theorem exists_uniform_integral_diameter_rpow_bound (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
      (h : 0 < clockwiseDissectionNormalizer μ n),
        Integrable (fun X => ghDiam X ^ (2 * p))
          (clockwiseDissectionGHLaw μ hn h
            (polygonUnitScale (n + 1) (Nat.succ_pos _)) : Measure _) ∧
        (∫ X, ghDiam X ^ (2 * p)
          ∂(clockwiseDissectionGHLaw μ hn h
            (polygonUnitScale (n + 1) (Nat.succ_pos _)) : Measure _)) ≤ C := by
  have diam_scaled_finite_le {X : Type} [MetricSpace X] [Finite X]
      (c : Set.Ioi (0 : ℝ)) {K : ℝ} (hK : 0 ≤ K) (h : ∀ x y : X, dist x y ≤ K) :
      Metric.diam (Set.univ : Set (ScaledMetric c X)) ≤ (c : ℝ) * K := by
    apply Metric.diam_le_of_forall_dist_le (mul_nonneg c.2.le hK)
    intro x _ y _
    change (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y) ≤ (c : ℝ) * K
    exact mul_le_mul_of_nonneg_left (h _ _) c.2.le

  have plantedDist_le_height (t : PlaneTree) (x y : (plantTree t).1.Vertex) :
      dist x y ≤ 2 * ((t.treeHeight : ℝ) + 1) := by
    let root : (plantTree t).1.Vertex := ⟨[], isVertex_nil _⟩
    have hlength (v : (plantTree t).1.Vertex) : (v.1.length : ℝ) ≤ (t.treeHeight : ℝ) + 1 := by
      obtain ⟨v, hv⟩ := v
      cases v with
      | nil =>
        simp only [List.length_nil, Nat.cast_zero]
        positivity
      | cons i v =>
        obtain ⟨s, hs⟩ := hv
        have hi : i = 0 := by
          by_contra hi
          simp [plantTree, PlaneTree.plant, hi] at hs
        subst i
        have hv' : t.IsVertex v := by
          refine ⟨s, ?_⟩
          simpa [plantTree, PlaneTree.plant] using hs
        exact_mod_cast (show (0 :: v).length ≤ t.treeHeight + 1 by
          simp [vertex_length_le_treeHeight hv'])
    have hr (v : (plantTree t).1.Vertex) : dist root v = (v.1.length : ℝ) := by
      change (graphDist [] v.1 : ℝ) = _
      simp
    calc
      dist x y ≤ dist x root + dist root y := dist_triangle _ _ _
      _ = (x.1.length : ℝ) + y.1.length := by rw [dist_comm x root, hr, hr]
      _ ≤ _ := by linarith [hlength x, hlength y]

  have clockwiseDissectionGH_diam_le {n : ℕ} (hn : 2 ≤ n)
      (D : ClockwiseDissection (n + 1)) (u : Set.Ioi (0 : ℝ)) :
      ghDiam (clockwiseDissectionGH hn D u) ≤ (u : ℝ) * (n + 1 : ℕ) := by
    let _ := (ClockwiseDissection.graph_connected hn D).metricSpace
    rw [clockwiseDissectionGH, ghDiam_toGHSpace]
    apply diam_scaled_finite_le u (by positivity)
    intro x y
    obtain ⟨p⟩ := (ClockwiseDissection.graph_connected hn D).preconnected x y
    have h := p.toPath.property.length_lt
    rw [Fintype.card_fin] at h
    change ((ClockwiseDissection.graph hn D).dist x y : ℝ) ≤ _
    exact_mod_cast ((SimpleGraph.dist_le p.toPath.val).trans h.le)

  have clockwiseDissectionGH_diam_le_of_good {n : ℕ} (hn : 2 ≤ n)
      (D : ClockwiseDissection (n + 1)) (c : Set.Ioi (0 : ℝ)) :
      letI := (ClockwiseDissection.graph_connected hn D).metricSpace
      ¬ diameterRandomThreshold 1 (n + 1) (plantTree (clockwiseSuccessorDualTree hn D).mirror) ≤
          GromovHausdorff.ghDist (Fin (n + 1))
            (ScaledMetric c (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror))) →
      ghDiam (clockwiseDissectionGH hn D (polygonUnitScale (n + 1) (Nat.succ_pos _))) ≤
        (4 + 2 * (c : ℝ)) * (1 + ((clockwiseSuccessorDualTree hn D).mirror.treeHeight : ℝ) / Real.sqrt n) + 2 := by
    let _ := (ClockwiseDissection.graph_connected hn D).metricSpace
    intro hgood
    let t := (clockwiseSuccessorDualTree hn D).mirror
    let u := polygonUnitScale (n + 1) (Nat.succ_pos n)
    let Y := ScaledMetric c (PlantedLeafPoint (plantTree t))
    let K := 2 * ((t.treeHeight : ℝ) + 1)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hdiamY : Metric.diam (Set.univ : Set Y) ≤ (c : ℝ) * K :=
      diam_scaled_finite_le c hK (fun x y => plantedDist_le_height t x.1 y.1)
    have hplant : plantedDiam (plantTree t) ≤ K := by
      exact Metric.diam_le_of_forall_dist_le hK (fun x _ y _ => plantedDist_le_height t x y)
    have hgh := (lipschitzWith_ghDiam.dist_le_mul
      (GromovHausdorff.toGHSpace (Fin (n + 1))) (GromovHausdorff.toGHSpace Y))
    rw [Real.dist_eq, ghDiam_toGHSpace, ghDiam_toGHSpace] at hgh
    change |Metric.diam (Set.univ : Set (Fin (n + 1))) - Metric.diam (Set.univ : Set Y)| ≤
      2 * GromovHausdorff.ghDist (Fin (n + 1)) Y at hgh
    have hgh' : GromovHausdorff.ghDist (Fin (n + 1)) Y ≤ K + Real.sqrt (n + 1 : ℕ) := by
      refine (lt_of_not_ge hgood).le.trans ?_
      simp only [diameterRandomThreshold, one_mul]
      apply max_le
      · exact hplant.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      · exact le_add_of_nonneg_left hK
    have hD : Metric.diam (Set.univ : Set (Fin (n + 1))) ≤
        (c : ℝ) * K + 2 * (K + Real.sqrt (n + 1 : ℕ)) := by
      linarith [(abs_le.mp hgh).2]
    have hD' : ghDiam (clockwiseDissectionGH hn D u) ≤
        (u : ℝ) * ((c : ℝ) * K + 2 * (K + Real.sqrt (n + 1 : ℕ))) := by
      rw [clockwiseDissectionGH, ghDiam_toGHSpace]
      apply diam_scaled_finite_le u
        (add_nonneg (mul_nonneg c.2.le hK) (by positivity))
      intro x y
      exact (Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
        (Set.mem_univ x) (Set.mem_univ y)).trans hD
    have hsn : 1 ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (show 1 ≤ n by omega))
    have hsm : Real.sqrt (n : ℝ) ≤ Real.sqrt (n + 1 : ℕ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
    have hu : (u : ℝ) = (Real.sqrt (n + 1 : ℕ))⁻¹ := rfl
    have hu' : (u : ℝ) * Real.sqrt (n + 1 : ℕ) = 1 := by rw [hu, inv_mul_cancel₀ (by positivity)]
    have hu1 : (u : ℝ) ≤ 1 := by rw [hu]; exact inv_le_one_of_one_le₀ (hsn.trans hsm)
    have hheight : (u : ℝ) * (t.treeHeight : ℝ) ≤ (t.treeHeight : ℝ) / Real.sqrt n := by
      rw [hu, div_eq_mul_inv, mul_comm (Real.sqrt _ )⁻¹]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsm) (by positivity)
    have hK' : (u : ℝ) * K ≤ 2 * (1 + (t.treeHeight : ℝ) / Real.sqrt n) := by
      dsimp [K]
      linarith
    refine hD'.trans ?_
    calc
      _ = ((c : ℝ) + 2) * ((u : ℝ) * K) + 2 := by
        linear_combination (2 : ℝ) * hu'
      _ ≤ _ := by
        dsimp only [t] at hK'
        nlinarith [mul_le_mul_of_nonneg_left hK' (add_nonneg c.2.le zero_le_two)]
  classical
  let r := 2 * p
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨C, hC, htail⟩ := exists_leafConditionedHeight_polyTail μ hmean hμ1 hexp
    (show 0 < r + 1 by positivity)
  obtain ⟨L, hL, hmoment⟩ := MomentsAuxIntegrals.exists_integral_rpow_bound_of_tail hr hC.le
  obtain ⟨a, B, c, ha, hB, hc, hbad⟩ :=
    ghDist_dissection_plantedLeafSpace_probability_le_stretchedExp μ hmean hμ1 hexp (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨K, hK, hdecay⟩ := MomentsAuxCut.exists_rpow_mul_exp_le
    (show 0 ≤ r / a by positivity) hc
  let cgeo : Set.Ioi (0 : ℝ) :=
    ⟨meanGeodesicIncrement μ.toMeasure, meanGeodesicIncrement_pos μ hmean hμ1⟩
  let A := (4 + 2 * (cgeo : ℝ) + 2) * 2
  have hcgeo : 0 < (cgeo : ℝ) := cgeo.2
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A ^ r * (1 + L) + B * K, by positivity, ?_⟩
  intro n hn h
  let _ : MeasurableSpace (ClockwiseDissection (n + 1)) := ⊤
  let _ : MeasurableSingletonClass (ClockwiseDissection (n + 1)) := ⟨fun _ => trivial⟩
  let P := (clockwiseDissectionPMF μ n h).toMeasure
  let u := polygonUnitScale (n + 1) (Nat.succ_pos n)
  let Q := clockwiseDissectionGHLaw μ hn h u
  let g := fun D : ClockwiseDissection (n + 1) => clockwiseDissectionGH hn D u
  let Y := fun X => ghDiam X ^ r
  have hg : Measurable g := measurable_of_countable _
  have hPmap : (Q : Measure _) = P.map g := by
    ext S hS
    exact (PMF.toMeasure_map_apply g (clockwiseDissectionPMF μ n h) _ hg hS).trans
      (Measure.map_apply hg hS).symm
  have hf : Measurable Y :=
    (lipschitzWith_ghDiam.continuous.measurable).pow measurable_const
  have hIntY : Integrable (fun D => Y (g D)) P := Integrable.of_finite
  have hIntQ : Integrable Y (Q : Measure _) := by
    rw [hPmap]
    exact (integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable).2 hIntY
  refine ⟨hIntQ, ?_⟩
  change (∫ X, Y X ∂(Q : Measure _)) ≤ _
  rw [hPmap, integral_map hg.aemeasurable hf.aestronglyMeasurable]
  let H := fun D : ClockwiseDissection (n + 1) =>
    ((clockwiseSuccessorDualTree hn D).mirror.treeHeight : ℝ) / Real.sqrt n
  have hH (D : ClockwiseDissection (n + 1)) : 0 ≤ H D := by dsimp [H]; positivity
  have hμ0 := ((isCritical_iff_offspringMean_eq_one μ).mpr hmean).apply_zero_ne_zero
    (by simp [hμ1])
  have hT : 0 < leafOnlyNormalizer μ n := (leafOnlyNormalizer_pos_iff_dissection μ hμ0 hn).mpr
    (by simpa only [clockwiseDissectionNormalizer_eq] using h)
  have hmapT : (clockwiseDissectionPMF μ n h).map (clockwiseDissectionEquivLeafOnlyTree hn) = leafOnlyPMF μ n hT :=
    map_clockwiseDissectionPMF_clockwiseDissectionEquivLeafOnlyTree μ hn hT
  have hPmeasure (S : Set (ClockwiseDissection (n + 1))) :
      P S = (clockwiseDissectionPMF μ n h).toOuterMeasure S :=
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet
  have hHeightTail (s : ℝ) (hs : 0 < s) :
      P {D | s ≤ H D} ≤ ENNReal.ofReal (C / s ^ (r + 1)) := by
    let T : Set (LeafOnlyTree n) := {t | s * Real.sqrt (n : ℝ) ≤ (t.1.treeHeight : ℝ)}
    have hpre : {D | s ≤ H D} = (clockwiseDissectionEquivLeafOnlyTree hn) ⁻¹' T := by
      ext D
      simp only [H, T, Set.mem_preimage, Set.mem_ofPred_eq, clockwiseDissectionEquivLeafOnlyTree_apply,
        val_clockwiseMirroredDualLeafTree]
      exact le_div_iff₀ (by positivity)
    rw [hPmeasure, hpre, ← PMF.toOuterMeasure_map_apply, hmapT]
    have hpt : (leafOnlyPMF μ n hT).toOuterMeasure T ≤ 1 := by
      rw [PMF.toOuterMeasure_apply, ← PMF.tsum_coe (leafOnlyPMF μ n hT)]
      apply ENNReal.tsum_le_tsum
      intro t
      by_cases ht : t ∈ T <;> simp [ht]
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hpt)]
    exact ENNReal.ofReal_le_ofReal (htail n hT s hs)
  obtain ⟨hIntH, hHm⟩ := hmoment P H (measurable_of_countable _) hH hHeightTail
  let E : Set (ClockwiseDissection (n + 1)) := {D |
    letI := (ClockwiseDissection.graph_connected hn D).metricSpace
    diameterRandomThreshold 1 (n + 1) (plantTree (clockwiseSuccessorDualTree hn D).mirror) ≤
      GromovHausdorff.ghDist (Fin (n + 1))
        (ScaledMetric cgeo (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror)))}
  have hEmeas : MeasurableSet E := (Set.to_countable _).measurableSet
  have hPbad : P.real E ≤ B * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ a) := by
    rw [measureReal_def, hPmeasure]
    exact hbad n hn h
  have hRough (D : ClockwiseDissection (n + 1)) : ghDiam (g D) ≤ (n + 1 : ℕ) := by
    have hu : (u : ℝ) ≤ 1 := by
      change (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ ≤ 1
      apply inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le ?_)
      exact_mod_cast (show 1 ≤ n + 1 by omega)
    exact (clockwiseDissectionGH_diam_le hn D u).trans (mul_le_of_le_one_left (by positivity) hu)
  let W := fun D => A ^ r * (1 + H D ^ r) +
      E.indicator (fun _ => (((n + 1 : ℕ) : ℝ)) ^ r) D
  have hPoint (D : ClockwiseDissection (n + 1)) : Y (g D) ≤ W D := by
    by_cases hDe : D ∈ E
    · simp only [W, Set.indicator_of_mem hDe]
      exact (Real.rpow_le_rpow Metric.diam_nonneg (hRough D) hr.le).trans
        (le_add_of_nonneg_left (by positivity))
    · have hd := clockwiseDissectionGH_diam_le_of_good hn D cgeo hDe
      have hGood : ghDiam (g D) ≤ max A (A * H D) := by
        dsimp only [g, H, A] at hd ⊢
        exact hd.trans (by
          rcases le_total (H D) 1 with h | h
          · apply le_max_of_le_left
            dsimp only [H] at h
            nlinarith [cgeo.2, hH D]
          · apply le_max_of_le_right
            dsimp only [H] at h
            nlinarith [cgeo.2, hH D])
      have hpw := Real.rpow_le_rpow Metric.diam_nonneg hGood hr.le
      refine hpw.trans ?_
      simp only [W, Set.indicator_of_notMem hDe, add_zero]
      rcases le_total A (A * H D) with hle | hle
      · rw [max_eq_right hle, Real.mul_rpow hA.le (hH D)]
        gcongr
        linarith
      · rw [max_eq_left hle]
        exact le_mul_of_one_le_right (by positivity) (by linarith [Real.rpow_nonneg (hH D) r])
  have hIntW : Integrable W P := Integrable.of_finite
  have hdec : (((n + 1 : ℕ) : ℝ)) ^ r * P.real E ≤ B * K := by
    have hnN : 0 ≤ ((n + 1 : ℕ) : ℝ) := by positivity
    have hb := hdecay (((n + 1 : ℕ) : ℝ) ^ a) (by positivity)
    rw [← Real.rpow_mul hnN, mul_div_cancel₀ _ ha.ne'] at hb
    exact (mul_le_mul_of_nonneg_left hPbad (by positivity)).trans (by nlinarith)
  calc
    _ ≤ ∫ D, W D ∂P := integral_mono hIntY hIntW hPoint
    _ = A ^ r * (1 + ∫ D, H D ^ r ∂P) + (((n + 1 : ℕ) : ℝ)) ^ r * P.real E := by
      rw [show W = _ from rfl, integral_add Integrable.of_finite Integrable.of_finite,
        integral_const_mul, integral_add (integrable_const _) hIntH, integral_const,
        integral_indicator_const _ hEmeas]
      simp [mul_comm]
    _ ≤ _ := by gcongr

/-- Every positive real diameter-power moment converges along admissible polygon sizes, with
its finite-size and limit integrals finite. This is the `F = ghDiam ^ p`, `C = 1` specialization
of the general functional statement, though its proof need not use that theorem.. -/
theorem tendsto_dissection_integral_diameter_pow (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, 2 ≤ q k)
    (hμq : ∀ k, 0 < clockwiseDissectionNormalizer μ (q k)) {p : ℝ} (hp : 0 < p) :
    (∀ k, Integrable (fun X => ghDiam X ^ p)
      (clockwiseDissectionGHLaw μ (hq k) (hμq k)
        (polygonUnitScale (q k + 1) (Nat.succ_pos _)) : Measure _)) ∧
    Integrable (fun X => ghDiam X ^ p)
      (scaledCrtGHLaw (leafConditionedTreeScale μ * meanGeodesicIncrement μ.toMeasure)
        (mul_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
          (meanGeodesicIncrement_pos μ hmean hμ1)) : Measure _) ∧
    Tendsto (fun k => ∫ X, ghDiam X ^ p
      ∂(clockwiseDissectionGHLaw μ (hq k) (hμq k)
        (polygonUnitScale (q k + 1) (Nat.succ_pos _)) : Measure _)) atTop
      (𝓝 (∫ X, ghDiam X ^ p
        ∂(scaledCrtGHLaw (leafConditionedTreeScale μ * meanGeodesicIncrement μ.toMeasure)
          (mul_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
            (meanGeodesicIncrement_pos μ hmean hμ1)) : Measure _))) := by
  obtain ⟨B, hB, hbound⟩ := exists_uniform_integral_diameter_rpow_bound μ hmean hμ1 hexp hp
  let F := fun X => ghDiam X ^ p
  have hF0 (X : GromovHausdorff.GHSpace) : 0 ≤ F X :=
    Real.rpow_nonneg Metric.diam_nonneg _
  have hF : Continuous F :=
    lipschitzWith_ghDiam.continuous.rpow_const (fun X => Or.inr hp.le)
  have hsq (X : GromovHausdorff.GHSpace) : F X ^ 2 = ghDiam X ^ (2 * p) := by
    dsimp [F]
    have hD : 0 ≤ ghDiam X := Metric.diam_nonneg
    rw [← Real.rpow_two, ← Real.rpow_mul hD, mul_comm p (2 : ℝ)]
  exact MomentsAuxIntegrals.tendsto_integral_of_uniform_square _ _
    (clockwiseDissection_gh_tendsto μ hmean hμ1 hexp hqtop hq hμq) F hF hF0 hB.le
    (fun k => by simpa only [hsq] using (hbound (q k) (hq k) (hμq k)).1)
    (fun k => by simpa only [hsq] using (hbound (q k) (hq k) (hμq k)).2)

/-- [CurienHaasKortchemski2015], `prop:moments`: expectations of nonnegative continuous
functionals dominated by positive diameter powers converge along admissible polygon sizes.
Nonnegativity includes zero, so the singleton is not excluded. No positivity premise on `C` is
needed: when `C ≤ 0`, nonnegativity and domination force `F = 0`.. -/
theorem tendsto_dissection_integral_of_diameter_bound (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, 2 ≤ q k)
    (hμq : ∀ k, 0 < clockwiseDissectionNormalizer μ (q k))
    (F : GromovHausdorff.GHSpace → ℝ) (hFcont : Continuous F) (hFnonneg : ∀ X, 0 ≤ F X)
    {C p : ℝ} (hp : 0 < p) (hF : ∀ X, F X ≤ C * ghDiam X ^ p) :
    (∀ k, Integrable F
      (clockwiseDissectionGHLaw μ (hq k) (hμq k)
        (polygonUnitScale (q k + 1) (Nat.succ_pos _)) : Measure _)) ∧
    Integrable F
      (scaledCrtGHLaw (leafConditionedTreeScale μ * meanGeodesicIncrement μ.toMeasure)
        (mul_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
          (meanGeodesicIncrement_pos μ hmean hμ1)) : Measure _) ∧
    Tendsto (fun k => ∫ X, F X
      ∂(clockwiseDissectionGHLaw μ (hq k) (hμq k)
        (polygonUnitScale (q k + 1) (Nat.succ_pos _)) : Measure _)) atTop
      (𝓝 (∫ X, F X
        ∂(scaledCrtGHLaw (leafConditionedTreeScale μ * meanGeodesicIncrement μ.toMeasure)
          (mul_pos (leafConditionedTreeScale_pos μ hmean hμ1 hexp)
            (meanGeodesicIncrement_pos μ hmean hμ1)) : Measure _))) := by
  obtain ⟨B, hB, hbound⟩ := exists_uniform_integral_diameter_rpow_bound μ hmean hμ1 hexp hp
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  let Q := fun k => clockwiseDissectionGHLaw μ (hq k) (hμq k)
    (polygonUnitScale (q k + 1) (Nat.succ_pos _))
  have hdom2 (X : GromovHausdorff.GHSpace) :
      F X ^ 2 ≤ K ^ 2 * ghDiam X ^ (2 * p) := by
    have hD : 0 ≤ ghDiam X := Metric.diam_nonneg
    have hd : F X ≤ K * ghDiam X ^ p := (hF X).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hD _))
    calc
      _ ≤ (K * ghDiam X ^ p) ^ 2 := pow_le_pow_left₀ (hFnonneg X) hd 2
      _ = _ := by
        rw [mul_pow, ← Real.rpow_two (ghDiam X ^ p), ← Real.rpow_mul hD,
          mul_comm p (2 : ℝ)]
  have hDint (k : ℕ) : Integrable (fun X => K ^ 2 * ghDiam X ^ (2 * p))
      (Q k : Measure _) := (hbound (q k) (hq k) (hμq k)).1.const_mul _
  have hInt (k : ℕ) : Integrable (fun X => F X ^ 2) (Q k : Measure _) := by
    apply (hDint k).mono' (hFcont.pow 2).measurable.aestronglyMeasurable
    exact Eventually.of_forall fun X => by
      change ‖F X ^ 2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hdom2 X
  have hVal (k : ℕ) : (∫ X, F X ^ 2 ∂(Q k : Measure _)) ≤ K ^ 2 * B := by
    calc
      _ ≤ ∫ X, K ^ 2 * ghDiam X ^ (2 * p) ∂(Q k : Measure _) :=
        integral_mono (hInt k) (hDint k) hdom2
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hbound (q k) (hq k) (hμq k)).2 (sq_nonneg _)
  exact MomentsAuxIntegrals.tendsto_integral_of_uniform_square _ _
    (clockwiseDissection_gh_tendsto μ hmean hμ1 hexp hqtop hq hμq) F hFcont hFnonneg
    (mul_nonneg (sq_nonneg _) hB.le) hInt hVal

end BGW.Combinatorics.Dissection
