/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxTruncatedLimit
import BGW.Fragmentation.BrownianCutDistanceLawAuxAnnealedRooted
import BGW.Fragmentation.BrownianCutDistanceLawAuxTruncatedLawIntegrands
import Mathlib.MeasureTheory.Measure.LevyConvergence
import BGW.Fragmentation.BrownianCutDistanceLawAuxTruncatedLawFixedTime

/-!
# Mixed moments for bounded truncation coordinates
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction
open scoped BGW.Combinatorics.CayleyPairDistance

noncomputable section

section MixedMoments

variable {A ι : Type*} [MetricSpace A]

private def liftFirst (f : A →ᵇ ℝ) : (A × (ι → ℝ)) →ᵇ ℝ :=
  f.compContinuous ⟨Prod.fst, continuous_fst⟩

private def boundedCoordinate {B : ℝ} (p : ι × Ici B) :
    (A × (ι → ℝ)) →ᵇ ℝ :=
  let c := max (p.2.val : ℝ) 0
  ofNormedAddCommGroup (fun x => max (-c) (min c (x.2 p.1)))
    (continuous_const.max (continuous_const.min ((continuous_apply _).comp continuous_snd)))
    c (fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (neg_le_self (le_max_right _ _))
        (min_le_left _ _)⟩)

private def momentGenerators (B : ℝ) : Set ((A × (ι → ℝ)) →ᵇ ℝ) :=
  range liftFirst ∪ range (boundedCoordinate (B := B))

private def mixedMonomial {B : ℝ} (f : A →ᵇ ℝ) (L : List (ι × Ici B)) :
    (A × (ι → ℝ)) →ᵇ ℝ :=
  liftFirst f * (L.map boundedCoordinate).prod

private theorem mixedMonomial_apply {B : ℝ} (f : A →ᵇ ℝ) (L : List (ι × Ici B))
    (x : A × (ι → ℝ)) :
    mixedMonomial f L x = f x.1 *
      (L.map fun p => boundedCoordinate (A := A) p x).prod := by
  have he : ∀ L : List (ι × Ici B),
      (L.map (boundedCoordinate (A := A))).prod x =
        (L.map fun p => boundedCoordinate (A := A) p x).prod := by
    intro L
    induction L with
    | nil => simp
    | cons p L ih =>
      simp only [List.map_cons, List.prod_cons, BoundedContinuousFunction.mul_apply, ih]
  exact congrArg (fun r : ℝ => f x.1 * r) (he L)

private theorem monomial_of_closure {B : ℝ} {g : (A × (ι → ℝ)) →ᵇ ℝ}
    (hg : g ∈ Submonoid.closure ((momentGenerators B) ∪ star (momentGenerators B))) :
    ∃ (f : A →ᵇ ℝ) (L : List (ι × Ici B)), g = mixedMonomial f L := by
  induction hg using Submonoid.closure_induction with
  | mem g hg =>
    have hg' : g ∈ momentGenerators B := by
      rcases hg with h | h
      · exact h
      · have he : star g = g := by ext x; simp
        simpa only [Set.mem_star, he] using h
    rcases hg' with ⟨f, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨f, [], by simp [mixedMonomial]⟩
    · refine ⟨1, [p], ?_⟩
      ext x
      simp [mixedMonomial_apply]
  | one =>
    refine ⟨1, [], ?_⟩
    ext x
    simp [mixedMonomial_apply]
  | mul g h _ _ hg hh =>
    obtain ⟨f, L, rfl⟩ := hg
    obtain ⟨u, M, rfl⟩ := hh
    refine ⟨f * u, L ++ M, ?_⟩
    ext x
    simp only [mixedMonomial_apply, BoundedContinuousFunction.mul_apply,
      List.map_append, List.prod_append]
    ring

private theorem momentAlgebra_separatesPoints (B : ℝ) :
    ((StarAlgebra.adjoin ℝ (momentGenerators (A := A) (ι := ι) B)).map
      (toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  intro x y hxy
  have hgen {g : (A × (ι → ℝ)) →ᵇ ℝ}
      (hg : g ∈ momentGenerators B) (hne : g x ≠ g y) :
      ∃ (f : A × (ι → ℝ) → ℝ), f ∈
          (fun c : C(A × (ι → ℝ), ℝ) => (c : A × (ι → ℝ) → ℝ)) ''
            (↑((StarAlgebra.adjoin ℝ (momentGenerators (A := A) (ι := ι) B)).map
              (toContinuousMapStarₐ ℝ)) : Set C(A × (ι → ℝ), ℝ)) ∧ f x ≠ f y :=
    ⟨g, ⟨toContinuousMapStarₐ ℝ g, StarSubalgebra.mem_map.mpr
      ⟨g, StarAlgebra.subset_adjoin ℝ _ hg, rfl⟩, rfl⟩, hne⟩
  by_cases h : x.1 = y.1
  · have hy : x.2 ≠ y.2 := fun hh => hxy (Prod.ext h hh)
    obtain ⟨i, hi⟩ : ∃ i, x.2 i ≠ y.2 i := by
      by_contra! h
      exact hy (funext h)
    let R : ℝ := max B (max |x.2 i| |y.2 i|)
    let p : ι × Ici B := (i, ⟨R, le_max_left _ _⟩)
    have hR : 0 ≤ R := (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_right _ _))
    apply hgen (Or.inr ⟨p, rfl⟩)
    have hx : |x.2 i| ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have hy : |y.2 i| ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    change max (-max R 0) (min (max R 0) (x.2 i)) ≠
      max (-max R 0) (min (max R 0) (y.2 i))
    rwa [max_eq_left hR, min_eq_right (abs_le.mp hx).2, min_eq_right (abs_le.mp hy).2,
      max_eq_right (abs_le.mp hx).1, max_eq_right (abs_le.mp hy).1]
  · let f : A →ᵇ ℝ := ofNormedAddCommGroup (fun z => min 1 (dist z x.1))
      (continuous_const.min (continuous_id.dist continuous_const)) 1 (fun z => by
        rw [Real.norm_of_nonneg (le_min zero_le_one dist_nonneg)]
        exact min_le_left _ _)
    apply hgen (Or.inl ⟨f, rfl⟩)
    change min 1 (dist x.1 x.1) ≠ min 1 (dist y.1 x.1)
    rw [dist_self, min_eq_right zero_le_one]
    exact (lt_min zero_lt_one (dist_pos.mpr (Ne.symm h))).ne

private theorem compact_mixedMoments_tight
    [MeasurableSpace A] [BorelSpace A] [CompleteSpace A] [PolishSpace A]
    (μ : ℕ → ProbabilityMeasure (A × (ι → ℝ))) (ν : ProbabilityMeasure (A × (ι → ℝ)))
    (B : ℝ)
    (hfirst : Tendsto (fun n => (μ n).map Prod.fst) atTop (𝓝 (ν.map Prod.fst)))
    (hcut : ∀ n, ∀ᵐ z ∂(μ n : Measure (A × (ι → ℝ))), ∀ i, |z.2 i| ≤ B) :
    IsTightMeasureSet (range fun n => (μ n : Measure (A × (ι → ℝ)))) := by
  let S := range (fun n => (μ n).map Prod.fst)
  have hc : IsCompact (closure S) :=
    hfirst.isCompact_insert_range.closure.of_isClosed_subset isClosed_closure
      (closure_mono (subset_insert _ _))
  have ht := isTightMeasureSet_of_isCompact_closure hc
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨K, hK, hεK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
  let C := (Set.pi univ (fun _ : ι => Icc (-B) B))
  refine ⟨K ×ˢ C, hK.prod (isCompact_univ_pi fun _ => isCompact_Icc), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hC : ∀ᵐ z ∂(μ n : Measure (A × (ι → ℝ))), z.2 ∈ C := by
    filter_upwards [hcut n] with z hz
    exact mem_univ_pi.mpr fun i => abs_le.mp (hz i)
  have he : (K ×ˢ C)ᶜ =ᵐ[(μ n : Measure (A × (ι → ℝ)))] (Prod.fst ⁻¹' Kᶜ) := by
    filter_upwards [hC] with z hz
    exact propext (by simp [hz])
  rw [measure_congr he, ← Measure.map_apply measurable_fst hK.isClosed.measurableSet.compl]
  exact hεK _ ⟨_, ⟨n, rfl⟩, rfl⟩

/-- On a common bounded box in the second coordinate, convergence of mixed moments weighted by
bounded continuous tests of the first coordinate yields joint weak convergence. -/
private theorem tendsto_of_compact_mixedMoments
    [Fintype ι] [MeasurableSpace A] [BorelSpace A] [CompleteSpace A] [PolishSpace A]
    (μ : ℕ → ProbabilityMeasure (A × (ι → ℝ))) (ν : ProbabilityMeasure (A × (ι → ℝ)))
    (B : ℝ) (hB : 0 ≤ B)
    (hfirst : Tendsto (fun n => (μ n).map Prod.fst) atTop (𝓝 (ν.map Prod.fst)))
    (hcut : ∀ n, ∀ᵐ z ∂(μ n : Measure (A × (ι → ℝ))), ∀ i, |z.2 i| ≤ B)
    (hlimit : ∀ᵐ z ∂(ν : Measure (A × (ι → ℝ))), ∀ i, |z.2 i| ≤ B)
    (hmoment : ∀ (f : A →ᵇ ℝ) (L : List ι),
      Tendsto (fun n => ∫ z, f z.1 * (L.map z.2).prod ∂(μ n : Measure (A × (ι → ℝ))))
        atTop (𝓝 (∫ z, f z.1 * (L.map z.2).prod ∂(ν : Measure (A × (ι → ℝ)))))) :
    Tendsto μ atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℝ
    (compact_mixedMoments_tight μ ν B hfirst hcut) (momentAlgebra_separatesPoints B)
  intro g hg
  let gens : Set ((A × (ι → ℝ)) →ᵇ ℝ) := momentGenerators B
  have hgs : g ∈ Submodule.span ℝ (↑(Submonoid.closure (gens ∪ star gens)) :
      Set ((A × (ι → ℝ)) →ᵇ ℝ)) := by
    change g ∈ (StarAlgebra.adjoin ℝ (momentGenerators B)).toSubalgebra.toSubmodule at hg
    rw [StarAlgebra.adjoin_eq_span] at hg
    exact hg
  clear hg
  induction hgs using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨f, L, rfl⟩ := monomial_of_closure hg
    have hex (z : A × (ι → ℝ)) (hz : ∀ i, |z.2 i| ≤ B) :
        mixedMonomial f L z = f z.1 * ((L.map Prod.fst).map z.2).prod := by
      rw [mixedMonomial_apply, List.map_map]
      congr 2
      apply List.map_congr_left
      intro p _
      have hR : 0 ≤ p.2.val := hB.trans p.2.property
      have hh := abs_le.mp ((hz p.1).trans p.2.property)
      change max (-max (p.2.val : ℝ) 0) (min (max (p.2.val : ℝ) 0) (z.2 p.1)) = z.2 p.1
      rw [max_eq_left hR, min_eq_right hh.2, max_eq_right hh.1]
    have hn (n : ℕ) := integral_congr_ae ((hcut n).mono fun z hz => hex z hz)
    have hl := integral_congr_ae (hlimit.mono fun z hz => hex z hz)
    simpa only [hn, hl] using hmoment f (L.map Prod.fst)
  | zero => simp
  | add g h _ _ hg hh =>
    simp_rw [BoundedContinuousFunction.add_apply]
    simp_rw [integral_add (BoundedContinuousFunction.integrable _ _)
      (BoundedContinuousFunction.integrable _ _)]
    exact hg.add hh
  | smul r g _ hg =>
    simp_rw [BoundedContinuousFunction.smul_apply, integral_smul]
    exact hg.const_smul r

end MixedMoments

private theorem cut_integral_bound (T : ℝ≥0) (s : Set ℝ)
    (hs : s ⊆ Ioc (0 : ℝ) (T : ℝ)) (F : ℝ → ℝ)
    (hF : ∀ t, ‖F t‖ ≤ 2) :
    |∫ t in s, F t| ≤ 2 * (T : ℝ) := by
  have hfin : (volume : Measure ℝ) (Ioc (0 : ℝ) (T : ℝ)) < ⊤ := measure_Ioc_lt_top
  have hf := measure_ne_top_of_subset hs hfin.ne
  have h := norm_setIntegral_le_of_norm_le_const hf.lt_top (fun t _ => hF t)
  rw [Real.norm_eq_abs] at h
  have hm := measureReal_mono hs hfin.ne
  rw [Real.volume_real_Ioc, sub_zero, max_eq_left (NNReal.coe_nonneg T)] at hm
  exact h.trans (by nlinarith)

private theorem cayleyTruncatedCutMatrix_abs_le {n k : ℕ} (tree : LabelledTree n)
    (τ : tree.1.edgeSet → ℝ) (marks : Fin (k + 1) → Fin n) (T : ℝ≥0)
    (i j : Fin (k + 2)) : |cayleyTruncatedCutMatrix tree τ marks T i j| ≤ 2 * (T : ℝ) := by
  let f (i : Fin (k + 1)) (t : ℝ) := ((cayleyComponent tree τ t.toNNReal (marks i)).card : ℝ) / n
  have hf (i : Fin (k + 1)) (t : ℝ) : f i t ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by dsimp only [f]; positivity, ?_⟩
    have hc := (Finset.card_le_univ (cayleyComponent tree τ t.toNNReal (marks i)))
    change ((cayleyComponent tree τ t.toNNReal (marks i)).card : ℝ) / n ≤ 1
    exact div_le_one_of_le₀ (by simpa only [Fintype.card_fin, Nat.cast_le] using
      (show ((cayleyComponent tree τ t.toNNReal (marks i)).card : ℝ) ≤
        (Fintype.card (Fin n) : ℝ) by exact_mod_cast hc)) (Nat.cast_nonneg _)
  have hroot (a : Fin (k + 1)) : |∫ t in Ioc (0 : ℝ) (T : ℝ), f a t| ≤ 2 * (T : ℝ) :=
    cut_integral_bound T _ Subset.rfl _ fun t => by
      rw [Real.norm_of_nonneg (hf a t).1]
      exact (hf a t).2.trans (by norm_num)
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun b => ?_) j
    · simp [cayleyTruncatedCutMatrix]
    · exact hroot b
  · refine Fin.cases ?_ (fun b => ?_) j
    · exact hroot a
    · simp only [cayleyTruncatedCutMatrix, Fin.cases_succ]
      split_ifs
      · simp
      · apply cut_integral_bound T _ (fun t ht => ⟨(by positivity : 0 ≤
          (cayleySeparationTime tree τ (marks a) (marks b) : ℝ)).trans_lt ht.1, ht.2⟩)
        intro t
        change ‖f a t + f b t‖ ≤ 2
        rw [Real.norm_of_nonneg (add_nonneg (hf a t).1 (hf b t).1)]
        linarith [(hf a t).2, (hf b t).2]

private theorem brownianTruncatedCutMatrix_abs_le (k : ℕ) (T : ℝ≥0)
    (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval) (points : RainSlab → FiniteSlab)
    (i j : Fin (k + 2)) :
    |brownianTruncatedCutMatrix k T e v points i j| ≤ 2 * (T : ℝ) := by
  let f := brownianCutMass e v points
  have hf (i : ℕ) (t : ℝ) : f i t ∈ Icc (0 : ℝ) 1 := by
    unfold f brownianCutMass fullComponentMass
    exact ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans (by simp)⟩
  have hroot (a : Fin (k + 1)) :
      |∫ t in Ioc (0 : ℝ) (T : ℝ), f a.val t| ≤ 2 * (T : ℝ) :=
    cut_integral_bound T _ Subset.rfl _ fun t => by
      rw [Real.norm_of_nonneg (hf a.val t).1]
      exact (hf a.val t).2.trans (by norm_num)
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun b => ?_) j
    · simp [brownianTruncatedCutMatrix]
    · exact hroot b
  · refine Fin.cases ?_ (fun b => ?_) j
    · exact hroot a
    · simp only [brownianTruncatedCutMatrix, Fin.cases_succ]
      apply cut_integral_bound T _ (fun _ ht => ht.1)
      intro t
      change ‖f a.val t + f b.val t‖ ≤ 2
      rw [Real.norm_of_nonneg (add_nonneg (hf a.val t).1 (hf b.val t).1)]
      linarith [(hf a.val t).2, (hf b.val t).2]

private def jointCayley {n k p q : ℕ} (hn : 0 < n) (H : Fin q → ℝ≥0)
    (x : CayleyMarkedInput n (k + p)) : CayleyBrownianJointOutput k p q :=
  (cayleyRootedInputMatrix hn x, fun l =>
    cayleyTruncatedCutMatrix x.1 (fun f => x.2.2 (.inl f.val))
      (fun i => cayleyRootedMarks hn x (Fin.castLE (by omega) i)) (H l))

private theorem measurable_jointCayley {n k p q : ℕ} (hn : 0 < n) (H : Fin q → ℝ≥0) :
    Measurable (jointCayley (k := k) (p := p) hn H) := by
  let c : Fin k → Fin (k + p) := Fin.castLE (Nat.le_add_right k p)
  let c' : Fin (k + 1) → Fin (k + p + 1) :=
    Fin.castLE (Nat.succ_le_succ (Nat.le_add_right k p))
  let R (x : CayleyMarkedInput n (k + p)) : CayleyMarkedInput n k :=
    (x.1, fun i => x.2.1 (c i), x.2.2)
  have hc : Measurable (fun x : CayleyMarkedInput n (k + p) => fun i => x.2.1 (c i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply (c i)).comp measurable_snd.fst
  have hR : Measurable R := measurable_fst.prodMk (hc.prodMk measurable_snd.snd)
  have he (x : CayleyMarkedInput n (k + p)) :
      (fun i => cayleyRootedMarks hn x (c' i)) = cayleyRootedMarks hn (R x) := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  have ht (l : Fin q) : Measurable (fun x : CayleyMarkedInput n (k + p) =>
      cayleyTruncatedCutMatrix x.1 (fun f => x.2.2 (.inl f.val))
        (fun i => cayleyRootedMarks hn x (c' i)) (H l)) := by
    have hh := (measurable_cayleyTruncatedCutMatrix hn k (H l)).comp hR
    have hfun : (fun x : CayleyMarkedInput n (k + p) =>
        cayleyTruncatedCutMatrix x.1 (fun f => x.2.2 (.inl f.val))
          (cayleyRootedMarks hn (R x)) (H l)) =
        (fun x => cayleyTruncatedCutMatrix x.1 (fun f => x.2.2 (.inl f.val))
          (fun i => cayleyRootedMarks hn x (c' i)) (H l)) := by
      funext x
      rw [he x]
    change Measurable (fun x : CayleyMarkedInput n (k + p) =>
      cayleyTruncatedCutMatrix x.1 (fun f => x.2.2 (.inl f.val))
        (cayleyRootedMarks hn (R x)) (H l)) at hh
    exact hfun ▸ hh
  exact (measurable_cayleyRootedInputMatrix hn _).prodMk (Measurable.of_eval ht)

private theorem probabilityMap_map {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : AEMeasurable f (μ : Measure A)) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact hg.aemeasurable.map_map_of_aemeasurable hf

private def jointBrownian {k p q : ℕ} (H : Fin q → ℝ≥0)
    (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval) (points : RainSlab → FiniteSlab) :
    CayleyBrownianJointOutput k p q :=
  (brownianRootedInputMatrix (k + p) e v, fun l => brownianTruncatedCutMatrix k (H l) e v points)

private abbrev CutCoordinate (k q : ℕ) := Fin q × Fin (k + 2) × Fin (k + 2)

private abbrev InputCoordinate (k p : ℕ) := Fin (k + p + 1) → Fin (k + p + 1) → ℝ

private def flattenCut {k p q : ℕ} (z : CayleyBrownianJointOutput k p q) :
    InputCoordinate k p × (CutCoordinate k q → ℝ) :=
  (z.1, fun a => z.2 a.1 a.2.1 a.2.2)

private def unflattenCut {k p q : ℕ} (z : InputCoordinate k p × (CutCoordinate k q → ℝ)) :
    CayleyBrownianJointOutput k p q :=
  (z.1, fun l i j => z.2 (l, i, j))

private theorem continuous_flattenCut (k p q : ℕ) :
    Continuous (flattenCut (k := k) (p := p) (q := q)) := by
  exact continuous_fst.prodMk
    (continuous_pi fun ⟨l, i, j⟩ =>
      (continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_apply l).comp continuous_snd)))

private theorem continuous_unflattenCut (k p q : ℕ) :
    Continuous (unflattenCut (k := k) (p := p) (q := q)) := by
  exact continuous_fst.prodMk
    (continuous_pi fun l => continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply (l, i, j)).comp continuous_snd)

section

variable {Ω : Type*} [MeasurableSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(unitInterval, ℝ)} {v : Ω → ℕ → unitInterval}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

private theorem brownian_jointFirst_law (hP : IsBrownianCutRainSource P e v points ξ) (k p : ℕ) :
    P.map (fun ω => show InputCoordinate k p from
      brownianRootedInputMatrix (k + p) (e ω) (v ω)) =
    brownianMarkCoordinatesLaw.map (fun z => show InputCoordinate k p from
      brownianRootedInputMatrix (k + p) z.1 z.2) := by
  let f (z : C(unitInterval, ℝ) × (ℕ → unitInterval)) : InputCoordinate k p :=
    brownianRootedInputMatrix (k + p) z.1 z.2
  have hf : Measurable f := measurable_brownianRootedInputMatrix (k + p)
  apply ProbabilityMeasure.toMeasure_injective
  change (P : Measure Ω).map (f ∘ fun ω => (e ω, v ω)) = _
  rw [← Measure.map_map hf (hP.measurable_excursion.prodMk hP.measurable_times),
    hP.independent_excursion_times.map_prod_eq_prod_map_map
      hP.measurable_excursion.aemeasurable hP.measurable_times.aemeasurable,
    hP.excursion_law, hP.time_law]
  rfl

/-- The remaining mixed moments suffice for the joint law. This reduction uses a uniform
box for the cut coordinates and the annealed input law for tightness of the first factor. -/
private theorem tendsto_joint_of_weighted_cut_moments
    (hP : IsBrownianCutRainSource P e v points ξ) (k p q : ℕ) (H : Fin q → ℝ≥0)
    (hmeas : ∀ (k : ℕ) (T : ℝ≥0),
      AEMeasurable (fun ω => brownianTruncatedCutMatrix k T (e ω) (v ω) (points ω))
        (P : Measure Ω))
    (hinput : Tendsto (fun n : ℕ =>
      (cayleyMarkedInputLaw (Nat.zero_lt_succ n) (k + p)).map
        (fun x => show InputCoordinate k p from
          cayleyRootedInputMatrix (Nat.zero_lt_succ n) x)) atTop
      (𝓝 (brownianMarkCoordinatesLaw.map (fun z => show InputCoordinate k p from
        brownianRootedInputMatrix (k + p) z.1 z.2))))
    (hmoment : ∀ (f : InputCoordinate k p →ᵇ ℝ) (L : List (CutCoordinate k q)),
      Tendsto (fun n : ℕ =>
        let J := flattenCut ∘ jointCayley (k := k) (p := p) (Nat.zero_lt_succ n) H
        ∫ x, f (J x).1 * (L.map (J x).2).prod ∂cayleyMarkedInputMeasure (n + 1) (k + p))
        atTop (𝓝 (∫ ω,
          let J := flattenCut (jointBrownian (k := k) (p := p) H (e ω) (v ω) (points ω))
          f J.1 * (L.map J.2).prod ∂(P : Measure Ω)))) :
    Tendsto (fun n : ℕ => (cayleyMarkedInputLaw (Nat.zero_lt_succ n) (k + p)).map
      (jointCayley (Nat.zero_lt_succ n) H)) atTop
      (𝓝 (P.map (fun ω => jointBrownian (k := k) (p := p) H (e ω) (v ω) (points ω)))) := by
  let κ (n : ℕ) := cayleyMarkedInputLaw (Nat.zero_lt_succ n) (k + p)
  let F (n : ℕ) := jointCayley (k := k) (p := p) (Nat.zero_lt_succ n) H
  let G (ω : Ω) := jointBrownian (k := k) (p := p) H (e ω) (v ω) (points ω)
  let E := InputCoordinate k p × (CutCoordinate k q → ℝ)
  let A (n : ℕ) : CayleyMarkedInput (n + 1) (k + p) → E := flattenCut ∘ F n
  let C : Ω → E := flattenCut ∘ G
  let μ n := (κ n).map (A n)
  let ν := P.map C
  have hF (n : ℕ) : Measurable (F n) := measurable_jointCayley _ _
  have hG : AEMeasurable G (P : Measure Ω) :=
    ((measurable_brownianRootedInputMatrix _).comp
      (hP.measurable_excursion.prodMk hP.measurable_times)).aemeasurable.prodMk
      (AEMeasurable.of_eval fun l => hmeas k (H l))
  have hA (n : ℕ) : Measurable (A n) :=
    (continuous_flattenCut k p q).measurable.comp (hF n)
  have hC : AEMeasurable C (P : Measure Ω) :=
    (continuous_flattenCut k p q).measurable.comp_aemeasurable hG
  let T := Finset.univ.sup H
  have hT (l : Fin q) : H l ≤ T := Finset.le_sup (Finset.mem_univ l)
  have hbox : MeasurableSet {z : E | ∀ a : CutCoordinate k q, |z.2 a| ≤ 2 * (T : ℝ)} :=
    (Measurable.forall fun a => Measurable.le'
      (((measurable_pi_apply a).comp (measurable_snd : Measurable (Prod.snd : E → _))).norm)
      (measurable_const (a := 2 * (T : ℝ)))).setOf
  have hμ (n : ℕ) : ∀ᵐ z ∂(μ n : Measure E), ∀ a, |z.2 a| ≤ 2 * (T : ℝ) := by
    rw [ProbabilityMeasure.toMeasure_map, ae_map_iff (hA n).aemeasurable hbox]
    exact ae_of_all _ fun x ⟨l, i, j⟩ =>
      (cayleyTruncatedCutMatrix_abs_le _ _ _ (H l) i j).trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hT l)) (by norm_num))
  have hν : ∀ᵐ z ∂(ν : Measure E), ∀ a, |z.2 a| ≤ 2 * (T : ℝ) := by
    rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hC hbox]
    exact ae_of_all _ fun ω ⟨l, i, j⟩ =>
      (brownianTruncatedCutMatrix_abs_le k (H l) (e ω) (v ω) (points ω) i j).trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hT l)) (by norm_num))
  have hprojμ (n : ℕ) :
      (μ n).map Prod.fst = (κ n).map (fun x => show InputCoordinate k p from
        cayleyRootedInputMatrix (Nat.zero_lt_succ n) x) :=
    probabilityMap_map _ (hA n).aemeasurable measurable_fst
  have hprojν : ν.map Prod.fst = brownianMarkCoordinatesLaw.map (fun z =>
      show InputCoordinate k p from brownianRootedInputMatrix (k + p) z.1 z.2) := by
    exact (probabilityMap_map _ hC measurable_fst).trans (brownian_jointFirst_law hP k p)
  have hproj : Tendsto (fun n => (μ n).map Prod.fst) atTop (𝓝 (ν.map Prod.fst)) := by
    simpa only [hprojμ, hprojν, κ] using hinput
  have hweak : Tendsto μ atTop (𝓝 ν) := by
    apply tendsto_of_compact_mixedMoments μ ν (2 * (T : ℝ)) (by positivity) hproj hμ hν
    intro f L
    let ψ (z : E) := f z.1 * (L.map z.2).prod
    have hψ : Continuous ψ := by
      apply (f.continuous.comp continuous_fst).mul
      induction L with
      | nil => exact continuous_const
      | cons a L ih =>
        exact ((continuous_apply a).comp continuous_snd).mul ih
    have he (n : ℕ) : (∫ z, ψ z ∂(μ n : Measure E)) =
        ∫ x, ψ (A n x) ∂cayleyMarkedInputMeasure (n + 1) (k + p) := by
      change _ = ∫ x, ψ (A n x) ∂(κ n : Measure (CayleyMarkedInput (n + 1) (k + p)))
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map (hA n).aemeasurable hψ.aestronglyMeasurable]
    have hl : (∫ z, ψ z ∂(ν : Measure E)) = ∫ ω, ψ (C ω) ∂(P : Measure Ω) := by
      rw [ProbabilityMeasure.toMeasure_map, integral_map hC hψ.aestronglyMeasurable]
    change Tendsto (fun n => ∫ z, ψ z ∂(μ n : Measure E)) atTop
      (𝓝 (∫ z, ψ z ∂(ν : Measure E)))
    simpa only [he, hl, ψ, A, C, F, G, Function.comp_apply] using hmoment f L
  have hcont := ProbabilityMeasure.continuous_map (continuous_unflattenCut k p q)
  have hu := hcont.continuousAt.tendsto.comp hweak
  have huμ (n : ℕ) : (μ n).map unflattenCut = (κ n).map (F n) :=
    probabilityMap_map _ (hA n).aemeasurable (continuous_unflattenCut k p q).measurable
  have huν : ν.map unflattenCut = P.map G :=
    probabilityMap_map _ hC (continuous_unflattenCut k p q).measurable
  simpa only [Function.comp_def, huμ, huν] using hu

end

namespace BrownianCutDistanceLaw

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(unitInterval, ℝ)} {v : Ω → ℕ → unitInterval}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- The weighted, fixed-time probe limits suffice for the joint law of the retained input
and the entire truncated matrix. -/
private theorem tendsto_cayleyTruncatedCutMatrix_joint_of_fixedTime
    (hP : IsBrownianCutRainSource P e v points ξ) (k p q : ℕ) (H : Fin q → ℝ≥0)
    (hprobe : ∀ (f : (Fin (k + p + 1) → Fin (k + p + 1) → ℝ) →ᵇ ℝ)
      (r : ℕ) (d : Fin r → CutProbeTerm k) (t : Fin r → ℝ),
      Tendsto (fun n : ℕ =>
        let hn := Nat.zero_lt_succ n
        cutProbeAtTime (cayleyMarkedInputMeasure (n + 1) (k + p))
          (Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))) (cayleyCutProbeArc hn)
          (fun x => f (cayleyRootedInputMatrix hn x)) d t) atTop
        (𝓝 (cutProbeAtTime (P : Measure Ω) volume
          (fun ω => brownianCutProbeArc (e ω) (v ω) (points ω))
          (fun ω => f (brownianRootedInputMatrix (k + p) (e ω) (v ω))) d t))) :
    Tendsto (fun n : ℕ =>
      let hn := Nat.zero_lt_succ n
      (cayleyMarkedInputLaw hn (k + p)).map (fun x => show CayleyBrownianJointOutput k p q from
        (cayleyRootedInputMatrix hn x, fun l =>
          cayleyTruncatedCutMatrix x.1 (fun f => x.2.2 (.inl f.val))
            (fun i => cayleyRootedMarks hn x (Fin.castLE (by omega) i)) (H l)))) atTop
      (𝓝 (P.map (fun ω =>
        (brownianRootedInputMatrix (k + p) (e ω) (v ω),
          fun l => brownianTruncatedCutMatrix k (H l) (e ω) (v ω) (points ω))))) := by
  refine tendsto_joint_of_weighted_cut_moments hP k p q H
    (aemeasurable_brownianTruncatedCutMatrix hP) (tendsto_cayleyRootedInputMatrix_law _) ?_
  intro f L
  let T (l : Fin L.length) := H (L.get l).1
  let i (l : Fin L.length) := (L.get l).2.1
  let j (l : Fin L.length) := (L.get l).2.2
  let w (n : ℕ) (x : CayleyMarkedInput (n + 1) (k + p)) :=
    f (cayleyRootedInputMatrix (Nat.zero_lt_succ n) x)
  let w' (ω : Ω) := f (brownianRootedInputMatrix (k + p) (e ω) (v ω))
  have hw (n : ℕ) : Measurable (w n) :=
    f.continuous.measurable.comp (measurable_cayleyRootedInputMatrix _ _)
  have hw' : Measurable w' := f.continuous.measurable.comp
    ((measurable_brownianRootedInputMatrix _).comp
      (hP.measurable_excursion.prodMk hP.measurable_times))
  have hC (n : ℕ) (x : CayleyMarkedInput (n + 1) (k + p)) : ‖w n x‖ ≤ ‖f‖ :=
    f.norm_coe_le_norm _
  have hC' (ω : Ω) : ‖w' ω‖ ≤ ‖f‖ := f.norm_coe_le_norm _
  simp only [← Fin.prod_univ_fun_getElem, flattenCut, Function.comp_apply,
    jointCayley, jointBrownian]
  change Tendsto (fun n => ∫ x, w n x *
    (∏ l, cayleyTruncatedCutMatrix x.1 (fun e => x.2.2 (.inl e.val))
      (fun a => cayleyRootedMarks (Nat.zero_lt_succ n) x (Fin.castLE (by omega) a))
      (T l) (i l) (j l)) ∂cayleyMarkedInputMeasure (n + 1) (k + p)) atTop
      (𝓝 (∫ ω, w' ω * (∏ l, brownianTruncatedCutMatrix k (T l)
        (e ω) (v ω) (points ω) (i l) (j l)) ∂(P : Measure Ω)))
  have hμ (n : ℕ) := integral_cayleyCut_moment_eq_sum
    (Nat.zero_lt_succ n) T i j (w n) (hw n) _ (hC n)
  have hν := integral_brownianCut_moment_eq_sum hP T i j w' hw' _ hC'
  simp only [hμ, hν]
  apply tendsto_finsetSum
  intro b _
  exact tendsto_const_nhds.mul (tendsto_cutProbeIntegral_of_fixedTime T
    (fun l => cutProbeTerm (i l) (j l) (b l)) w hw w' ‖f‖ hC (hprobe f _ _))

end BrownianCutDistanceLaw

section TruncatedLimit

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(unitInterval, ℝ)} {v : Ω → ℕ → unitInterval}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- At any finite family of bounded horizons, the full vector of truncated integrals converges
jointly with the input distances to any finite number of additional probe marks. The first `k+1`
input slots give the original root and the `k` positive targets. The remaining `p` slots add iid
geometry, while the component masses are full masses. For mixed moments, extend the product by
fresh independent uniform probe times while fixing `v`, `points` and the geometric rain. Use the
intrinsic conditional Poisson random measure of the Brownian rain and the full-component arc
criterion for arbitrary probe endpoints. Prove joint measurability in outcome, probe times and
test horizons by countable slab-atom tests, then apply Fubini to the fixed-test almost-sure
identities. No varying-tree kernel is required. -/
theorem tendsto_cayleyTruncatedCutMatrix_joint
    (hP : IsBrownianCutRainSource P e v points ξ) (k p q : ℕ) (H : Fin q → ℝ≥0) :
    Tendsto (fun n : ℕ =>
      let hn := Nat.zero_lt_succ n
      (cayleyMarkedInputLaw hn (k + p)).map (fun x => show CayleyBrownianJointOutput k p q from
        (cayleyRootedInputMatrix hn x, fun l =>
          cayleyTruncatedCutMatrix x.1 (fun f => x.2.2 (.inl f.val))
            (fun i => cayleyRootedMarks hn x (Fin.castLE (by omega) i)) (H l)))) atTop
      (𝓝 (P.map (fun ω =>
        (brownianRootedInputMatrix (k + p) (e ω) (v ω),
          fun l => brownianTruncatedCutMatrix k (H l) (e ω) (v ω) (points ω))))) := by
  apply BrownianCutDistanceLaw.tendsto_cayleyTruncatedCutMatrix_joint_of_fixedTime hP k p q H
  intro f r d t
  exact BrownianCutDistanceLaw.tendsto_cutProbeAtTime hP f d t

end TruncatedLimit

end

end BGW.Fragmentation
