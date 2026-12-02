/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.SpineLocalLimit
public import BGW.Spine.FiniteGeneration

/-!
# Fixed-depth local limits of leaf-conditioned trees

For critical nondegenerate offspring laws with finite variance and eventually positive leaf
masses, the leaf-conditioned BGW law converges at each fixed truncation depth to the spinal law.
The convergence holds for each truncation fibre and for every set of finite truncations.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.StableTrees BGW.StableTrees.LeafConditioning
open BGW.LocallyFinite hiding leafCountEvent
open scoped ENNReal Topology

namespace BGW.Spine

@[expose] public section

/-- Atom form of fixed-depth local convergence for a finite-variance critical nondegenerate law
with eventually positive leaf masses. Conditioning is directly by `leafCountEvent`, not
`leafTreeLaw`. The conditioned measure is zero when `leafProb μ n = 0`; eventual positivity makes
all sufficiently large conditioners genuine probability measures. The guards `hm0 hmfin` follow
from `hc` via `isCritical_iff_offspringMean_eq_one` and remain explicit as ruled. -/
theorem tendsto_cond_leafCount_truncate {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hfin : MemLp (fun j : ℕ => (j : ℝ)) 2 μ.toMeasure)
    (hpos : ∀ᶠ n in atTop, 0 < leafProb μ n)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    (k : ℕ) (t : PlaneTree) :
    Tendsto (fun n : ℕ =>
      (bienaymeLaw μ.toMeasure)[|leafCountEvent n] {T | truncate k T = t}) atTop
      (𝓝 (Spine.treeLaw μ.toMeasure hm0 hmfin {T | truncate k T = t})) := by
  let C := bienaymeLaw μ.toMeasure {T : LocallyFinite.Tree | truncate k T = t}
  let K := Spine.treeLaw μ.toMeasure hm0 hmfin {T | truncate k T = t}
  have hm : offspringMean μ.toMeasure = 1 := (isCritical_iff_offspringMean_eq_one μ).mp hc
  have hK : K = (t.generationSize k : ℝ≥0∞) * C := by
    exact Spine.generation_density_critical μ.toMeasure hm0 hmfin hm k t
  have hKtop : K ≠ ∞ := by
    rw [hK]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
  apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) hKtop).mp
  rw [hK, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  let q := t.degreeCount 0 - t.generationSize k
  have hratio := (tendsto_psi_div_psi_one hc hne hfin hpos (t.generationSize k) q).comp
    (tendsto_sub_atTop_nat q)
  have hlim := hratio.mul_const C.toReal
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [eventually_ge_atTop (q + 1)] with n hn
  let r := n - q
  have hnr : q + r = n := by dsimp [r]; omega
  have heq : ((bienaymeLaw μ.toMeasure)[|leafCountEvent n]
      {T : LocallyFinite.Tree | truncate k T = t}).toReal =
        C.toReal * ((psi μ r (t.generationSize k)).toReal /
          (psi μ n 1).toReal) := by
    rw [ProbabilityTheory.cond_apply (μ := bienaymeLaw μ.toMeasure) (s := leafCountEvent n)
      (t := {T : LocallyFinite.Tree | truncate k T = t}) (measurableSet_finiteTreeEvent _),
      Set.inter_comm]
    rw [← hnr, bienaymeLaw_truncate_inter_leafCountEvent, ← Conditioning.Basics.psi_one]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv]
    dsimp [C]
    ring
  simp only [Function.comp_apply]
  change ((psi μ r (t.generationSize k)).toReal / (psi μ (n - q + q) 1).toReal) * C.toReal =
    ((bienaymeLaw μ.toMeasure)[|leafCountEvent n]
      {T : LocallyFinite.Tree | truncate k T = t}).toReal
  rw [Nat.sub_add_cancel (by omega : q ≤ n), heq]
  ring

private theorem tendsto_measure_iUnion_atoms {ι : Type*} [Countable ι]
    (A : ι → Set LocallyFinite.Tree) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Function.onFun Disjoint A)) (hcover : (⋃ i, A i) = Set.univ)
    (μ : ℕ → Measure LocallyFinite.Tree) (ν : Measure LocallyFinite.Tree)
    [IsProbabilityMeasure ν] (hatom : ∀ i, Tendsto (fun n => μ n (A i)) atTop (𝓝 (ν (A i))))
    (htotal : ∀ᶠ n in atTop, μ n Set.univ = 1) (S : Set ι) :
    Tendsto (fun n => μ n (⋃ i : {i // i ∈ S}, A i)) atTop
      (𝓝 (ν (⋃ i : {i // i ∈ S}, A i))) := by
  have hmeas (T : Set ι) : MeasurableSet (⋃ i : {i // i ∈ T}, A i) :=
    MeasurableSet.iUnion fun i => hA i
  have hdisj' (T : Set ι) : Pairwise (Function.onFun Disjoint
      fun i : {i // i ∈ T} => A i) := by
    intro i j hij
    exact hdisj (fun h => hij (Subtype.ext h))
  have hunion (ρ : Measure LocallyFinite.Tree) (T : Set ι) :
      ρ (⋃ i : {i // i ∈ T}, A i) = ∑' i : {i // i ∈ T}, ρ (A i) :=
    measure_iUnion (hdisj' T) fun i => hA i
  have hcomp (T : Set ι) :
      (⋃ i : {i // i ∈ Tᶜ}, A i) = (⋃ i : {i // i ∈ T}, A i)ᶜ := by
    ext x
    constructor
    · intro hx hxT
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxT
      have hv : (i : ι) = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) hi hj
      exact i.2 (by rw [hv]; exact j.2)
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show x ∈ (⋃ i, A i) from hcover.symm ▸ trivial)
      apply Set.mem_iUnion.mpr
      refine ⟨⟨i, ?_⟩, hi⟩
      intro hiT
      exact hx (Set.mem_iUnion.mpr ⟨⟨i, hiT⟩, hi⟩)
  have hlower (T : Set ι) : ν (⋃ i : {i // i ∈ T}, A i) ≤
      liminf (fun n => μ n (⋃ i : {i // i ∈ T}, A i)) atTop := by
    rw [hunion, ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro F
    have hlim : Tendsto (fun n => ∑ i ∈ F, μ n (A i)) atTop
        (𝓝 (∑ i ∈ F, ν (A i))) := by
      apply tendsto_finsetSum
      intro i hi
      exact hatom i
    calc
      _ = liminf (fun n => ∑ i ∈ F, μ n (A i)) atTop := hlim.liminf_eq.symm
      _ ≤ _ := Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n => by
        rw [hunion]
        exact ENNReal.sum_le_tsum F)
  have hadd (ρ : Measure LocallyFinite.Tree) (T : Set ι) :
      ρ (⋃ i : {i // i ∈ T}, A i) + ρ (⋃ i : {i // i ∈ Tᶜ}, A i) = ρ Set.univ := by
    calc
      _ = ρ (⋃ i : {i // i ∈ T}, A i) + ρ (⋃ i : {i // i ∈ T}, A i)ᶜ := by rw [hcomp T]
      _ = ρ Set.univ := measure_add_measure_compl (hmeas T)
  have heq : (fun n => μ n (⋃ i : {i // i ∈ S}, A i)) =ᶠ[atTop]
      (fun n => 1 - μ n (⋃ i : {i // i ∈ Sᶜ}, A i)) := by
    filter_upwards [htotal] with n hn
    have ha := hadd (μ n) S
    rw [hn] at ha
    exact ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top ha
  have hsup : limsup (fun n => μ n (⋃ i : {i // i ∈ S}, A i)) atTop ≤
      ν (⋃ i : {i // i ∈ S}, A i) := by
    calc
      _ = limsup (fun n => 1 - μ n (⋃ i : {i // i ∈ Sᶜ}, A i)) atTop := limsup_congr heq
      _ = 1 - liminf (fun n => μ n (⋃ i : {i // i ∈ Sᶜ}, A i)) atTop :=
        ENNReal.limsup_const_sub atTop _ ENNReal.one_ne_top
      _ ≤ 1 - ν (⋃ i : {i // i ∈ Sᶜ}, A i) := tsub_le_tsub_left (hlower Sᶜ) 1
      _ = ν (⋃ i : {i // i ∈ S}, A i) := by
        have ha := hadd ν S
        rw [measure_univ] at ha
        exact (ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top ha).symm
  exact tendsto_of_le_liminf_of_limsup_le (hlower S) hsup

/-- Fixed-depth set form of local convergence for every set of finite plane trees, without a
measurable structure on `PlaneTree`. Conditioning is directly by `leafCountEvent`, not
`leafTreeLaw`. The conditioned measure is zero when `leafProb μ n = 0`; eventual positivity makes
all sufficiently large conditioners genuine probability measures. The guards `hm0 hmfin` follow
from `hc` via `isCritical_iff_offspringMean_eq_one` and remain explicit as ruled. -/
theorem tendsto_cond_leafCount_truncate_mem {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hfin : MemLp (fun j : ℕ => (j : ℝ)) 2 μ.toMeasure)
    (hpos : ∀ᶠ n in atTop, 0 < leafProb μ n)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    (k : ℕ) (S : Set PlaneTree) :
    Tendsto (fun n : ℕ =>
      (bienaymeLaw μ.toMeasure)[|leafCountEvent n] {T | truncate k T ∈ S}) atTop
      (𝓝 (Spine.treeLaw μ.toMeasure hm0 hmfin {T | truncate k T ∈ S})) := by
  let A : PlaneTree → Set LocallyFinite.Tree := fun t => {T | truncate k T = t}
  have hA : ∀ t, MeasurableSet (A t) := Spine.measurableSet_truncate_eq k
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro s t hst
    apply Set.disjoint_left.mpr
    intro T hs ht
    exact hst (hs.symm.trans ht)
  have hcover : (⋃ t, A t) = Set.univ := by
    ext T
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨truncate k T, rfl⟩
  have htotal : ∀ᶠ n in atTop,
      (bienaymeLaw μ.toMeasure)[|leafCountEvent n] Set.univ = 1 := by
    filter_upwards [hpos] with n hn
    exact @measure_univ _ _ ((bienaymeLaw μ.toMeasure)[|leafCountEvent n])
      (cond_isProbabilityMeasure ((LeafMass.Arithmetic.leafProb_pos_iff_ne_zero μ n).1 hn))
  have heq : (⋃ t : {t // t ∈ S}, A t) = {T | truncate k T ∈ S} := by
    ext T
    simp [A]
  rw [← heq]
  exact tendsto_measure_iUnion_atoms A hA hdisj hcover
    (fun n => (bienaymeLaw μ.toMeasure)[|leafCountEvent n])
    (Spine.treeLaw μ.toMeasure hm0 hmfin)
    (fun t => by simpa [A] using tendsto_cond_leafCount_truncate hc hne hfin hpos hm0 hmfin k t)
    htotal S

end

end BGW.Spine
