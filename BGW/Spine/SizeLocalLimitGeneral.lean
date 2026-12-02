/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.SizeLocalLimit
public import BGW.StableTrees.Attraction.SizeProbability
import BGW.StableTrees.Scalar.ForestWalkBridge
import BGW.StableTrees.OffspringMean

/-!
# General size-conditioned Kesten convergence

For a nondegenerate critical offspring law with a stable normalization, the ratio of a
fixed-frontier forest mass to the corresponding one-tree size mass converges to the frontier
size. This yields convergence of each fixed truncation cylinder under conditioning on admissible
total sizes to its probability under the Kesten tree.

The aperiodic size asymptotic is [Kortchemski2012], Lemma 1.11, and eventual lattice
admissibility is Remark 1.12. The periodic factor `d` comes from `Scalar.localLimit`.
The atom limit generalizes the Poisson(1) fixed-truncation step used in [FerayKortchemski2019].
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.StableTrees
open scoped ENNReal Topology

namespace BGW.Spine

open BGW.StableTrees.Attraction
open BGW.StableTrees.Scalar

/-- Along any divergent sequence eventually satisfying the fixed-endpoint lattice congruence,
the normalized walk atom tends to the span times the stable density at zero. -/
private theorem tendsto_mul_walkProb_of_tendsto {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (k : ℤ) {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop)
    (hdvd : ∀ᶠ m in atTop, (latticeSpan μ : ℤ) ∣ k + (q m : ℤ)) :
    Tendsto (fun m => a (q m) * walkProb μ (q m) k) atTop
      (𝓝 (latticeSpan μ * stableDensity α 0)) := by
  have harg : Tendsto (fun m => (k : ℝ) / a (q m)) atTop (𝓝 0) :=
    ((Scalar.tendsto_atTop h).comp hq).const_div_atTop k
  have hden : Tendsto (fun m => latticeSpan μ * stableDensity α ((k : ℝ) / a (q m))) atTop
      (𝓝 (latticeSpan μ * stableDensity α 0)) :=
    ((Scalar.continuous_stableDensity h.alpha_mem).continuousAt.tendsto.comp harg).const_mul _
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hden (ε / 2) (by positivity)
  obtain ⟨N₁, hN₁⟩ := Scalar.localLimit h (show 0 < ε / 2 by positivity)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hdvd
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1
    (hq.eventually (eventually_ge_atTop (max N₀ N₁)))
  refine ⟨max N₀ (max N₂ N₃), fun m hm => ?_⟩
  have hm₀ := le_trans (le_max_left _ _) hm
  have hm' := le_trans (le_max_right _ _) hm
  have hmd := hN₂ m (le_trans (le_max_left _ _) hm')
  have hmn := hN₃ m (le_trans (le_max_right _ _) hm')
  have hLL := hN₁ (q m) (le_trans (le_max_right _ _) hmn) k hmd
  have hcl := hN₀ m hm₀
  rw [Real.dist_eq] at hcl
  calc
    dist (a (q m) * walkProb μ (q m) k) (latticeSpan μ * stableDensity α 0) ≤
        |a (q m) * walkProb μ (q m) k -
          latticeSpan μ * stableDensity α ((k : ℝ) / a (q m))| +
        |latticeSpan μ * stableDensity α ((k : ℝ) / a (q m)) -
          latticeSpan μ * stableDensity α 0| := by
      rw [Real.dist_eq]
      exact abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hLL hcl
    _ = ε := by ring

/-- For a fixed frontier size `j` and below-frontier offset `s`, the forest/single-tree mass
ratio tends to `j` along a divergent residual-size sequence. The denominator is eventually
positive. Earlier zero denominators give zero by totalized division. For an empty frontier,
the numerator is eventually zero. -/
theorem tendsto_forestWeight_div_sizeEvent_of_stableDomain
    {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ} (h : StableDomain μ α a)
    (j s : ℕ) {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hsize : ∀ᶠ m in atTop, (latticeSpan μ : ℤ) ∣ (s : ℤ) + (q m : ℤ) - 1)
    (hfrontier : (latticeSpan μ : ℤ) ∣ (s : ℤ) + (j : ℤ) - 1) :
    Tendsto (fun m =>
      (forestWeight μ j (q m)).toReal /
        (bienaymeLaw μ.toMeasure (sizeEvent (s + q m))).toReal) atTop
      (𝓝 (j : ℝ)) := by
  by_cases hj : j = 0
  · subst j
    simp only [Nat.cast_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [hq.eventually (eventually_ge_atTop 1)] with m hm
    rw [BGW.forestWeight_zero, ite_eq_right (by omega : q m ≠ 0), ENNReal.toReal_zero, zero_div]
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
  have hqn : Tendsto (fun m => s + q m) atTop atTop := by
    simpa [Nat.add_comm, Function.comp_def] using (tendsto_add_atTop_nat s).comp hq
  have hn1 : ∀ᶠ m in atTop, 1 ≤ s + q m := hqn.eventually (eventually_ge_atTop 1)
  have hq1 : ∀ᶠ m in atTop, 1 ≤ q m := hq.eventually (eventually_ge_atTop 1)
  have hnumdvd : ∀ᶠ m in atTop, (latticeSpan μ : ℤ) ∣ -(j : ℤ) + (q m : ℤ) := by
    filter_upwards [hsize] with m hm
    have hd := dvd_sub hm hfrontier
    convert hd using 1
    ring
  have hdendvd : ∀ᶠ m in atTop,
      (latticeSpan μ : ℤ) ∣ -(1 : ℤ) + ((s + q m : ℕ) : ℤ) := by
    filter_upwards [hsize] with m hm
    convert hm using 1
    push_cast
    ring
  have hnum := tendsto_mul_walkProb_of_tendsto h (-(j : ℤ)) hq hnumdvd
  have hden := tendsto_mul_walkProb_of_tendsto h (-1) hqn hdendvd
  have hL : (0 : ℝ) < latticeSpan μ * stableDensity α 0 := by
    have hd : (0 : ℝ) < latticeSpan μ := by
      exact_mod_cast latticeSpan_pos h.critical h.nondegenerate
    exact mul_pos hd (stableDensity_zero_pos h.alpha_mem)
  have hden_ne : ∀ᶠ m in atTop, a (s + q m) * walkProb μ (s + q m) (-1) ≠ 0 :=
    hden.eventually_ne hL.ne'
  have hshift : Tendsto (fun m => a (s + q m) / a (q m)) atTop (𝓝 1) := by
    have haux : ∀ r : ℕ, Tendsto (fun m => a (q m + r) / a (q m)) atTop (𝓝 1) := by
      intro r
      induction r with
      | zero =>
          simp only [Nat.add_zero]
          apply tendsto_const_nhds.congr'
          filter_upwards [hq1] with m hm
          exact (div_self (h.pos (q m) hm).ne').symm
      | succ r ih =>
          have htop : Tendsto (fun m => q m + r) atTop atTop :=
            (tendsto_add_atTop_nat r).comp hq
          have hstep := (Scalar.tendsto_succ_div h).comp htop
          have hprod := hstep.mul ih
          simp only [mul_one] at hprod
          apply hprod.congr'
          filter_upwards [hq1] with m hm
          simp only [Function.comp_apply]
          rw [show q m + (r + 1) = q m + r + 1 by omega]
          have ha₀ := (h.pos (q m) hm).ne'
          have ha₁ := (h.pos (q m + r) (by omega)).ne'
          field_simp
    simpa [Nat.add_comm] using haux s
  have hnratio : Tendsto (fun m => ((s + q m : ℕ) : ℝ) / (q m : ℝ)) atTop (𝓝 1) := by
    have hz : Tendsto (fun m => (s : ℝ) / (q m : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (s : ℝ)).comp hq
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).add hz
    simp only [add_zero] at hh
    apply hh.congr'
    filter_upwards [hq1] with m hm
    push_cast
    field_simp
    ring
  have hnormalized := hnum.div hden hL.ne'
  rw [div_self hL.ne'] at hnormalized
  have hlim := ((tendsto_const_nhds (x := (j : ℝ))).mul hnratio).mul hnormalized |>.mul hshift
  simp only [Pi.div_apply, mul_one] at hlim
  apply hlim.congr'
  filter_upwards [hn1, hq1, hden_ne] with m hn hqpos hdne
  have haq : a (q m) ≠ 0 := (h.pos (q m) hqpos).ne'
  have han : a (s + q m) ≠ 0 := (h.pos (s + q m) hn).ne'
  have hq0 : (q m : ℝ) ≠ 0 := by positivity
  have hn0 : ((s + q m : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Scalar.forestWeight_toReal_eq μ hj1 hqpos]
  have hP : (bienaymeLaw μ.toMeasure (sizeEvent (s + q m))).toReal =
      1 / ((s + q m : ℕ) : ℝ) * walkProb μ (s + q m) (-1) := by
    apply mul_left_cancel₀ hn0
    calc
      ((s + q m : ℕ) : ℝ) * (bienaymeLaw μ.toMeasure (sizeEvent (s + q m))).toReal =
          walkProb μ (s + q m) (-1) := nat_mul_sizeProb hn
      _ = ((s + q m : ℕ) : ℝ) *
          (1 / ((s + q m : ℕ) : ℝ) * walkProb μ (s + q m) (-1)) := by field_simp
  rw [hP]
  push_cast
  field_simp

/-- A positive depth-`k` truncation-cylinder mass forces the total-size tree-lattice residue.
Writing `j = t.generationSize k` and `s = t.size - j`, this is exactly the frontier compatibility
`d ∣ s + j - 1` used by the ratio theorem. -/
theorem dvd_size_sub_one_of_bienaymeLaw_truncate_ne_zero
    {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {k : ℕ} {t : PlaneTree}
    (hmass : bienaymeLaw μ.toMeasure {T : LocallyFinite.Tree | truncate k T = t} ≠ 0) :
    (latticeSpan μ : ℤ) ∣ (t.size : ℤ) - 1 := by
  induction k generalizing t with
  | zero =>
      cases t with
      | node ts =>
          cases ts with
          | nil => simp
          | cons u us => simp [truncate, PlaneTree.leaf, PlaneTree.ext_iff] at hmass
  | succ k ih =>
      cases t with
      | node ts =>
          let E : Fin ts.length → Set LocallyFinite.Tree := fun i =>
            {T | truncate k T = ts.get i}
          have hE : ∀ i, MeasurableSet (E i) := fun i => measurableSet_truncate_eq k (ts.get i)
          have hset : {T : LocallyFinite.Tree | truncate (k + 1) T = PlaneTree.node ts} =
              childrenEvent ts.length E := by
            ext T
            constructor
            · intro hT
              have hd : degree T = ts.length := by
                have hh := congrArg PlaneTree.rootDegree hT
                simpa [truncate, PlaneTree.rootDegree] using hh
              refine ⟨hd, fun i => ?_⟩
              have hc := congrArg (fun u : PlaneTree => u.children[i.val]?) hT
              simpa [truncate, hd, E] using hc
            · rintro ⟨hd, hc⟩
              apply PlaneTree.ext
              simp only [truncate, PlaneTree.children_node]
              apply List.ext_getElem
              · simp [hd]
              · intro i hi hj
                have hi' : i < ts.length := by simpa [hd] using hi
                simpa [hd, E] using hc ⟨i, hi'⟩
          rw [hset, bienaymeLaw_childrenEvent μ.toMeasure ts.length E hE] at hmass
          have hroot : μ ts.length ≠ 0 := by
            rw [← PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
            intro hr
            apply hmass
            rw [hr, zero_mul]
          have hchild (i : Fin ts.length) : bienaymeLaw μ.toMeasure (E i) ≠ 0 := by
            intro hi
            apply hmass
            rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
          have hdu : ∀ u ∈ ts, (latticeSpan μ : ℤ) ∣ (u.size : ℤ) - 1 := by
            intro u hu
            obtain ⟨i, rfl⟩ := List.get_of_mem hu
            exact ih (hchild i)
          have hdsum : (latticeSpan μ : ℤ) ∣
              (ts.map fun u => (u.size : ℤ) - 1).sum := by
            have aux : ∀ us : List PlaneTree,
                (∀ u ∈ us, (latticeSpan μ : ℤ) ∣ (u.size : ℤ) - 1) →
                (latticeSpan μ : ℤ) ∣ (us.map fun u => (u.size : ℤ) - 1).sum := by
              intro us
              induction us with
              | nil => simp
              | cons u us ihus =>
                  intro hd
                  simp only [List.map_cons, List.sum_cons]
                  exact dvd_add (hd u (by simp))
                    (ihus fun v hv => hd v (by simp [hv]))
            exact aux ts hdu
          have hid : ((ts.map PlaneTree.size).sum : ℤ) =
              (ts.length : ℤ) + (ts.map fun u => (u.size : ℤ) - 1).sum := by
            have aux : ∀ us : List PlaneTree, ((us.map PlaneTree.size).sum : ℤ) =
                (us.length : ℤ) + (us.map fun u => (u.size : ℤ) - 1).sum := by
              intro us
              induction us with
              | nil => simp
              | cons u us ihus =>
                  calc
                    ((((u :: us).map PlaneTree.size).sum : ℕ) : ℤ) =
                        (u.size : ℤ) + ((us.map PlaneTree.size).sum : ℤ) := by
                      rw [List.map_cons, List.sum_cons, Nat.cast_add]
                    _ = (((u :: us).length : ℕ) : ℤ) +
                        ((u :: us).map fun v => (v.size : ℤ) - 1).sum := by
                      rw [ihus]
                      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                        Nat.cast_one]
                      ring
            exact aux ts
          rw [PlaneTree.size_node, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, hid]
          exact dvd_add (latticeSpan_dvd_of_ne_zero hc hne hroot) hdsum

/-- Along admissible total sizes only, the mass of every fixed finite truncation cylinder under
size conditioning converges to its mass under the Kesten tree. -/
theorem tendsto_cond_sizeEvent_truncate_of_stableDomain
    {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ} (h : StableDomain μ α a)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hadm : ∀ m, bienaymeLaw μ.toMeasure (sizeEvent (q m)) ≠ 0)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    (k : ℕ) (t : PlaneTree) :
    Tendsto (fun m =>
      (bienaymeLaw μ.toMeasure)[|sizeEvent (q m)]
        {T : LocallyFinite.Tree | truncate k T = t}) atTop
      (𝓝 (treeLaw μ.toMeasure hm0 hmfin
        {T : LocallyFinite.Tree | truncate k T = t})) := by
  let C := bienaymeLaw μ.toMeasure {T : LocallyFinite.Tree | truncate k T = t}
  let K := treeLaw μ.toMeasure hm0 hmfin {T : LocallyFinite.Tree | truncate k T = t}
  have hm : offspringMean μ.toMeasure = 1 :=
    (isCritical_iff_offspringMean_eq_one μ).mp h.critical
  have hK : K = (t.generationSize k : ℝ≥0∞) * C := by
    exact generation_density_critical μ.toMeasure hm0 hmfin hm k t
  change Tendsto (fun m => (bienaymeLaw μ.toMeasure)[|sizeEvent (q m)]
    {T : LocallyFinite.Tree | truncate k T = t}) atTop (𝓝 K)
  by_cases hC : C = 0
  · have hK0 : K = 0 := by rw [hK, hC, mul_zero]
    rw [hK0]
    apply tendsto_const_nhds.congr'
    apply Filter.Eventually.of_forall
    intro m
    change (0 : ℝ≥0∞) = (bienaymeLaw μ.toMeasure)[|sizeEvent (q m)]
      {T : LocallyFinite.Tree | truncate k T = t}
    rw [cond_apply (measurableSet_sizeEvent (q m))]
    have hinter : bienaymeLaw μ.toMeasure
        ({T : LocallyFinite.Tree | truncate k T = t} ∩ sizeEvent (q m)) = 0 := by
      apply measure_mono_null Set.inter_subset_left
      exact hC
    rw [Set.inter_comm, hinter]
    simp
  have hKtop : K ≠ ∞ := by
    rw [hK]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
  apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) hKtop).mp
  rw [hK, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  let j := t.generationSize k
  let s := t.size - j
  have hjs : j ≤ t.size := PlaneTree.generationSize_le_size t k
  have hfrontier : (latticeSpan μ : ℤ) ∣ (s : ℤ) + (j : ℤ) - 1 := by
    have hd := dvd_size_sub_one_of_bienaymeLaw_truncate_ne_zero h.critical h.nondegenerate hC
    have hsj : s + j = t.size := Nat.sub_add_cancel hjs
    convert hd using 1
    rw [← Nat.cast_add, hsj]
  obtain ⟨N, hN⟩ := sizeProb_pos_iff h
  have hsize : ∀ᶠ m in atTop,
      (latticeSpan μ : ℤ) ∣ (s : ℤ) + ((q m - s : ℕ) : ℤ) - 1 := by
    filter_upwards [hq.eventually (eventually_ge_atTop (max N s))] with m hm
    have hmN : N ≤ q m := le_trans (le_max_left _ _) hm
    have hms : s ≤ q m := le_trans (le_max_right _ _) hm
    have hqr : s + (q m - s) = q m := by omega
    rw [← Nat.cast_add, hqr]
    exact (hN (q m) hmN).mp (hadm m)
  have hratio := (tendsto_forestWeight_div_sizeEvent_of_stableDomain h j s
    ((tendsto_sub_atTop_nat s).comp hq) hsize hfrontier)
  have hlim := hratio.mul_const C.toReal
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [hq.eventually (eventually_ge_atTop s)] with m hm
  let r := q m - s
  have hnr : s + r = q m := by dsimp [r]; omega
  have heq : ((bienaymeLaw μ.toMeasure)[|sizeEvent (q m)]
      {T : LocallyFinite.Tree | truncate k T = t}).toReal =
        C.toReal * ((forestWeight μ j r).toReal /
          (bienaymeLaw μ.toMeasure (sizeEvent (q m))).toReal) := by
    rw [cond_apply (measurableSet_sizeEvent (q m)), Set.inter_comm]
    rw [← hnr, bienaymeLaw_truncate_inter_sizeEvent]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv,
      PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _), j]
    dsimp [C]
    ring
  change ((forestWeight μ j r).toReal /
      (bienaymeLaw μ.toMeasure (sizeEvent (s + r))).toReal) * C.toReal =
    ((bienaymeLaw μ.toMeasure)[|sizeEvent (q m)]
      {T : LocallyFinite.Tree | truncate k T = t}).toReal
  rw [hnr, heq]
  ring

end BGW.Spine

end
