/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.CadlagApproximation
public import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.WalkLattice
import BGW.StableTrees.LeafConditioning.LeafMass.LeafCountDeviation
import BGW.StableTrees.LeafConditioning.LeafLimits.TreeSizeRatioPeriodic
import BGW.StableTrees.LeafConditioning.Coding.Norming
import BGW.StableTrees.LeafConditioning.LeafLimits.LeafLukasiewiczLaw
import BGW.StableTrees.LeafConditioning.Coding.Defs
import BGW.StableTrees.LeafConditioning.LeafConcentration.Defs
import BGW.Probability.WeakConvergence
import BGW.Probability.SkorokhodLift

/-!
# Conditioned leaf clocks and joint walk convergence

For a critical nondegenerate offspring law in a stable domain, this module controls the uniform
forward leaf clock `UniformLeafClock` after conditioning on the number of leaves. It then combines
that estimate with the existing periodic leaf-conditioned Łukasiewicz limit, and realizes the
joint limit by a unit-interval coupling that preserves each finite-index tree/observation graph
law. The mathematical source is [Kortchemski2014], Theorem 3.3 and its dissection proof.

The leaf time at prefix `i` of a word `x` is `excursionLeafTime x i`, with denominator the total
leaf count plus one. The scalar `leafClockError x` is exactly the supremum occurring in
`UniformLeafClock`. Empty words and words without leaves have error one. Inadmissible leaf
conditioning retains the existing one-vertex Dirac fallback; all limit theorems require
admissibility at every index.

The joint walk limit uses `B (treeSize τ)`. The observed lift first replaces `B` by a norming
`B'` which is positive at every size and eventually equal to `B` as a function of size. Its path
divisor is therefore `B' (T k ω).size`, evaluated at each sampled plane tree, not `B' (q k)`.
The coupling retains the complete graph law of `(T k, X k)` at every `k`, not merely the two
marginals. On one almost-sure event, every graph identity holds, the joint observations
converge, the word step paths converge, and the original increment words have a uniform leaf
clock. No decoding of a tree from its path is asserted.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW BGW.Skorokhod BGW.StableTrees BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal Topology

namespace BGW.Laminations

noncomputable section

/-- The uniform discrepancy between `UniformLeafClock`'s leaf clock and the identity on one
integer word. The denominator in `excursionLeafTime` is the total leaf count plus one. The family
is bounded, and the empty or leaf-free cases have value one. -/
def leafClockError (x : List ℤ) : ℝ :=
  ⨆ t : unitInterval,
    |(excursionLeafTime x ⌊(x.length : ℝ) * (t : ℝ)⌋₊ : ℝ) - (t : ℝ)|

/-- Every pointwise leaf-clock error is bounded by the uniform error. -/
theorem abs_excursionLeafTime_sub_le_leafClockError (x : List ℤ) (t : unitInterval) :
    |(excursionLeafTime x ⌊(x.length : ℝ) * (t : ℝ)⌋₊ : ℝ) - (t : ℝ)| ≤
      leafClockError x := by
  have hb : BddAbove (Set.range fun t : unitInterval =>
      |(excursionLeafTime x ⌊(x.length : ℝ) * (t : ℝ)⌋₊ : ℝ) - (t : ℝ)|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [abs_sub_le_iff]
    have h := (excursionLeafTime x ⌊(x.length : ℝ) * (t : ℝ)⌋₊).property
    constructor <;> linarith [t.property.1, t.property.2, h.1, h.2]
  exact le_ciSup hb t

/-- The totalized uniform leaf-clock error is nonnegative. -/
theorem leafClockError_nonneg (x : List ℤ) : 0 ≤ leafClockError x := by
  exact (abs_nonneg _).trans (abs_excursionLeafTime_sub_le_leafClockError x 0)

/-- The totalized uniform leaf-clock error is at most one. -/
theorem leafClockError_le_one (x : List ℤ) : leafClockError x ≤ 1 := by
  apply ciSup_le
  intro t
  rw [abs_sub_le_iff]
  have h := (excursionLeafTime x ⌊(x.length : ℝ) * (t : ℝ)⌋₊).property
  constructor <;> linarith [t.property.1, t.property.2, h.1, h.2]

/-- Definitional bridge between the existing uniform-clock predicate and the scalar error. -/
theorem uniformLeafClock_iff_tendsto_leafClockError (x : ℕ → List ℤ) :
    UniformLeafClock x ↔ Tendsto (fun n => leafClockError (x n)) atTop (𝓝 0) := by
  rfl

/-- The scalar leaf-clock error is measurable as a function of a locally finite tree, through the
existing measurable finite-tree observation `toPlaneTree`. On infinite trees, `toPlaneTree`
substitutes the one-vertex tree `PlaneTree.node []`. -/
theorem measurable_leafClockError_tree :
    Measurable (fun τ : LocallyFinite.Tree =>
      leafClockError (toPlaneTree τ).increments) := by
  exact measurable_comp_toPlaneTree (fun t : PlaneTree => leafClockError t.increments)

/-- The combined inclusive-concentration-prefix and `q + 1` denominator correction. Here `L` is
`Lambda`, the inclusive counter from leaf concentration, while `M` is the forward-walk counter.
The inequalities allow one additional leaf in `L`, and `L ≤ q` bounds it by the conditioned leaf
count. At time one both numerators equal `q`. -/
private theorem leafClock_prefix_denominator_bound {M L q : ℕ} (hq : 0 < q)
    (hML : M ≤ L) (hLM : L ≤ M + 1) (hLq : L ≤ q) :
    |(M : ℝ) / (q + 1) - (L : ℝ) / q| ≤ 2 / (q + 1) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < q + 1 := by positivity
  have hMLR : (M : ℝ) ≤ L := by exact_mod_cast hML
  have hLMR : (L : ℝ) ≤ M + 1 := by exact_mod_cast hLM
  have hLqR : (L : ℝ) ≤ q := by exact_mod_cast hLq
  rw [abs_sub_le_iff]
  constructor <;> field_simp <;> nlinarith

/-- Under leaf-count conditioning, the uniform forward leaf-clock error converges to zero in
probability. No aperiodicity hypothesis is imposed: `q` ranges over an arbitrary admissible
sequence tending to infinity. Criticality and nondegeneracy are extracted from `hDA`. -/
theorem tendsto_leafClockError_cond_leafCount {μ : PMF ℕ} {θ : ℝ}
    (hDA : ∃ a, StableDomain μ θ a)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, LeafAdmissible μ (q k)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
      {τ | ε < leafClockError (toPlaneTree τ).increments}) atTop (𝓝 0) := by
  obtain ⟨a, ha⟩ := hDA
  have hc : IsCritical μ := ha.critical
  have hne : μ 1 ≠ 1 := ha.nondegenerate
  have hp : 0 < (μ 0).toReal :=
    ENNReal.toReal_pos (hc.apply_zero_ne_zero hne) (PMF.apply_ne_top μ 0)
  let η : ℝ := min (1 / 2) (ε / 8)
  let δ : ℝ := (μ 0).toReal * ε / 32
  let ρ : ℝ := min (1 / (μ 0).toReal) (ε / (16 * (μ 0).toReal))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηε : η ≤ ε / 8 := min_le_right _ _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  let D : ℕ → Set LocallyFinite.Tree := fun n => finiteTreeEvent fun t =>
    ENNReal.ofReal (δ / (n : ℝ) ^ (1 / 4 : ℝ)) ≤
      supDev η (treeLeafDev (μ 0).toReal t (t.size : ℝ))
  let S : ℕ → Set LocallyFinite.Tree := fun n =>
    {τ | ρ < |(treeSize τ : ℝ) / n - 1 / (μ 0).toReal|}
  have hOe := LeafMass.LeafCountDeviation.isOe_treeLeafDev_cond_leafCount_general
    hc hne ⟨a, ha⟩ hη hη1 hδ
  obtain ⟨C, c, hC, hcpos, hOe⟩ := hOe
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ => C * Real.exp (-c * (n : ℝ) ^ (1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.pos_mul_atTop hcpos tendsto_const_nhds hbase)
    simpa only [Function.comp_def, neg_mul, mul_zero] using ht.const_mul C
  have hDlim : Tendsto (fun k => (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
      (D (q k))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hexp.comp hqtop)
    · exact Eventually.of_forall fun _ => measureReal_nonneg
    filter_upwards [] with k
    rw [coe_leafTreeLaw (hq k)]
    exact hOe (q k)
  have hSlim : Tendsto (fun k => (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
      (S (q k))) atTop (𝓝 0) := by
    exact BGW.StableTrees.LeafConditioning.tendsto_treeSize_div_leaf
      hc hne ⟨a, ha⟩ hqtop hq hρ
  have hcond (n : ℕ) (E F : Set LocallyFinite.Tree)
      (hEF : leafCountEvent n ∩ E ⊆ F) :
      ((LocallyFinite.bienaymeLaw μ.toMeasure)[|leafCountEvent n]).real E ≤
        ((LocallyFinite.bienaymeLaw μ.toMeasure)[|leafCountEvent n]).real F := by
    have hm : (LocallyFinite.bienaymeLaw μ.toMeasure) (leafCountEvent n ∩ E) ≤
        (LocallyFinite.bienaymeLaw μ.toMeasure) (leafCountEvent n ∩ F) :=
      measure_mono (Set.subset_inter Set.inter_subset_left hEF)
    have hle : (LocallyFinite.bienaymeLaw μ.toMeasure)[|leafCountEvent n] E ≤
        (LocallyFinite.bienaymeLaw μ.toMeasure)[|leafCountEvent n] F := by
      rw [cond_apply (Vervaat.Discrete.measurableSet_leafCountEvent n),
        cond_apply (Vervaat.Discrete.measurableSet_leafCountEvent n)]
      gcongr
    exact ENNReal.toReal_mono (measure_ne_top _ _) hle
  have hprefix (t : PlaneTree) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      let i := ⌊(t.size : ℝ) * u⌋₊
      excursionLeafCount t.increments i ≤ Lambda t ((t.size : ℝ) * u) ∧
        Lambda t ((t.size : ℝ) * u) ≤ excursionLeafCount t.increments i + 1 ∧
        Lambda t ((t.size : ℝ) * u) ≤ t.degreeCount 0 := by
    let i := ⌊(t.size : ℝ) * u⌋₊
    dsimp only
    have hmapcount (l : List ℕ) (j : ℕ) :
        ((l.map fun d : ℕ => (d : ℤ) - 1).take j).count (-1) = (l.take j).count 0 := by
      induction l generalizing j with
      | nil => simp
      | cons d l ih =>
        cases j with
        | zero => simp
        | succ j =>
          simp only [List.map_cons, List.take_succ_cons]
          rw [List.count_cons, List.count_cons, ih j]
          by_cases hd : d = 0
          · subst d
            simp
          · have hd' : (d : ℤ) - 1 ≠ -1 := by omega
            simp [hd, hd']
    have hM : excursionLeafCount t.increments i = (t.degrees.take i).count 0 := by
      exact hmapcount t.degrees i
    have hi1 : i ≤ t.size := Nat.floor_le_of_le (by
      simpa using mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg t.size))
    by_cases hend : (t.size : ℝ) ≤ (t.size : ℝ) * u
    · have hiR : t.size ≤ i := Nat.le_floor hend
      have hi : i = t.size := le_antisymm hi1 hiR
      simp only [Lambda, ite_eq_left hend]
      rw [hM, hi, ← PlaneTree.length_degrees, List.take_length]
      exact ⟨le_rfl, Nat.le_succ _, le_rfl⟩
    · have hi : i < t.size :=
        (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hu.1)).2 (lt_of_not_ge hend)
      have hL : Lambda t ((t.size : ℝ) * u) = (t.degrees.take (i + 1)).count 0 := by
        rw [Lambda, ite_eq_right hend, count_zero_eq_sum]
        simp only [List.length_take, PlaneTree.length_degrees,
          Nat.min_eq_left (Nat.succ_le_of_lt hi)]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j < i + 1 := Finset.mem_range.mp hj
        change (if t.degrees.getD j 0 = 0 then 1 else 0) =
          if (t.degrees.take (i + 1)).getD j 0 = 0 then 1 else 0
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt hj']
      rw [hM, hL]
      have hsub : (t.degrees.take i).Sublist (t.degrees.take (i + 1)) := by
        simpa only [List.take_take, Nat.min_eq_left (Nat.le_succ i)] using
          List.take_sublist i (t.degrees.take (i + 1))
      refine ⟨hsub.count_le 0, ?_, (List.take_sublist (i + 1) t.degrees).count_le 0⟩
      rw [List.take_add, List.count_append]
      have hc := List.count_le_length (l := (t.degrees.drop i).take 1) (a := 0)
      have hl := List.length_take_le 1 (t.degrees.drop i)
      omega
  have haway (t : PlaneTree) (n : ℕ) (hn : t.degreeCount 0 = n) (hn0 : 0 < n)
      (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hηu : η ≤ u)
      (hdev : |treeLeafDev (μ 0).toReal t (t.size : ℝ) u| < δ)
      (hsize : |(t.size : ℝ) / n - 1 / (μ 0).toReal| ≤ ρ) :
      |(excursionLeafCount t.increments ⌊(t.size : ℝ) * u⌋₊ : ℝ) / (n + 1) - u| ≤
        2 / (n + 1 : ℝ) + ε / 8 := by
    obtain ⟨hML, hLM, hLq⟩ := hprefix t u hu
    have hpre : |(excursionLeafCount t.increments ⌊(t.size : ℝ) * u⌋₊ : ℝ) / (n + 1) -
        (Lambda t ((t.size : ℝ) * u) : ℝ) / n| ≤ 2 / (n + 1 : ℝ) :=
      leafClock_prefix_denominator_bound hn0 hML hLM (hn ▸ hLq)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hupos : 0 < u := hη.trans_le hηu
    have hsizepos : 0 < (t.size : ℝ) := by exact_mod_cast PlaneTree.size_pos t
    have hut : 0 < (t.size : ℝ) * u := mul_pos hsizepos hupos
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have hid : (Lambda t ((t.size : ℝ) * u) : ℝ) / n - u =
        (u * ((t.size : ℝ) / n)) * treeLeafDev (μ 0).toReal t (t.size : ℝ) u +
          u * ((μ 0).toReal * ((t.size : ℝ) / n) - 1) := by
      dsimp [treeLeafDev]
      field_simp [hnR.ne', hupos.ne', hsizepos.ne']
      ring
    have hsecond : |(Lambda t ((t.size : ℝ) * u) : ℝ) / n - u| ≤
        ((t.size : ℝ) / n) * |treeLeafDev (μ 0).toReal t (t.size : ℝ) u| +
          (μ 0).toReal * |(t.size : ℝ) / n - 1 / (μ 0).toReal| := by
      rw [hid]
      calc
        _ ≤ |(u * ((t.size : ℝ) / n)) * treeLeafDev (μ 0).toReal t (t.size : ℝ) u| +
            |u * ((μ 0).toReal * ((t.size : ℝ) / n) - 1)| := abs_add_le _ _
        _ = u * ((t.size : ℝ) / n) * |treeLeafDev (μ 0).toReal t (t.size : ℝ) u| +
            u * (μ 0).toReal * |(t.size : ℝ) / n - 1 / (μ 0).toReal| := by
          have hpidentity : (μ 0).toReal * ((t.size : ℝ) / n) - 1 =
              (μ 0).toReal * ((t.size : ℝ) / n - 1 / (μ 0).toReal) := by
            field_simp [hp.ne']
          simp only [abs_mul, abs_of_nonneg hu0,
            abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hnR.le)]
          rw [hpidentity, abs_mul, abs_of_pos hp]
          ring
        _ ≤ _ := by
          have hr : 0 ≤ (t.size : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hnR.le
          have hd := abs_nonneg (treeLeafDev (μ 0).toReal t (t.size : ℝ) u)
          have hs := abs_nonneg ((t.size : ℝ) / n - 1 / (μ 0).toReal)
          nlinarith [mul_nonneg hr hd, mul_nonneg hp.le hs]
    have hr : (t.size : ℝ) / n ≤ 2 / (μ 0).toReal := by
      have hρ' : ρ ≤ 1 / (μ 0).toReal := min_le_left _ _
      rw [abs_le] at hsize
      have h := hsize.2.trans hρ'
      calc
        (t.size : ℝ) / n = ((t.size : ℝ) / n - 1 / (μ 0).toReal) +
          1 / (μ 0).toReal := by ring
        _ ≤ 1 / (μ 0).toReal + 1 / (μ 0).toReal := add_le_add h le_rfl
        _ = 2 / (μ 0).toReal := by ring
    have hρε : (μ 0).toReal * ρ ≤ ε / 16 := by
      have h := min_le_right (1 / (μ 0).toReal) (ε / (16 * (μ 0).toReal))
      change ρ ≤ _ at h
      calc
        (μ 0).toReal * ρ ≤ (μ 0).toReal * (ε / (16 * (μ 0).toReal)) :=
          mul_le_mul_of_nonneg_left h hp.le
        _ = ε / 16 := by field_simp [hp.ne']
    have hrdev : ((t.size : ℝ) / n) * |treeLeafDev (μ 0).toReal t (t.size : ℝ) u| ≤
        ε / 16 := by
      have hd := abs_nonneg (treeLeafDev (μ 0).toReal t (t.size : ℝ) u)
      have hr0 : 0 ≤ (t.size : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hnR.le
      calc
        _ ≤ (2 / (μ 0).toReal) * δ := by
          apply mul_le_mul hr hdev.le hd (by positivity)
        _ = ε / 16 := by dsimp [δ]; field_simp [hp.ne']; norm_num
    calc
      _ ≤ |(excursionLeafCount t.increments ⌊(t.size : ℝ) * u⌋₊ : ℝ) / (n + 1) -
          (Lambda t ((t.size : ℝ) * u) : ℝ) / n| +
          |(Lambda t ((t.size : ℝ) * u) : ℝ) / n - u| := by
        convert abs_add_le
          ((excursionLeafCount t.increments ⌊(t.size : ℝ) * u⌋₊ : ℝ) / (n + 1) -
            (Lambda t ((t.size : ℝ) * u) : ℝ) / n)
          ((Lambda t ((t.size : ℝ) * u) : ℝ) / n - u) using 1
        ring
      _ ≤ 2 / (n + 1 : ℝ) + (((t.size : ℝ) / n) *
          |treeLeafDev (μ 0).toReal t (t.size : ℝ) u| +
          (μ 0).toReal * |(t.size : ℝ) / n - 1 / (μ 0).toReal|) := add_le_add hpre hsecond
      _ ≤ 2 / (n + 1 : ℝ) + ε / 8 := by
        have hmul := mul_le_mul_of_nonneg_left hsize hp.le
        linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / ε)
  have hN0 : 0 < N := by
    by_contra h
    simp only [Nat.not_lt, Nat.le_zero] at h
    subst N
    have : 0 ≤ (16 : ℝ) / ε := by positivity
    linarith
  have hsum : Tendsto (fun k => (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
      (D (q k)) + (leafTreeLaw μ (q k) : Measure LocallyFinite.Tree).real (S (q k)))
      atTop (𝓝 0) := by simpa using hDlim.add hSlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  filter_upwards [hqtop.eventually (eventually_ge_atTop N)] with k hk
  have hk0 : 0 < q k := hN0.trans_le hk
  have hkR : (N : ℝ) ≤ q k := by exact_mod_cast hk
  have hN' : (16 : ℝ) < N * ε := (div_lt_iff₀ hε).1 hN
  have hden : 2 / (q k + 1 : ℝ) < ε / 8 := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < q k + 1)).2
    nlinarith
  rw [coe_leafTreeLaw (hq k)]
  calc
    _ ≤ ((LocallyFinite.bienaymeLaw μ.toMeasure)[|leafCountEvent (q k)]).real
        (D (q k) ∪ S (q k)) := by
      apply hcond
      rintro τ ⟨⟨t, rfl, ht⟩, hbad⟩
      by_cases hD : t.toLocallyFinite ∈ D (q k)
      · exact Set.mem_union_left _ hD
      by_cases hS : t.toLocallyFinite ∈ S (q k)
      · exact Set.mem_union_right _ hS
      exfalso
      have hDprop : ¬ ENNReal.ofReal (δ / (q k : ℝ) ^ (1 / 4 : ℝ)) ≤
          supDev η (treeLeafDev (μ 0).toReal t (t.size : ℝ)) := by
        intro hle
        exact hD ⟨t, rfl, hle⟩
      have hD' : supDev η (treeLeafDev (μ 0).toReal t (t.size : ℝ)) <
          ENNReal.ofReal (δ / (q k : ℝ) ^ (1 / 4 : ℝ)) := lt_of_not_ge hDprop
      have hdev (u : ℝ) (hu : u ∈ Set.Icc η 1) :
          |treeLeafDev (μ 0).toReal t (t.size : ℝ) u| <
            δ / (q k : ℝ) ^ (1 / 4 : ℝ) := by
        have hle : ENNReal.ofReal |treeLeafDev (μ 0).toReal t (t.size : ℝ) u| ≤
            supDev η (treeLeafDev (μ 0).toReal t (t.size : ℝ)) := by
          unfold supDev
          exact le_iSup_of_le u (le_iSup_of_le hu le_rfl)
        exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hδ (by positivity))).1
          (hle.trans_lt hD')
      have hdev' (u : ℝ) (hu : u ∈ Set.Icc η 1) :
          |treeLeafDev (μ 0).toReal t (t.size : ℝ) u| < δ := by
        refine (hdev u hu).trans_le ?_
        have hq1 : (1 : ℝ) ≤ q k := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 hk0.ne')
        exact div_le_self hδ.le (Real.one_le_rpow hq1 (by norm_num))
      have hSprop : ¬ρ < |(t.size : ℝ) / q k - 1 / (μ 0).toReal| := by
        simpa only [S, treeSize_toLocallyFinite, Set.mem_ofPred_eq] using hS
      have hS' : |(t.size : ℝ) / q k - 1 / (μ 0).toReal| ≤ ρ := le_of_not_gt hSprop
      have hpoint (u : unitInterval) :
          |(excursionLeafTime t.increments
            ⌊(t.increments.length : ℝ) * (u : ℝ)⌋₊ : ℝ) - (u : ℝ)| ≤ ε := by
        rw [coe_excursionLeafTime, PlaneTree.length_increments]
        have hleaf : t.increments.count (-1) = q k := by
          simpa [wordDegreeCount, ht] using PlaneTree.wordDegreeCount_increments t 0
        rw [hleaf]
        by_cases hut : (u : ℝ) < η
        · have hηaway := haway t (q k) ht hk0 η ⟨hη.le, hη1.le⟩ le_rfl
            (hdev' η ⟨le_rfl, hη1.le⟩) hS'
          have hfloor : ⌊(t.size : ℝ) * (u : ℝ)⌋₊ ≤ ⌊(t.size : ℝ) * η⌋₊ :=
            Nat.floor_le_floor (mul_le_mul_of_nonneg_left hut.le (Nat.cast_nonneg t.size))
          have hmono := excursionLeafCount_mono t.increments hfloor
          have hmonoR : (excursionLeafCount t.increments
              ⌊(t.size : ℝ) * (u : ℝ)⌋₊ : ℝ) / (q k + 1) ≤
            (excursionLeafCount t.increments ⌊(t.size : ℝ) * η⌋₊ : ℝ) / (q k + 1) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast hmono
          have hnonneg : 0 ≤ (excursionLeafCount t.increments
            ⌊(t.size : ℝ) * (u : ℝ)⌋₊ : ℝ) / (q k + 1) := by positivity
          rw [abs_sub_le_iff] at hηaway ⊢
          constructor
          · linarith [u.property.1, hηaway.2, hmonoR, hden, hηε, hε]
          · linarith [u.property.1, hnonneg, hηε, hε]
        · have haway := haway t (q k) ht hk0 u u.property (le_of_not_gt hut)
            (hdev' u ⟨le_of_not_gt hut, u.property.2⟩) hS'
          exact haway.trans (by linarith)
      have hsup : leafClockError t.increments ≤ ε := by
        apply ciSup_le
        intro u
        exact hpoint u
      change ε < leafClockError (toPlaneTree t.toLocallyFinite).increments at hbad
      rw [toPlaneTree_toLocallyFinite] at hbad
      exact (not_le_of_gt hbad) hsup
    _ ≤ _ := measureReal_union_le _ _

/-- Slutsky joint form of the conditioned Łukasiewicz limit and the scalar leaf-clock estimate.
The limit observation is `(Z, 0)` under `levyExcLaw θ`; real stable attraction supplies the
stable-domain witness needed by the scalar estimate. Periodic laws are included. Initial values
of `B` need not be positive: division is totalized, with zero divisor giving the zero path, and
`hB.pos` together with `treeSize ≥ q k` gives positivity eventually on the conditioned support.
Infinite trees receive the junk plane tree `node []` and are null under admissible leaf
conditioning. -/
theorem tendsto_leafTreeLaw_rescaledLuka_prod_leafClockError
    {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ =>
      (rescaledLuka (treeSize τ) (B (treeSize τ)) τ,
        leafClockError (toPlaneTree τ).increments))) atTop
      (𝓝 ((levyExcLaw θ).map (fun Z => (Z, 0)))) := by
  apply BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error
    (fun k => leafTreeLaw μ (q k)) (fun _ => measurable_rescaledLuka_treeSize B)
    (fun _ => measurable_leafClockError_tree)
    (LeafLimitsGeneral.WalkLattice.tendsto_leafTreeLaw_rescaledLuka hc hne hB hqtop hq)
  intro ε hε
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (leafClockError_nonneg _)] using
    tendsto_leafClockError_cond_leafCount
      (Coding.Norming.stableDomain_of_isRealStableAttracted hc hne hB).1 hqtop hq hε

/-- Word-preserving observed lift of the joint conditioned walk/clock limit. The replacement
norming `B'` is everywhere positive, eventually equal to `B`, and remains stably attracting.
Every finite-index theorem below is the full law of `(T k, X k)` under the chosen observation.
The path divisor is `B'` at the sampled tree size. On one almost-sure event, all graph identities,
joint observation convergence, word path convergence, and `UniformLeafClock` hold together.
`PlaneTree` carries the discrete σ-algebra through a statement-level `letI`. Clients declare
`local instance : MeasurableSpace PlaneTree := ⊤`. Infinite trees receive the junk plane tree
`node []` and are null under admissible leaf conditioning. -/
theorem exists_leafConditioned_walkClock
    {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, LeafAdmissible μ (q k)) :
    letI : MeasurableSpace PlaneTree := ⊤
    ∃ (B' : ℕ → ℝ) (T : ℕ → unitInterval → PlaneTree)
      (X : ℕ → unitInterval → D 1 ℝ × ℝ) (Z : unitInterval → D 1 ℝ),
      (∀ n, 0 < B' n) ∧ (∀ᶠ n in atTop, B n = B' n) ∧
      IsRealStableAttracted (realOffspringStepLaw μ) θ B' ∧
      (∀ n, Measurable (T n)) ∧ (∀ n, Measurable (X n)) ∧ Measurable Z ∧
      (∀ n, Measure.map (fun ω => (T n ω, X n ω)) (volume : Measure unitInterval) =
        Measure.map (fun t : PlaneTree =>
          (t, (stepPath t.increments (B' t.size), leafClockError t.increments)))
          (((leafTreeLaw μ (q n)).map toPlaneTree : ProbabilityMeasure PlaneTree) :
            Measure PlaneTree)) ∧
      Measure.map Z (volume : Measure unitInterval) =
        (levyExcLaw θ : Measure (D 1 ℝ)) ∧
      (∀ᵐ ω ∂(volume : Measure unitInterval),
        (∀ n, X n ω =
          (stepPath (T n ω).increments (B' (T n ω).size),
            leafClockError (T n ω).increments)) ∧
        Tendsto (fun n => X n ω) atTop (𝓝 (Z ω, 0)) ∧
        Tendsto (fun n => stepPath (T n ω).increments (B' (T n ω).size)) atTop
          (𝓝 (Z ω)) ∧
        UniformLeafClock (fun n => (T n ω).increments)) := by
  let _ : MeasurableSpace PlaneTree := ⊤
  obtain ⟨B', hB'pos, hBB', hB'⟩ :=
    LeafLimits.LeafLukasiewiczLaw.exists_positive_norming hB
  let P : ℕ → ProbabilityMeasure PlaneTree := fun n => (leafTreeLaw μ (q n)).map toPlaneTree
  let g : ℕ → PlaneTree → D 1 ℝ × ℝ := fun _ t =>
    (stepPath t.increments (B' t.size), leafClockError t.increments)
  have hg : ∀ n, Measurable (g n) := fun _ => measurable_of_countable _
  have hlim : Tendsto (fun n => (P n).map (g n)) atTop
      (𝓝 ((levyExcLaw θ).map (fun Z => (Z, (0 : ℝ))))) := by
    apply (tendsto_leafTreeLaw_rescaledLuka_prod_leafClockError
      hc hne hB' hqtop hq).congr'
    filter_upwards [] with n
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (fun τ =>
        (rescaledLuka (treeSize τ) (B' (treeSize τ)) τ,
          leafClockError (toPlaneTree τ).increments))
      (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree) =
      Measure.map (g n) (Measure.map toPlaneTree
        (leafTreeLaw μ (q n) : Measure LocallyFinite.Tree))
    rw [Measure.map_map (hg n) measurable_toPlaneTree]
    apply Measure.map_congr
    have hfin : ∀ᵐ τ ∂(leafTreeLaw μ (q n) : Measure LocallyFinite.Tree),
        LocallyFinite.FiniteVertices τ := by
      rw [coe_leafTreeLaw (hq n)]
      filter_upwards [ae_cond_mem (Vervaat.Discrete.measurableSet_leafCountEvent (q n))] with τ hτ
      obtain ⟨t, rfl, -⟩ := hτ
      exact t.finiteVertices_toLocallyFinite
    filter_upwards [hfin] with τ hτ
    obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).2 hτ
    simp only [Function.comp_apply, g, toPlaneTree_toLocallyFinite]
    rw [← treeSize_toLocallyFinite t, rescaledLuka_eq_stepPath _ t.finiteVertices_toLocallyFinite,
      treeIncrements_toLocallyFinite]
  obtain ⟨T, X, Y, hT, hX, hY, hgraph, hYlaw, hae⟩ :=
    BGW.Probability.exists_tendsto_ae_observed_lift P g hg
      ((levyExcLaw θ).map (fun Z => (Z, (0 : ℝ)))) hlim
  let Z : unitInterval → D 1 ℝ := fun ω => (Y ω).1
  have hZ : Measurable Z := measurable_fst.comp hY
  have hZlaw : Measure.map Z (volume : Measure unitInterval) =
      (levyExcLaw θ : Measure (D 1 ℝ)) := by
    calc
      Measure.map Z volume = Measure.map Prod.fst (Measure.map Y volume) := by
        rw [Measure.map_map measurable_fst hY]
        rfl
      _ = Measure.map Prod.fst ((levyExcLaw θ).map (fun Z => (Z, (0 : ℝ)))) := by rw [hYlaw]
      _ = (levyExcLaw θ : Measure (D 1 ℝ)) := by
        rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (g := Prod.fst)
          (f := fun Z : D 1 ℝ => (Z, (0 : ℝ))) measurable_fst (by fun_prop)]
        simp only [Function.comp_def]
        rw [show (fun x : D 1 ℝ => x) = id from rfl, Measure.map_id]
  have hYpair : ∀ᵐ ω ∂(volume : Measure unitInterval), Y ω = (Z ω, 0) := by
    apply ae_of_ae_map hY.aemeasurable
      (p := fun y : D 1 ℝ × ℝ => y = (y.1, 0))
    rw [hYlaw]
    apply (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable
      (measurableSet_eq_fun measurable_id (measurable_fst.prodMk measurable_const))).2
    exact Eventually.of_forall fun _ => rfl
  refine ⟨B', T, X, Z, hB'pos, hBB', hB', hT, hX, hZ, hgraph, hZlaw, ?_⟩
  filter_upwards [hae, hYpair] with ω hω hYω
  rw [hYω] at hω
  refine ⟨hω.1, hω.2, ?_, ?_⟩
  · simpa only [hω.1, Function.comp_def, g] using continuous_fst.continuousAt.tendsto.comp hω.2
  · rw [uniformLeafClock_iff_tendsto_leafClockError]
    simpa only [hω.1, Function.comp_def, g] using continuous_snd.continuousAt.tendsto.comp hω.2

end

end BGW.Laminations
