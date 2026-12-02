/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxWeightedExit
import all BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxWeightedExit

/-!
# Marked exit sums

Implementation helpers for the subcritical fixed-start AHZ asymptotic ([AidekonHuZindy2013],
Lemma 21). A marked exit sum adds, over the exits of a box through depth `n`, a mark depending on
the exit position and on the descendant field of the exit. It obeys the root recursion of the
weighted exit sums. For a product mark `w(z) ψ(ω')` its mean is the mean of the weighted exit
sum times the mean of `ψ`. For a bounded real mark whose mean vanishes after one step from every
nonnegative start, the second moment of the real marked exit sum from the box `[0, ∞)` into
`(-∞, 0)` is bounded by any supersolution absorbing a constant source: the cross terms of distinct
root children factor into products of means, which are bounded by the mark.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite SubcriticalProgenyEstimatesAux

/-! ## Definition and root recursion -/

/-- The marked exit sum through depth `n`: `Σ_{k ≤ n} Σ_u φ(V(u), desc_u)` over the exits `u` of
generation `k` (every strict ancestor in `box`, the vertex in `exit`). -/
def markedExitSum {β : Type*} [AddCommMonoid β] (box exit : Set ℝ)
    (φ : ℝ → ReproductionField → β) (n : ℕ) (x : ℝ) (ω : ReproductionField) : β :=
  ∑ k ∈ Finset.range (n + 1), ∑ u ∈ testedGeneration ω (ExitAt box exit x ω) k,
    φ (position x ω u) (criticalDescendantField ω u)

private theorem sum_marked_zero {β : Type*} [AddCommMonoid β] (box exit : Set ℝ)
    (φ : ℝ → ReproductionField → β) (x : ℝ) (ω : ReproductionField) :
    (∑ u ∈ testedGeneration ω (ExitAt box exit x ω) 0,
      φ (position x ω u) (criticalDescendantField ω u)) = if x ∈ exit then φ x ω else 0 := by
  by_cases hx : x ∈ exit <;> simp [testedGeneration, generation, ExitAt,
    Finset.filter_singleton, hx]

private theorem sum_marked_succ {β : Type*} [AddCommMonoid β] (box exit : Set ℝ)
    (φ : ℝ → ReproductionField → β) (x : ℝ) (ω : ReproductionField) (k : ℕ) :
    (∑ u ∈ testedGeneration ω (ExitAt box exit x ω) (k + 1),
      φ (position x ω u) (criticalDescendantField ω u)) =
      if x ∈ box then ∑ j ∈ Finset.range (ω []).1,
        ∑ v ∈ testedGeneration (subfield ω (j + 1))
          (ExitAt box exit (x + (ω []).2 j) (subfield ω (j + 1))) k,
          φ (position (x + (ω []).2 j) (subfield ω (j + 1)) v)
            (criticalDescendantField (subfield ω (j + 1)) v)
      else 0 := by
  have hset := eq_biUnion_image_cons' ω k (testedGeneration ω (ExitAt box exit x ω) (k + 1))
    (fun j => testedGeneration (subfield ω (j + 1))
      (fun u => ExitAt box exit x ω ((j + 1) :: u)) k)
    (ExitAt box exit x ω) (fun j u => ExitAt box exit x ω ((j + 1) :: u))
    (fun u => by simp [testedGeneration]) (fun j u => by simp [testedGeneration])
    (fun j u => Iff.rfl)
  have hdisj : (↑(Finset.range (ω []).1) : Set ℕ).PairwiseDisjoint fun j =>
      (testedGeneration (subfield ω (j + 1))
        (fun u => ExitAt box exit x ω ((j + 1) :: u)) k).image (List.cons (j + 1)) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨w', _, he⟩ := Finset.mem_image.mp hv
    exact hij (by simpa using (List.cons.inj he).1.symm)
  rw [hset, Finset.sum_biUnion hdisj]
  by_cases hx : x ∈ box
  · rw [ite_eq_left hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_image (fun a _ b _ h => (List.cons.inj h).2)]
    have hfilt : testedGeneration (subfield ω (j + 1))
        (fun u => ExitAt box exit x ω ((j + 1) :: u)) k =
        testedGeneration (subfield ω (j + 1))
          (ExitAt box exit (x + (ω []).2 j) (subfield ω (j + 1))) k := by
      unfold testedGeneration
      refine Finset.filter_congr fun v _ => ?_
      rw [exitAt_cons']
      simp [hx]
    rw [hfilt]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [position_cons]
    simp
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun u hu => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    simp only [testedGeneration, Finset.mem_filter] at hv
    exact absurd ((exitAt_cons' box exit x ω (j + 1) v).mp hv.2).1 hx

/-- The marked exit sum at depth zero. -/
theorem markedExitSum_zero {β : Type*} [AddCommMonoid β] (box exit : Set ℝ)
    (φ : ℝ → ReproductionField → β) (x : ℝ) (ω : ReproductionField) :
    markedExitSum box exit φ 0 x ω = if x ∈ exit then φ x ω else 0 := by
  rw [markedExitSum, Finset.sum_range_one, sum_marked_zero]

/-- The root recursion of the marked exit sum. -/
private theorem markedExitSum_succ {β : Type*} [AddCommMonoid β] (box exit : Set ℝ)
    (φ : ℝ → ReproductionField → β) (n : ℕ) (x : ℝ) (ω : ReproductionField) :
    markedExitSum box exit φ (n + 1) x ω = (if x ∈ exit then φ x ω else 0) +
      if x ∈ box then ∑ j ∈ Finset.range (ω []).1,
        markedExitSum box exit φ n (x + (ω []).2 j) (subfield ω (j + 1)) else 0 := by
  unfold markedExitSum
  rw [Finset.sum_range_succ', sum_marked_zero, add_comm]
  simp_rw [sum_marked_succ]
  by_cases hb : x ∈ box
  · simp only [hb, ↓reduceIte]
    rw [Finset.sum_comm]
  · simp [hb]

/-- The root recursion for a root litter of size `d`, as a sum over `Fin d`. -/
theorem markedExitSum_succ_of_count {β : Type*} [AddCommMonoid β] {box exit : Set ℝ}
    {φ : ℝ → ReproductionField → β} {n : ℕ} {x : ℝ} {ω : ReproductionField} {d : ℕ}
    (hω : (ω []).1 = d) :
    markedExitSum box exit φ (n + 1) x ω = (if x ∈ exit then φ x ω else 0) + if x ∈ box then
      ∑ i : Fin d, markedExitSum box exit φ n (x + (ω []).2 i.val) (subfield ω (i.val + 1))
      else 0 := by
  rw [markedExitSum_succ, hω, Fin.sum_univ_eq_sum_range
    (fun j => markedExitSum box exit φ n (x + (ω []).2 j) (subfield ω (j + 1)))]

/-- Once every tested generation beyond `n₀` is empty, the marked exit sums are constant. -/
theorem markedExitSum_eq_of_empty {β : Type*} [AddCommMonoid β] {box exit : Set ℝ}
    {φ : ℝ → ReproductionField → β} {x : ℝ} {ω : ReproductionField} {n₀ : ℕ}
    (h : ∀ k, n₀ < k → testedGeneration ω (ExitAt box exit x ω) k = ∅) {n : ℕ} (hn : n₀ ≤ n) :
    markedExitSum box exit φ n x ω = markedExitSum box exit φ n₀ x ω := by
  unfold markedExitSum
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
  have hk' : n₀ < k := by
    simp only [Finset.mem_range, not_lt] at hk
    omega
  rw [h k hk', Finset.sum_empty]

/-- The marked exit sums with values in `ℝ≥0∞` are monotone in the depth. -/
theorem markedExitSum_mono (box exit : Set ℝ) (φ : ℝ → ReproductionField → ℝ≥0∞) (x : ℝ)
    (ω : ReproductionField) : Monotone fun n => markedExitSum box exit φ n x ω := by
  intro n m hnm
  unfold markedExitSum
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hnm))

/-- The marked exit sums with values in `ℝ≥0∞` increase to the full marked exit sum. -/
private theorem iSup_markedExitSum (box exit : Set ℝ) (φ : ℝ → ReproductionField → ℝ≥0∞) (x : ℝ)
    (ω : ReproductionField) :
    (⨆ n, markedExitSum box exit φ n x ω) =
      ∑' n, ∑ u ∈ testedGeneration ω (ExitAt box exit x ω) n,
        φ (position x ω u) (criticalDescendantField ω u) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm (iSup_le fun n => le_iSup
    (fun m => ∑ k ∈ Finset.range m, ∑ u ∈ testedGeneration ω (ExitAt box exit x ω) k,
      φ (position x ω u) (criticalDescendantField ω u)) (n + 1)) ?_
  refine iSup_le fun n => ?_
  cases n with
  | zero => simp
  | succ n => exact le_iSup (fun n => markedExitSum box exit φ n x ω) n

/-- The marked exit sums are jointly measurable in the start and the field. -/
theorem measurable_markedExitSum {β : Type*} [AddCommMonoid β] [MeasurableSpace β]
    [MeasurableAdd₂ β] {box exit : Set ℝ} (hbox : MeasurableSet box)
    (hexit : MeasurableSet exit) {φ : ℝ → ReproductionField → β}
    (hφ : Measurable (Function.uncurry φ)) (n : ℕ) :
    Measurable (fun p : ℝ × ReproductionField => markedExitSum box exit φ n p.1 p.2) := by
  unfold markedExitSum
  refine Finset.measurable_fun_sum _ fun k _ => ?_
  have hT := measurable_testedGeneration' (fun p u => ExitAt box exit p.1 p.2 u)
    (measurableSet_exitAt' hbox hexit) k
  have hF : Measurable (fun q : (ℝ × ReproductionField) × Finset Address =>
      ∑ u ∈ q.2, φ (position q.1.1 q.1.2 u) (criticalDescendantField q.1.2 u)) := by
    refine measurable_from_prod_countable_left fun S => ?_
    refine Finset.measurable_fun_sum _ fun u _ => ?_
    exact hφ.comp ((measurable_position_joint' u).prodMk
      ((measurable_criticalDescendantField u).comp measurable_snd))
  exact hF.comp (measurable_id.prodMk hT)

/-! ## Operations on the mark -/

/-- Marked exit sums only read the mark on the exit set. -/
theorem markedExitSum_congr_exit {β : Type*} [AddCommMonoid β] {box exit : Set ℝ}
    {φ φ' : ℝ → ReproductionField → β} (h : ∀ z ∈ exit, ∀ ω', φ z ω' = φ' z ω') (n : ℕ)
    (x : ℝ) (ω : ReproductionField) :
    markedExitSum box exit φ n x ω = markedExitSum box exit φ' n x ω := by
  unfold markedExitSum
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u hu => ?_
  simp only [testedGeneration, Finset.mem_filter] at hu
  exact h _ hu.2.2 _

/-- Real marked exit sums are additive in the mark. -/
theorem markedExitSum_sub {box exit : Set ℝ} (φ ψ : ℝ → ReproductionField → ℝ) (n : ℕ) (x : ℝ)
    (ω : ReproductionField) :
    markedExitSum box exit (fun z ω' => φ z ω' - ψ z ω') n x ω =
      markedExitSum box exit φ n x ω - markedExitSum box exit ψ n x ω := by
  unfold markedExitSum
  simp only [Finset.sum_sub_distrib]

/-- Real marked exit sums are homogeneous in the mark. -/
theorem markedExitSum_const_mul {box exit : Set ℝ} (c : ℝ) (φ : ℝ → ReproductionField → ℝ)
    (n : ℕ) (x : ℝ) (ω : ReproductionField) :
    markedExitSum box exit (fun z ω' => c * φ z ω') n x ω =
      c * markedExitSum box exit φ n x ω := by
  unfold markedExitSum
  simp only [Finset.mul_sum]

/-- Marked exit sums with values in `ℝ≥0∞` are additive in the mark. -/
theorem markedExitSum_add_ennreal {box exit : Set ℝ} (φ ψ : ℝ → ReproductionField → ℝ≥0∞)
    (n : ℕ) (x : ℝ) (ω : ReproductionField) :
    markedExitSum box exit (fun z ω' => φ z ω' + ψ z ω') n x ω =
      markedExitSum box exit φ n x ω + markedExitSum box exit ψ n x ω := by
  unfold markedExitSum
  simp only [Finset.sum_add_distrib]

/-- Marked exit sums with values in `ℝ≥0∞` are monotone in the mark. -/
theorem markedExitSum_le_of_le {box exit : Set ℝ} {φ ψ : ℝ → ReproductionField → ℝ≥0∞}
    (h : ∀ z ω', φ z ω' ≤ ψ z ω') (n : ℕ) (x : ℝ) (ω : ReproductionField) :
    markedExitSum box exit φ n x ω ≤ markedExitSum box exit ψ n x ω := by
  unfold markedExitSum
  exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun u _ => h _ _

/-- For a finite mark, the real part of a marked exit sum is the marked exit sum of the real
parts. -/
theorem markedExitSum_toReal {box exit : Set ℝ} {φ : ℝ → ReproductionField → ℝ≥0∞}
    (hφ : ∀ z ω', φ z ω' ≠ ⊤) (n : ℕ) (x : ℝ) (ω : ReproductionField) :
    (markedExitSum box exit φ n x ω).toReal =
      markedExitSum box exit (fun z ω' => (φ z ω').toReal) n x ω := by
  unfold markedExitSum
  rw [ENNReal.toReal_sum (fun k _ => ENNReal.sum_ne_top.mpr fun u _ => hφ _ _)]
  exact Finset.sum_congr rfl fun k _ => ENNReal.toReal_sum fun u _ => hφ _ _

/-- A finite marked exit sum through every depth is finite. -/
theorem markedExitSum_ne_top {box exit : Set ℝ} {φ : ℝ → ReproductionField → ℝ≥0∞}
    (hφ : ∀ z ω', φ z ω' ≠ ⊤) (n : ℕ) (x : ℝ) (ω : ReproductionField) :
    markedExitSum box exit φ n x ω ≠ ⊤ := by
  unfold markedExitSum
  exact ENNReal.sum_ne_top.mpr fun k _ => ENNReal.sum_ne_top.mpr fun u _ => hφ _ _

/-- A monotone sequence that is constant from `n₀` on has supremum its value at `n₀`. -/
theorem iSup_eq_of_eventually_const {g : ℕ → ℝ≥0∞} (hg : Monotone g) {n₀ : ℕ}
    (h : ∀ n, n₀ ≤ n → g n = g n₀) : (⨆ n, g n) = g n₀ := by
  refine le_antisymm (iSup_le fun n => ?_) (le_iSup g n₀)
  rcases le_total n n₀ with hn | hn
  · exact hg hn
  · exact (h n hn).le

/-! ## First strict lower exits -/

/-- The first strict lower exits are the exits from `[0, ∞)` into `(-∞, 0)`. -/
theorem firstNegativeProgeny_eq_tsum (x : ℝ) (ω : ReproductionField) :
    firstNegativeProgeny x ω =
      ∑' k, ((testedGeneration ω (ExitAt (Ici 0) (Iio 0) x ω) k).card : ℝ≥0∞) := by
  unfold firstNegativeProgeny testedGeneration
  refine tsum_congr fun k => ?_
  exact congrArg (fun S : Finset Address => (S.card : ℝ≥0∞))
    (Finset.filter_congr fun u _ => Iff.rfl)

/-- The first strict lower exits as the increasing limit of the marked exit sums of the unit
mark. -/
theorem firstNegativeProgeny_eq_iSup (x : ℝ) (ω : ReproductionField) :
    firstNegativeProgeny x ω =
      ⨆ n, markedExitSum (Ici 0) (Iio 0) (fun _ _ => (1 : ℝ≥0∞)) n x ω := by
  rw [iSup_markedExitSum, firstNegativeProgeny_eq_tsum]
  simp

/-- Finitely many first strict lower exits occupy finitely many generations. -/
theorem exists_testedGeneration_empty {x : ℝ} {ω : ReproductionField}
    (h : firstNegativeProgeny x ω ≠ ⊤) :
    ∃ n₀ : ℕ, ∀ k, n₀ < k → testedGeneration ω (ExitAt (Ici 0) (Iio 0) x ω) k = ∅ := by
  rw [firstNegativeProgeny_eq_tsum] at h
  have hfin := ENNReal.finite_const_le_of_tsum_ne_top h one_ne_zero
  obtain ⟨n₀, hn₀⟩ := hfin.bddAbove
  refine ⟨n₀, fun k hk => ?_⟩
  by_contra hne
  have h1 : (1 : ℝ≥0∞) ≤
      ((testedGeneration ω (ExitAt (Ici 0) (Iio 0) x ω) k).card : ℝ≥0∞) := by
    exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_of_ne_empty hne)
  exact absurd (hn₀ h1) (not_le.mpr hk)

/-! ## Means of product marks -/

/-- The mean of a marked exit sum with a product mark `w(z) ψ(ω')` is the mean of the weighted
exit sum times the mean of `ψ`. -/
theorem lintegral_markedExitSum_mul {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {box exit : Set ℝ} (hbox : MeasurableSet box)
    (hexit : MeasurableSet exit) {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {ψ : ReproductionField → ℝ≥0∞} (hψ : Measurable ψ) (n : ℕ) (x : ℝ) :
    ∫⁻ ω, markedExitSum box exit (fun z ω' => w z * ψ ω') n x ω ∂fieldLaw R =
      (∫⁻ ω, wExitSum box exit w n x ω ∂fieldLaw R) * ∫⁻ ω, ψ ω ∂fieldLaw R := by
  have hmeas := measurable_markedExitSum (β := ℝ≥0∞) hbox hexit
    (φ := fun z ω' => w z * ψ ω') ((hw.comp measurable_fst).mul (hψ.comp measurable_snd))
  induction n generalizing x with
  | zero =>
    simp only [markedExitSum_zero, wExitSum_zero]
    split_ifs
    · rw [lintegral_const_mul _ hψ, lintegral_const, measure_univ, mul_one]
    · simp
  | succ n ih =>
    have hC : (fun ω => markedExitSum box exit (fun z ω' => w z * ψ ω') (n + 1) x ω)
        =ᵐ[fieldLaw R] fun ω => (if x ∈ exit then w x * ψ ω else 0) + if x ∈ box then
          ∑ i : Fin d, markedExitSum box exit (fun z ω' => w z * ψ ω') n
            (x + (ω []).2 i.val) (subfield ω (i.val + 1)) else 0 := by
      filter_upwards [ae_forall_count_eq' R d hR] with ω hω
      exact markedExitSum_succ_of_count (hω [])
    rw [lintegral_congr_ae hC, lintegral_wExitSum_succ hR hbox hexit hw n x]
    have hG : Measurable (fun y : ℝ => ∫⁻ ω, wExitSum box exit w n y ω ∂fieldLaw R) :=
      (measurable_wExitSum hbox hexit hw n).lintegral_prod_right'
    have hA : Measurable fun ω : ReproductionField => if x ∈ exit then w x * ψ ω else 0 := by
      split_ifs
      · exact hψ.const_mul _
      · exact measurable_const
    rw [lintegral_add_left hA]
    have h1 : (∫⁻ ω, (if x ∈ exit then w x * ψ ω else 0) ∂fieldLaw R) =
        (if x ∈ exit then w x else 0) * ∫⁻ ω, ψ ω ∂fieldLaw R := by
      split_ifs
      · exact lintegral_const_mul _ hψ
      · simp
    rw [h1, add_mul]
    congr 1
    split_ifs with hb
    · have hGs : Measurable (fun r : Reproduction => ∑ i : Fin d,
          ∫⁻ ω, wExitSum box exit w n (x + r.2 i.val) ω ∂fieldLaw R) :=
        Finset.measurable_fun_sum _ fun i _ => hG.comp (by fun_prop)
      rw [lintegral_children_sum' hR (hmeas n) x, ← lintegral_root_sum hR x hG,
        ← lintegral_mul_const _ hGs]
      refine lintegral_congr fun r => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => ih (x + r.2 i.val)
    · simp

/-! ## Bounds on `d`-ary fields -/

/-- A real marked exit sum on a field with litters of size `d` is bounded by the mark bound
times the number of vertices through depth `n`. -/
private theorem abs_markedExitSum_le {d : ℕ} {box exit : Set ℝ} {φ : ℝ → ReproductionField → ℝ}
    {Φ : ℝ} (hΦ0 : 0 ≤ Φ) (hΦ : ∀ z ω, |φ z ω| ≤ Φ) (n : ℕ) (x : ℝ) (ω : ReproductionField)
    (hω : ∀ u, (ω u).1 = d) :
    |markedExitSum box exit φ n x ω| ≤ Φ * ∑ k ∈ Finset.range (n + 1), (d : ℝ) ^ k := by
  induction n generalizing x ω with
  | zero =>
    rw [markedExitSum_zero]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    split_ifs
    · exact hΦ x ω
    · simpa using hΦ0
  | succ n ih =>
    rw [markedExitSum_succ_of_count (hω [])]
    have h1 : |(if x ∈ exit then φ x ω else 0)| ≤ Φ := by
      split_ifs
      · exact hΦ x ω
      · simpa using hΦ0
    have h2 : |(if x ∈ box then ∑ i : Fin d, markedExitSum box exit φ n (x + (ω []).2 i.val)
        (subfield ω (i.val + 1)) else 0)| ≤
        (d : ℝ) * (Φ * ∑ k ∈ Finset.range (n + 1), (d : ℝ) ^ k) := by
      split_ifs
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin d, |markedExitSum box exit φ n (x + (ω []).2 i.val)
              (subfield ω (i.val + 1))| ≤
            ∑ _i : Fin d, Φ * ∑ k ∈ Finset.range (n + 1), (d : ℝ) ^ k :=
              Finset.sum_le_sum fun i _ => ih _ _ fun u => hω ((i.val + 1) :: u)
          _ = _ := by simp
      · simp only [abs_zero]
        positivity
    have hsum : ∑ k ∈ Finset.range (n + 1 + 1), (d : ℝ) ^ k =
        1 + (d : ℝ) * ∑ k ∈ Finset.range (n + 1), (d : ℝ) ^ k := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      simp [pow_succ, mul_comm]
    rw [hsum]
    calc _ ≤ |(if x ∈ exit then φ x ω else 0)| + |(if x ∈ box then ∑ i : Fin d,
          markedExitSum box exit φ n (x + (ω []).2 i.val) (subfield ω (i.val + 1)) else 0)| :=
          abs_add_le _ _
      _ ≤ Φ + (d : ℝ) * (Φ * ∑ k ∈ Finset.range (n + 1), (d : ℝ) ^ k) := add_le_add h1 h2
      _ = _ := by ring

/-! ## Real integrals split at the root -/

private theorem measurable_split (d : ℕ) : Measurable (fun ω : ReproductionField =>
    (ω [], fun i : Fin d => subfield ω (i.val + 1))) :=
  (measurable_pi_apply []).prodMk (Measurable.of_eval fun i => measurable_subfield (i.val + 1))

private theorem map_split_eq {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) :
    (fieldLaw R).map (fun ω => (ω [], fun i : Fin d => subfield ω (i.val + 1))) =
      R.prod (Measure.pi fun _ : Fin d => fieldLaw R) := by
  have hP : (fieldLaw R).restrict {ω | (ω []).1 = d} = fieldLaw R :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_forall_count_eq' R d hR).mono fun ω hω => hω [])
  have hR' : R.restrict {r | r.1 = d} = R := by
    apply Measure.restrict_eq_self_of_ae_mem
    change ∀ᵐ r ∂R, r.1 = d
    exact ae_root_count' hR
  have hmap := fieldLaw_restrict_root R d
  rw [hP, hR'] at hmap
  exact hmap

private theorem integral_splitField {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d)
    {F : Reproduction × (Fin d → ReproductionField) → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ p, |F p| ≤ B) :
    ∫ ω, F (ω [], fun i : Fin d => subfield ω (i.val + 1)) ∂fieldLaw R =
      ∫ r, ∫ f, F (r, f) ∂(Measure.pi fun _ : Fin d => fieldLaw R) ∂R := by
  rw [← integral_map (measurable_split d).aemeasurable hF.aestronglyMeasurable, map_split_eq hR,
    integral_prod _ (Integrable.of_bound hF.aestronglyMeasurable B
      (Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (hB p)))]

private theorem integral_pi_eval {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} (i : Fin d) {f : Ω → ℝ} (hf : Measurable f) :
    ∫ p, f (p i) ∂Measure.pi (fun _ : Fin d => μ) = ∫ ω, f ω ∂μ := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable,
    (measurePreserving_eval (fun _ : Fin d => μ) i).map_eq]

private theorem integral_pi_pair {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} {i j : Fin d} (hij : i ≠ j) {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    ∫ p, f (p i) * g (p j) ∂Measure.pi (fun _ : Fin d => μ) = (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ := by
  have hmap : (Measure.pi fun _ : Fin d => μ).map (fun p => (p i, p j)) = μ.prod μ := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_eval_prod hij
  have hfg : Measurable (fun z : Ω × Ω => f z.1 * g z.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  rw [← integral_prod_mul f g, ← hmap, integral_map (by fun_prop) hfg.aestronglyMeasurable]

private theorem integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hB ω))

private theorem integral_pi_sum_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} {g : Fin d → Ω → ℝ} (hg : ∀ i, Measurable (g i)) {B : ℝ}
    (hgB : ∀ i ω, |g i ω| ≤ B) :
    ∫ p, (∑ i, g i (p i)) ^ 2 ∂Measure.pi (fun _ : Fin d => μ) =
      ∑ i, ((∫ ω, g i ω ^ 2 ∂μ) +
        ∑ i' ∈ Finset.univ.erase i, (∫ ω, g i ω ∂μ) * ∫ ω, g i' ω ∂μ) := by
  have hexp : ∀ p : Fin d → Ω, (∑ i, g i (p i)) ^ 2 =
      ∑ i, (g i (p i) ^ 2 + ∑ i' ∈ Finset.univ.erase i, g i (p i) * g i' (p i')) := by
    intro p
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
  simp_rw [hexp]
  have hint (i i' : Fin d) : Integrable (fun p : Fin d → Ω => g i (p i) * g i' (p i'))
      (Measure.pi fun _ => μ) := by
    refine integrable_of_abs_le (f := fun p : Fin d → Ω => g i (p i) * g i' (p i'))
      (((hg i).comp (measurable_pi_apply i)).mul
      ((hg i').comp (measurable_pi_apply i'))) (B := B * B) fun p => ?_
    rw [abs_mul]
    exact mul_le_mul (hgB i (p i)) (hgB i' (p i')) (abs_nonneg _)
      ((abs_nonneg _).trans (hgB i (p i)))
  have hint2 (i : Fin d) : Integrable (fun p : Fin d → Ω => g i (p i) ^ 2)
      (Measure.pi fun _ => μ) := by
    simpa only [sq] using hint i i
  have hint3 (i : Fin d) : Integrable (fun p : Fin d → Ω => g i (p i) ^ 2 +
      ∑ i' ∈ Finset.univ.erase i, g i (p i) * g i' (p i')) (Measure.pi fun _ => μ) :=
    (hint2 i).add (integrable_finsetSum _ fun i' _ => hint i i')
  rw [integral_finsetSum _ (fun i _ => hint3 i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (hint2 i) (integrable_finsetSum _ fun i' _ => hint i i'),
    integral_finsetSum _ (fun i' _ => hint i i'), integral_pi_eval μ i ((hg i).pow_const 2)]
  congr 1
  refine Finset.sum_congr rfl fun i' hi' => ?_
  exact integral_pi_pair μ (Finset.ne_of_mem_erase hi').symm (hg i) (hg i')

private theorem integral_pi_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} {g : Fin d → Ω → ℝ} (hg : ∀ i, Measurable (g i)) {B : ℝ}
    (hgB : ∀ i ω, |g i ω| ≤ B) :
    ∫ p, ∑ i, g i (p i) ∂Measure.pi (fun _ : Fin d => μ) = ∑ i, ∫ ω, g i ω ∂μ := by
  rw [integral_finsetSum _ (fun i _ => integrable_of_abs_le (f := fun p : Fin d → Ω => g i (p i))
    ((hg i).comp (measurable_pi_apply i)) (fun p => hgB i (p i)))]
  exact Finset.sum_congr rfl fun i _ => integral_pi_eval μ i (hg i)

private theorem abs_integral_le_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {Φ : ℝ} (hf : ∀ ω, |f ω| ≤ Φ) :
    |∫ ω, f ω ∂μ| ≤ Φ := by
  calc |∫ ω, f ω ∂μ| ≤ ∫ ω, |f ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ω, Φ ∂μ := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_const Φ) (Eventually.of_forall hf)
    _ = Φ := by simp

/-! ## The second moment of real marked exit sums -/

/-- The second moment of a real marked exit sum from `[0, ∞)` into `(-∞, 0)`. The mark is
bounded by `Φ`, and its mean `φ̄`, restricted to the exit set, averages to zero over the root
children from every nonnegative start. Then every mean of the marked exit sums vanishes from a
nonnegative start, the cross terms of distinct root children are at most `d² Φ²`, and a
supersolution absorbing this source and dominating `Φ²` below zero bounds the second moments. -/
theorem lintegral_sq_markedExitSum_le {R : Measure Reproduction} [IsProbabilityMeasure R]
    {d : ℕ} (hR : R.map Prod.fst = Measure.dirac d) {φ : ℝ → ReproductionField → ℝ}
    (hφ : Measurable (Function.uncurry φ)) {Φ : ℝ} (hΦ0 : 0 ≤ Φ) (hΦ : ∀ z ω, |φ z ω| ≤ Φ)
    (hmean : ∀ y, 0 ≤ y → ∫ ρ, ∑ i : Fin d, (Iio (0 : ℝ)).indicator
      (fun z => ∫ ω, φ z ω ∂fieldLaw R) (y + ρ.2 i.val) ∂R = 0)
    {G : ℝ → ℝ≥0∞} (hGm : Measurable G) (hGneg : ∀ y, y < 0 → ENNReal.ofReal (Φ ^ 2) ≤ G y)
    (hGstep : ∀ y, 0 ≤ y →
      (∫⁻ u, G (y + u) ∂intensity R) + ENNReal.ofReal ((d : ℝ) ^ 2 * Φ ^ 2) ≤ G y)
    (n : ℕ) (y : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (markedExitSum (Ici 0) (Iio 0) φ n y ω ^ 2) ∂fieldLaw R ≤ G y := by
  classical
  set P := fieldLaw R with hPdef
  have hXm (n : ℕ) : Measurable (fun p : ℝ × ReproductionField =>
      markedExitSum (Ici 0) (Iio 0) φ n p.1 p.2) :=
    measurable_markedExitSum measurableSet_Ici measurableSet_Iio hφ n
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ → ℝ, B = fun n => Φ * ∑ k ∈ Finset.range (n + 1), (d : ℝ) ^ k :=
    ⟨_, rfl⟩
  have hB0 (n : ℕ) : 0 ≤ B n := by
    rw [hBdef]
    exact mul_nonneg hΦ0 (Finset.sum_nonneg fun k _ => by positivity)
  have hbd (n : ℕ) (y : ℝ) (ω : ReproductionField) (hω : ∀ u, (ω u).1 = d) :
      |markedExitSum (Ici 0) (Iio 0) φ n y ω| ≤ B n := by
    rw [hBdef]
    exact abs_markedExitSum_le hΦ0 hΦ n y ω hω
  -- The clamped sums.
  obtain ⟨Xc, hXcdef⟩ : ∃ Xc : ℕ → ℝ → ReproductionField → ℝ, Xc = fun n y ω =>
      max (-B n) (min (B n) (markedExitSum (Ici 0) (Iio 0) φ n y ω)) := ⟨_, rfl⟩
  have hXcm (n : ℕ) : Measurable (fun p : ℝ × ReproductionField => Xc n p.1 p.2) := by
    rw [hXcdef]
    exact measurable_const.max (measurable_const.min (hXm n))
  have hXcb (n : ℕ) (y : ℝ) (ω : ReproductionField) : |Xc n y ω| ≤ B n := by
    rw [hXcdef, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [hB0 n]) (min_le_left _ _)⟩
  have hXceq (n : ℕ) (y : ℝ) (ω : ReproductionField) (hω : ∀ u, (ω u).1 = d) :
      Xc n y ω = markedExitSum (Ici 0) (Iio 0) φ n y ω := by
    have h := abs_le.mp (hbd n y ω hω)
    simp only [hXcdef]
    rw [min_eq_right h.2, max_eq_right h.1]
  have hzero_neg (y : ℝ) (hy : y < 0) (ω : ReproductionField) (hω : ∀ u, (ω u).1 = d) :
      Xc 0 y ω = φ y ω := by
    rw [hXceq 0 y ω hω, markedExitSum_zero, ite_eq_left (show y ∈ Iio (0 : ℝ) from hy)]
  have hzero_pos (y : ℝ) (hy : ¬ y < 0) (ω : ReproductionField) (hω : ∀ u, (ω u).1 = d) :
      Xc 0 y ω = 0 := by
    rw [hXceq 0 y ω hω, markedExitSum_zero, ite_eq_right (show y ∉ Iio (0 : ℝ) from hy)]
  have hrec_neg (n : ℕ) (y : ℝ) (hy : y < 0) (ω : ReproductionField)
      (hω : ∀ u, (ω u).1 = d) : Xc (n + 1) y ω = φ y ω := by
    rw [hXceq (n + 1) y ω hω, markedExitSum_succ_of_count (hω []),
      ite_eq_left (show y ∈ Iio (0 : ℝ) from hy),
      ite_eq_right (show y ∉ Ici (0 : ℝ) from not_le.mpr hy), add_zero]
  have hrec_pos (n : ℕ) (y : ℝ) (hy : ¬ y < 0) (ω : ReproductionField)
      (hω : ∀ u, (ω u).1 = d) :
      Xc (n + 1) y ω = ∑ i : Fin d, Xc n (y + (ω []).2 i.val) (subfield ω (i.val + 1)) := by
    rw [hXceq (n + 1) y ω hω, markedExitSum_succ_of_count (hω []),
      ite_eq_right (show y ∉ Iio (0 : ℝ) from hy),
      ite_eq_left (show y ∈ Ici (0 : ℝ) from not_lt.mp hy), zero_add]
    exact Finset.sum_congr rfl fun i _ => (hXceq n _ _ fun u => hω ((i.val + 1) :: u)).symm
  have hae : ∀ᵐ ω ∂P, ∀ u, (ω u).1 = d := ae_forall_count_eq' R d hR
  -- The means.
  set φbar : ℝ → ℝ := fun z => ∫ ω, φ z ω ∂P with hφbar
  have hφbar_le (z : ℝ) : |φbar z| ≤ Φ := abs_integral_le_of_abs_le (hΦ z)
  have hXcint (n : ℕ) (z : ℝ) : Integrable (fun ω => Xc n z ω) P :=
    integrable_of_abs_le ((hXcm n).comp (measurable_const.prodMk measurable_id))
      (hXcb n z)
  have hsumB (n : ℕ) (y : ℝ) (p : Reproduction × (Fin d → ReproductionField)) :
      |∑ i : Fin d, Xc n (y + p.1.2 i.val) (p.2 i)| ≤ d * B n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin d, |Xc n (y + p.1.2 i.val) (p.2 i)| ≤ ∑ _i : Fin d, B n :=
          Finset.sum_le_sum fun i _ => hXcb n _ _
      _ = d * B n := by simp
  have hFm (n : ℕ) (y : ℝ) : Measurable (fun p : Reproduction × (Fin d → ReproductionField) =>
      ∑ i : Fin d, Xc n (y + p.1.2 i.val) (p.2 i)) :=
    Finset.measurable_fun_sum _ fun i _ => (hXcm n).comp
      (by fun_prop : Measurable fun p : Reproduction × (Fin d → ReproductionField) =>
        (y + p.1.2 i.val, p.2 i))
  have hmean_children (n : ℕ) (y : ℝ) :
      ∫ ω, ∑ i : Fin d, Xc n (y + (ω []).2 i.val) (subfield ω (i.val + 1)) ∂P =
        ∫ r, ∑ i : Fin d, ∫ ω, Xc n (y + r.2 i.val) ω ∂P ∂R := by
    rw [integral_splitField hR (hFm n y) (hsumB n y)]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    exact integral_pi_sum P (g := fun i => Xc n (y + r.2 i.val))
      (fun i => (hXcm n).comp (measurable_const.prodMk measurable_id)) (fun i ω => hXcb n _ ω)
  have hm : ∀ n y, ∫ ω, Xc n y ω ∂P = (Iio (0 : ℝ)).indicator φbar y := by
    intro n
    induction n with
    | zero =>
      intro y
      by_cases hy : y < 0
      · rw [integral_congr_ae (hae.mono fun ω hω => hzero_neg y hy ω hω),
          Set.indicator_of_mem (show y ∈ Iio (0 : ℝ) from hy)]
      · rw [integral_congr_ae (hae.mono fun ω hω => hzero_pos y hy ω hω), integral_zero,
          Set.indicator_of_notMem (show y ∉ Iio (0 : ℝ) from hy)]
    | succ n ih =>
      intro y
      by_cases hy : y < 0
      · rw [integral_congr_ae (hae.mono fun ω hω => hrec_neg n y hy ω hω),
          Set.indicator_of_mem (show y ∈ Iio (0 : ℝ) from hy)]
      · rw [integral_congr_ae (hae.mono fun ω hω => hrec_pos n y hy ω hω),
          Set.indicator_of_notMem (show y ∉ Iio (0 : ℝ) from hy), hmean_children n y]
        simp_rw [ih]
        exact hmean y (not_lt.mp hy)
  have hm_le (n : ℕ) (z : ℝ) : |∫ ω, Xc n z ω ∂P| ≤ Φ := by
    rw [hm n z]
    by_cases hz : z ∈ Iio (0 : ℝ)
    · rw [Set.indicator_of_mem hz]
      exact hφbar_le z
    · rw [Set.indicator_of_notMem hz, abs_zero]
      exact hΦ0
  -- The second moments.
  have hsq_eq (n : ℕ) (z : ℝ) :
      ∫⁻ ω, ENNReal.ofReal (Xc n z ω ^ 2) ∂P = ENNReal.ofReal (∫ ω, Xc n z ω ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal]
    · exact integrable_of_abs_le (((hXcm n).comp
        (measurable_const.prodMk measurable_id)).pow_const 2) (B := B n * B n) fun ω => by
        rw [abs_pow, sq]
        exact mul_le_mul (hXcb n z ω) (hXcb n z ω) (abs_nonneg _) (hB0 n)
    · exact Eventually.of_forall fun ω => sq_nonneg _
  have hneg (n : ℕ) (z : ℝ) (hz : z < 0) :
      ∫⁻ ω, ENNReal.ofReal (Xc n z ω ^ 2) ∂P ≤ G z := by
    have heqz : ∀ᵐ ω ∂P, Xc n z ω = φ z ω := by
      cases n with
      | zero => exact hae.mono fun ω hω => hzero_neg z hz ω hω
      | succ n => exact hae.mono fun ω hω => hrec_neg n z hz ω hω
    calc ∫⁻ ω, ENNReal.ofReal (Xc n z ω ^ 2) ∂P = ∫⁻ ω, ENNReal.ofReal (φ z ω ^ 2) ∂P :=
          lintegral_congr_ae (heqz.mono fun ω hω => by simp only [hω])
      _ ≤ ∫⁻ _ω, ENNReal.ofReal (Φ ^ 2) ∂P := lintegral_mono fun ω =>
          ENNReal.ofReal_le_ofReal (by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hΦ z ω) 2)
      _ = ENNReal.ofReal (Φ ^ 2) := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ G z := hGneg z hz
  have hsq : ∀ n z, ∫⁻ ω, ENNReal.ofReal (Xc n z ω ^ 2) ∂P ≤ G z := by
    intro n
    induction n with
    | zero =>
      intro z
      by_cases hz : z < 0
      · exact hneg 0 z hz
      · have h0 : (fun ω => ENNReal.ofReal (Xc 0 z ω ^ 2)) =ᵐ[P] fun _ => 0 :=
          hae.mono fun ω hω => by simp [hzero_pos z hz ω hω]
        rw [lintegral_congr_ae h0, lintegral_zero]
        exact zero_le
    | succ n ih =>
      intro z
      by_cases hz : z < 0
      · exact hneg (n + 1) z hz
      have hz' : 0 ≤ z := not_lt.mp hz
      have heqz : ∀ᵐ ω ∂P, Xc (n + 1) z ω =
          ∑ i : Fin d, Xc n (z + (ω []).2 i.val) (subfield ω (i.val + 1)) :=
        hae.mono fun ω hω => hrec_pos n z hz ω hω
      have heqz2 : (fun ω => Xc (n + 1) z ω ^ 2) =ᵐ[P] fun ω =>
          (∑ i : Fin d, Xc n (z + (ω []).2 i.val) (subfield ω (i.val + 1))) ^ 2 :=
        heqz.mono fun ω hω => by simp only [hω]
      -- the second moment of the children sum
      have hFsq : Measurable (fun p : Reproduction × (Fin d → ReproductionField) =>
          (∑ i : Fin d, Xc n (z + p.1.2 i.val) (p.2 i)) ^ 2) := (hFm n z).pow_const 2
      have hFsqB (p : Reproduction × (Fin d → ReproductionField)) :
          |(∑ i : Fin d, Xc n (z + p.1.2 i.val) (p.2 i)) ^ 2| ≤ (d * B n) * (d * B n) := by
        rw [abs_pow, sq]
        exact mul_le_mul (hsumB n z p) (hsumB n z p) (abs_nonneg _)
          (mul_nonneg (Nat.cast_nonneg d) (hB0 n))
      set J : Reproduction → ℝ := fun r =>
        ∑ i : Fin d, ∫ ω, Xc n (z + r.2 i.val) ω ^ 2 ∂P + (d : ℝ) ^ 2 * Φ ^ 2 with hJ
      have hJm : Measurable J := by
        have hk (i : Fin d) : Measurable (fun r : Reproduction =>
            ∫ ω, Xc n (z + r.2 i.val) ω ^ 2 ∂P) := by
          have h := ((hXcm n).pow_const 2).stronglyMeasurable.integral_prod_right'
            (ν := P)
          exact h.measurable.comp (measurable_const.add
            ((measurable_pi_apply i.val).comp measurable_snd))
        exact (Finset.measurable_fun_sum _ fun i _ => hk i).add measurable_const
      have hJ0 (r : Reproduction) : 0 ≤ J r := by
        simp only [hJ]
        exact add_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _)
          (by positivity)
      have hJB (r : Reproduction) : |J r| ≤ d * (B n * B n) + (d : ℝ) ^ 2 * Φ ^ 2 := by
        rw [abs_of_nonneg (hJ0 r)]
        simp only [hJ]
        refine add_le_add ?_ le_rfl
        calc ∑ i : Fin d, ∫ ω, Xc n (z + r.2 i.val) ω ^ 2 ∂P ≤ ∑ _i : Fin d, B n * B n :=
              Finset.sum_le_sum fun i _ => by
                have h := abs_integral_le_of_abs_le (μ := P)
                  (f := fun ω => Xc n (z + r.2 i.val) ω ^ 2) (Φ := B n * B n) fun ω => by
                    rw [abs_pow, sq]
                    exact mul_le_mul (hXcb n _ ω) (hXcb n _ ω) (abs_nonneg _) (hB0 n)
                exact (le_abs_self _).trans h
          _ = d * (B n * B n) := by simp
      have hinner (r : Reproduction) :
          ∫ f, (∑ i : Fin d, Xc n (z + r.2 i.val) (f i)) ^ 2
            ∂(Measure.pi fun _ : Fin d => P) ≤ J r := by
        rw [integral_pi_sum_sq P (g := fun i => Xc n (z + r.2 i.val))
          (fun i => (hXcm n).comp (measurable_const.prodMk measurable_id))
          (fun i ω => hXcb n _ ω)]
        simp only [hJ]
        rw [Finset.sum_add_distrib]
        refine add_le_add le_rfl ?_
        calc ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
              (∫ ω, Xc n (z + r.2 i.val) ω ∂P) * ∫ ω, Xc n (z + r.2 i'.val) ω ∂P ≤
            ∑ _i : Fin d, ∑ _i' : Fin d, Φ * Φ := by
              refine Finset.sum_le_sum fun i _ => ?_
              refine (Finset.sum_le_sum fun i' _ => ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _)
                  fun _ _ _ => mul_nonneg hΦ0 hΦ0)
              refine (le_abs_self _).trans ?_
              rw [abs_mul]
              exact mul_le_mul (hm_le n _) (hm_le n _) (abs_nonneg _) hΦ0
          _ = (d : ℝ) ^ 2 * Φ ^ 2 := by simp; ring
      calc ∫⁻ ω, ENNReal.ofReal (Xc (n + 1) z ω ^ 2) ∂P
          = ENNReal.ofReal (∫ ω, (∑ i : Fin d,
              Xc n (z + (ω []).2 i.val) (subfield ω (i.val + 1))) ^ 2 ∂P) := by
            rw [hsq_eq, integral_congr_ae heqz2]
        _ = ENNReal.ofReal (∫ r, ∫ f, (∑ i : Fin d, Xc n (z + r.2 i.val) (f i)) ^ 2
              ∂(Measure.pi fun _ : Fin d => P) ∂R) := by
            rw [integral_splitField hR hFsq hFsqB]
        _ ≤ ENNReal.ofReal (∫ r, J r ∂R) := by
            refine ENNReal.ofReal_le_ofReal (integral_mono_of_nonneg ?_
              (integrable_of_abs_le hJm hJB) (Eventually.of_forall hinner))
            exact Eventually.of_forall fun r => integral_nonneg fun f => sq_nonneg _
        _ = ∫⁻ r, ENNReal.ofReal (J r) ∂R :=
            ofReal_integral_eq_lintegral_ofReal (integrable_of_abs_le hJm hJB)
              (Eventually.of_forall hJ0)
        _ ≤ ∫⁻ r, (∑ i : Fin d, G (z + r.2 i.val)) + ENNReal.ofReal ((d : ℝ) ^ 2 * Φ ^ 2) ∂R := by
            refine lintegral_mono fun r => ?_
            simp only [hJ]
            rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => integral_nonneg fun ω =>
              sq_nonneg _) (by positivity), ENNReal.ofReal_sum_of_nonneg fun i _ =>
              integral_nonneg fun ω => sq_nonneg _]
            refine add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl
            rw [← hsq_eq]
            exact ih _
        _ = (∫⁻ u, G (z + u) ∂intensity R) + ENNReal.ofReal ((d : ℝ) ^ 2 * Φ ^ 2) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_root_sum hR z hGm]
        _ ≤ G z := hGstep z hz'
  calc ∫⁻ ω, ENNReal.ofReal (markedExitSum (Ici 0) (Iio 0) φ n y ω ^ 2) ∂P =
      ∫⁻ ω, ENNReal.ofReal (Xc n y ω ^ 2) ∂P :=
        lintegral_congr_ae (hae.mono fun ω hω => by simp only [hXceq n y ω hω])
    _ ≤ G y := hsq n y

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
