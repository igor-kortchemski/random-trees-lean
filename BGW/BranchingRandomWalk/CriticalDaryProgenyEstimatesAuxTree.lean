/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

/-!
# Exit counts of a branching random walk with deterministic litters

Implementation helpers for the critical deterministic d-ary progeny estimates. For a reproduction
law whose litters all have size `d`, this module splits the field at the root into the root
reproduction and `d` independent subfields, and derives the first- and second-moment recursions
for the number of exits from an interval: the first moment is controlled by a supersolution of
the one-step intensity operator, and the second moment by a supersolution that also absorbs the
cross terms over the `d (d - 1)` ordered pairs of distinct root children
([AidekonHuZindy2013], proof of Lemma 14).

The arguments are copied from the private binary helpers of `CriticalProgenyMomentsAuxTree`,
`CriticalProgenyMomentsAuxBounds` and `CriticalProgenyMomentsAuxSecond`, with the two-child split
replaced by a `d`-child split and without the edge tests of the binary exit counts, which the
d-ary argument does not use.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical

namespace BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

open BGW.LocallyFinite

/-! ## Splitting a field with deterministic litters at the root -/

/-- Deterministic litters at the root, from the count marginal. -/
theorem ae_root_count {R : Measure Reproduction} {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) : ∀ᵐ r ∂R, r.1 = d := by
  have hs : MeasurableSet {k : ℕ | k = d} := measurableSet_singleton _
  rw [← ae_map_iff measurable_fst.aemeasurable hs, hR, ae_dirac_iff hs]

/-- With deterministic litters of size `d`, the field is the root reproduction together with
`d` independent copies of the field (copied from the binary `lintegral_splitField`). -/
theorem lintegral_splitField {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d)
    {F : Reproduction × (Fin d → ReproductionField) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, F (ω [], fun i : Fin d => subfield ω (i.val + 1)) ∂fieldLaw R) =
      ∫⁻ r, ∫⁻ f, F (r, f) ∂(Measure.pi fun _ : Fin d => fieldLaw R) ∂R := by
  have hP : (fieldLaw R).restrict {ω | (ω []).1 = d} = fieldLaw R :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_forall_count_eq R d hR).mono fun ω hω => hω [])
  have hR' : R.restrict {r | r.1 = d} = R := by
    apply Measure.restrict_eq_self_of_ae_mem
    change ∀ᵐ r ∂R, r.1 = d
    exact ae_root_count hR
  have hsplit : Measurable (fun ω : ReproductionField =>
      (ω [], fun i : Fin d => subfield ω (i.val + 1))) :=
    (measurable_pi_apply []).prodMk (Measurable.of_eval fun i => measurable_subfield (i.val + 1))
  have hmap := fieldLaw_restrict_root R d
  rw [hP, hR'] at hmap
  rw [← lintegral_map hF hsplit, hmap, lintegral_prod _ hF.aemeasurable]

/-- With deterministic litters of size `d`, summing over the `d` root children integrates
against the one-step intensity (copied from the binary `lintegral_root_two`). -/
theorem lintegral_root_sum {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ r, ∑ i : Fin d, g (r.2 i.val) ∂R) = ∫⁻ u, g u ∂intensity R := by
  rw [lintegral_intensity R hg]
  apply lintegral_congr_ae
  filter_upwards [ae_root_count hR] with r hr
  rcases r with ⟨k, e⟩
  change k = d at hr
  subst k
  rfl

/-- At unit exponential intensity, the exponentially weighted intensity is the tilted step law
(copied from the binary `lintegral_tilted_step`). -/
theorem lintegral_tilted_step {R : Measure Reproduction} [IsProbabilityMeasure R] {ρ : ℝ}
    (hI : exponentialIntensity R ρ = 1) (b : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ u, ENNReal.ofReal (Real.exp (ρ * (b + u))) * g u ∂intensity R) =
      ENNReal.ofReal (Real.exp (ρ * b)) * ∫⁻ u, g u ∂tiltedStepLaw R ρ := by
  rw [tiltedStepLaw_of_exponentialIntensity_eq_one R hI, weightedIntensity,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg,
    ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr
  intro u
  rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 3
  ring

/-- Two distinct coordinates of a finite independent product integrate as a product. -/
theorem lintegral_pi_pair {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {i j : Fin d} (hij : i ≠ j) {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ p, f (p i) * g (p j) ∂Measure.pi fun _ : Fin d => P) =
      (∫⁻ ω, f ω ∂P) * ∫⁻ ω, g ω ∂P := by
  have hmap : (Measure.pi fun _ : Fin d => P).map (fun p => (p i, p j)) = P.prod P := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_eval_prod hij
  calc
    (∫⁻ p, f (p i) * g (p j) ∂Measure.pi fun _ : Fin d => P) =
        ∫⁻ z, f z.1 * g z.2 ∂(Measure.pi fun _ : Fin d => P).map (fun p => (p i, p j)) := by
      rw [lintegral_map (by fun_prop) (by fun_prop)]
    _ = _ := by rw [hmap, lintegral_prod_mul hf.aemeasurable hg.aemeasurable]

/-! ## Exit counts -/

/-- An exit from `box` into `exit`: every strict ancestor lies in `box` and the vertex itself in
`exit`. -/
def ExitAt (box exit : Set ℝ) (x : ℝ) (ω : ReproductionField) (u : Address) : Prop :=
  (∀ k < u.length, position x ω (u.take k) ∈ box) ∧ position x ω u ∈ exit

/-- An exit through a root child is an exit of that child's subfield from a start in the box
(copied from the binary `exitAt_cons`). -/
theorem exitAt_cons (box exit : Set ℝ) (x : ℝ) (ω : ReproductionField) (j : ℕ) (u : Address) :
    ExitAt box exit x ω (j :: u) ↔
      x ∈ box ∧ ExitAt box exit (x + (ω []).2 (j - 1)) (subfield ω j) u := by
  unfold ExitAt
  rw [position_cons]
  constructor
  · rintro ⟨hbox, hlast⟩
    refine ⟨by simpa using hbox 0 (by simp), ?_, hlast⟩
    intro k hk
    simpa using hbox (k + 1) (by simpa using Nat.succ_lt_succ hk)
  · rintro ⟨hx, hbox, hlast⟩
    refine ⟨?_, hlast⟩
    intro k hk
    cases k with
    | zero => simpa using hx
    | succ k => simpa using hbox k (by simpa using hk)

/-- The generation of present addresses passing a given test. -/
def testedGeneration (ω : ReproductionField) (test : Address → Prop) (n : ℕ) :
    Finset Address :=
  (generation (tree ω) n).filter test

/-- A tested generation `n + 1` splits along the root litter. -/
theorem card_testedGeneration_succ (ω : ReproductionField) (test : Address → Prop) (n : ℕ) :
    ((testedGeneration ω test (n + 1)).card : ℝ≥0∞) =
      ∑ j ∈ Finset.range (ω []).1, ((testedGeneration (subfield ω (j + 1))
        (fun u => test ((j + 1) :: u)) n).card : ℝ≥0∞) := by
  rw [eq_biUnion_image_cons ω n (testedGeneration ω test (n + 1))
    (fun j => testedGeneration (subfield ω (j + 1)) (fun u => test ((j + 1) :: u)) n)
    test (fun j u => test ((j + 1) :: u))
    (fun u => by simp [testedGeneration]) (fun j u => by simp [testedGeneration])
    (fun j u => Iff.rfl), card_biUnion_image_cons, Nat.cast_sum]

/-- The count of exits through a finite depth. -/
def exitCount (box exit : Set ℝ) (n : ℕ) (x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n + 1), ((testedGeneration ω (ExitAt box exit x ω) k).card : ℝ≥0∞)

/-- The root is an exit exactly when the start lies in `exit`. -/
theorem card_testedGeneration_exitAt_zero (box exit : Set ℝ) (x : ℝ) (ω : ReproductionField) :
    ((testedGeneration ω (ExitAt box exit x ω) 0).card : ℝ≥0∞) =
      if x ∈ exit then 1 else 0 := by
  by_cases hx : x ∈ exit <;> simp [testedGeneration, generation, ExitAt,
    Finset.filter_singleton, hx]

/-- The exit count at depth zero (copied from the binary `exitCount_zero`). -/
theorem exitCount_zero (box exit : Set ℝ) (x : ℝ) (ω : ReproductionField) :
    exitCount box exit 0 x ω = if x ∈ exit then 1 else 0 := by
  rw [exitCount, Finset.sum_range_one, card_testedGeneration_exitAt_zero]

/-- The exit-count recursion along the root litter (copied from the binary `exitCount_succ`). -/
theorem exitCount_succ (box exit : Set ℝ) (n : ℕ) (x : ℝ) (ω : ReproductionField) :
    exitCount box exit (n + 1) x ω =
      (if x ∈ exit then 1 else 0) +
        if x ∈ box then ∑ j ∈ Finset.range (ω []).1,
          exitCount box exit n (x + (ω []).2 j) (subfield ω (j + 1)) else 0 := by
  unfold exitCount
  rw [Finset.sum_range_succ', card_testedGeneration_exitAt_zero, add_comm]
  simp_rw [card_testedGeneration_succ, exitAt_cons, Nat.add_sub_cancel]
  by_cases hb : x ∈ box
  · simp only [hb, true_and, ite_true]
    rw [Finset.sum_comm]
  · simp [hb, testedGeneration]

/-- The exit-count recursion for a root litter of size `d`, as a sum over `Fin d`. -/
theorem exitCount_succ_of_count {box exit : Set ℝ} {n : ℕ} {x : ℝ} {ω : ReproductionField}
    {d : ℕ} (hω : (ω []).1 = d) :
    exitCount box exit (n + 1) x ω = (if x ∈ exit then 1 else 0) + if x ∈ box then
      ∑ i : Fin d, exitCount box exit n (x + (ω []).2 i.val) (subfield ω (i.val + 1))
      else 0 := by
  rw [exitCount_succ, hω, Fin.sum_univ_eq_sum_range
    (fun j => exitCount box exit n (x + (ω []).2 j) (subfield ω (j + 1)))]

/-- The truncated exit counts increase to the total exit count (copied from the binary
`iSup_exitCount`). -/
theorem iSup_exitCount (box exit : Set ℝ) (x : ℝ) (ω : ReproductionField) :
    (⨆ n, exitCount box exit n x ω) =
      ∑' n, ((testedGeneration ω (ExitAt box exit x ω) n).card : ℝ≥0∞) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm (iSup_le fun n => le_iSup
    (fun m => ∑ k ∈ Finset.range m,
      ((testedGeneration ω (ExitAt box exit x ω) k).card : ℝ≥0∞)) (n + 1)) ?_
  refine iSup_le fun n => ?_
  cases n with
  | zero => simp
  | succ n => exact le_iSup (fun n => exitCount box exit n x ω) n

/-- The truncated exit counts are monotone in the depth. -/
theorem exitCount_mono (box exit : Set ℝ) (x : ℝ) (ω : ReproductionField) :
    Monotone fun n => exitCount box exit n x ω := by
  intro n m hnm
  unfold exitCount
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hnm))

/-! ## Measurability, jointly in the start -/

/-- Positions are jointly measurable in the start and the field (copied from the binary
`measurable_position_joint`). -/
theorem measurable_position_joint (u : Address) :
    Measurable (fun p : ℝ × ReproductionField => position p.1 p.2 u) := by
  induction u with
  | nil => exact measurable_fst
  | cons j u ih =>
    have hd : Measurable (fun p : ℝ × ReproductionField => (p.2 []).2 (j - 1)) :=
      (measurable_pi_apply (j - 1)).comp
        (measurable_snd.comp ((measurable_pi_apply []).comp measurable_snd))
    have hp : Measurable (fun p : ℝ × ReproductionField =>
        (p.1 + (p.2 []).2 (j - 1), subfield p.2 j)) :=
      (measurable_fst.add hd).prodMk ((measurable_subfield j).comp measurable_snd)
    simpa only [position_cons, Function.comp_def] using ih.comp hp

/-- The exit predicate is jointly measurable for measurable box and exit sets. -/
theorem measurableSet_exitAt {box exit : Set ℝ} (hbox : MeasurableSet box)
    (hexit : MeasurableSet exit) (u : Address) :
    MeasurableSet {p : ℝ × ReproductionField | ExitAt box exit p.1 p.2 u} := by
  have hset : {p : ℝ × ReproductionField | ExitAt box exit p.1 p.2 u} =
      (⋂ k : Fin u.length,
        (fun p : ℝ × ReproductionField => position p.1 p.2 (u.take k.val)) ⁻¹' box) ∩
        (fun p : ℝ × ReproductionField => position p.1 p.2 u) ⁻¹' exit := by
    ext p
    simp only [ExitAt, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun h => ⟨fun k => h.1 k k.isLt, h.2⟩, fun h => ⟨fun k hk => h.1 ⟨k, hk⟩, h.2⟩⟩
  rw [hset]
  exact (MeasurableSet.iInter fun k => hbox.preimage (measurable_position_joint _)).inter
    (hexit.preimage (measurable_position_joint u))

/-- Tested generations with a jointly measurable test are measurable (copied from the binary
`measurable_filteredGeneration`). -/
theorem measurable_testedGeneration (T : ℝ × ReproductionField → Address → Prop)
    (hT : ∀ u, MeasurableSet {p | T p u}) (n : ℕ) :
    Measurable (fun p : ℝ × ReproductionField => testedGeneration p.2 (T p) n) := by
  apply measurable_finset_iff.mpr
  intro u
  apply measurableSet_setOfPred.mp
  have hgen : MeasurableSet {p : ℝ × ReproductionField |
      u ∈ generation (tree p.2) n} :=
    (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
      ((measurable_generation n).comp (measurable_tree.comp measurable_snd))
  simpa only [testedGeneration, Set.ofPred_mem_eq, Finset.mem_filter, Set.ofPred_and] using
    hgen.inter (hT u)

/-- The truncated exit counts are jointly measurable. -/
theorem measurable_exitCount {box exit : Set ℝ} (hbox : MeasurableSet box)
    (hexit : MeasurableSet exit) (n : ℕ) :
    Measurable (fun p : ℝ × ReproductionField => exitCount box exit n p.1 p.2) := by
  unfold exitCount
  apply Finset.measurable_fun_sum
  intro k _
  exact (measurable_of_countable fun s : Finset Address => (s.card : ℝ≥0∞)).comp
    (measurable_testedGeneration (fun p u => ExitAt box exit p.1 p.2 u)
      (measurableSet_exitAt hbox hexit) k)

/-! ## The first-moment recursion -/

/-- Monotone convergence for the exit counts (copied from the binary
`lintegral_tsum_exit_le`). -/
theorem lintegral_tsum_exit_le {μ : Measure ReproductionField} (box exit : Set ℝ) (x : ℝ)
    {b : ℝ≥0∞} (hm : ∀ n, Measurable (exitCount box exit n x))
    (hb : ∀ n, (∫⁻ ω, exitCount box exit n x ω ∂μ) ≤ b) :
    (∫⁻ ω, ∑' n, ((testedGeneration ω (ExitAt box exit x ω) n).card : ℝ≥0∞) ∂μ) ≤ b := by
  simp_rw [← iSup_exitCount]
  rw [lintegral_iSup hm (fun _ _ hnm ω => exitCount_mono box exit x ω hnm)]
  exact iSup_le hb

/-- Integrating a sum over the root children of a jointly measurable functional of the
displaced subfields (copied from the binary `lintegral_children_sum`). -/
theorem lintegral_children_sum {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {C : ℝ → ReproductionField → ℝ≥0∞}
    (hm : Measurable (fun p : ℝ × ReproductionField => C p.1 p.2)) (x : ℝ) :
    (∫⁻ ω, ∑ i : Fin d, C (x + (ω []).2 i.val) (subfield ω (i.val + 1)) ∂fieldLaw R) =
      ∫⁻ r, ∑ i : Fin d, (∫⁻ ω, C (x + r.2 i.val) ω ∂fieldLaw R) ∂R := by
  let F (p : Reproduction × (Fin d → ReproductionField)) :=
    ∑ i : Fin d, C (x + p.1.2 i.val) (p.2 i)
  have hF : Measurable F := by
    apply Finset.measurable_fun_sum
    intro i _
    have hi : Measurable (fun p : Reproduction × (Fin d → ReproductionField) =>
        (x + p.1.2 i.val, p.2 i)) := by fun_prop
    exact hm.comp hi
  calc
    _ = ∫⁻ r, ∫⁻ f, F (r, f) ∂(Measure.pi fun _ : Fin d => fieldLaw R) ∂R :=
      lintegral_splitField hR hF
    _ = _ := by
      apply lintegral_congr
      intro r
      let g := fun i : Fin d => C (x + r.2 i.val)
      have hg (i : Fin d) : Measurable (g i) := hm.comp
        (measurable_const.prodMk measurable_id)
      change (∫⁻ f, ∑ i : Fin d, g i (f i) ∂(Measure.pi fun _ : Fin d => fieldLaw R)) = _
      have hg' (i : Fin d) : Measurable (fun f : Fin d → ReproductionField => g i (f i)) :=
        (hg i).comp (measurable_pi_apply i)
      rw [lintegral_finsetSum _ (fun i _ => hg' i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [← lintegral_map (hg i) (measurable_pi_apply i),
        (measurePreserving_eval (fun _ : Fin d => fieldLaw R) i).map_eq]

/-- A supersolution of the one-step intensity operator bounds the expected truncated exit counts
(copied from the binary `lintegral_exitCount_unmarked_le`). -/
theorem lintegral_exitCount_le {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d)
    {box exit : Set ℝ} (hdisj : Disjoint box exit)
    (hm : ∀ n, Measurable (fun p : ℝ × ReproductionField => exitCount box exit n p.1 p.2))
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) (hterm : ∀ x ∈ exit, 1 ≤ F x)
    (hstep : ∀ x ∈ box, (∫⁻ u, F (x + u) ∂intensity R) ≤ F x) (n : ℕ) (x : ℝ) :
    (∫⁻ ω, exitCount box exit n x ω ∂fieldLaw R) ≤ F x := by
  have hbase (x : ℝ) : (if x ∈ exit then 1 else 0) ≤ F x := by
    by_cases hx : x ∈ exit
    · simpa [hx] using hterm x hx
    · simp [hx]
  induction n generalizing x with
  | zero => simpa only [exitCount_zero, lintegral_const, measure_univ, mul_one] using hbase x
  | succ n ih =>
    by_cases hx : x ∈ box
    · have hnx : x ∉ exit := disjoint_left.mp hdisj hx
      have hC : (fun ω => exitCount box exit (n + 1) x ω) =ᵐ[fieldLaw R] fun ω =>
          ∑ i : Fin d, exitCount box exit n (x + (ω []).2 i.val) (subfield ω (i.val + 1)) := by
        filter_upwards [ae_forall_count_eq R d hR] with ω hω
        simp [exitCount_succ_of_count (hω []), hx, hnx]
      rw [lintegral_congr_ae hC, lintegral_children_sum hR (hm n) x]
      refine (lintegral_mono fun r => Finset.sum_le_sum fun i _ => ih (x + r.2 i.val)).trans ?_
      have hFx : Measurable (fun u => F (x + u)) := hF.comp
        (measurable_const.add measurable_id)
      rw [lintegral_root_sum hR hFx]
      exact hstep x hx
    · have hC : (fun ω => exitCount box exit (n + 1) x ω) =ᵐ[fieldLaw R]
          fun _ => if x ∈ exit then 1 else 0 := by
        filter_upwards [ae_forall_count_eq R d hR] with ω hω
        simp [exitCount_succ_of_count (hω []), hx]
      rw [lintegral_congr_ae hC, lintegral_const, measure_univ, mul_one]
      exact hbase x

/-! ## The second-moment recursion -/

/-- Monotone convergence for the squared exit counts (copied from the binary
`lintegral_tsum_exit_sq_le`). -/
theorem lintegral_tsum_exit_sq_le {μ : Measure ReproductionField} (box exit : Set ℝ) (x : ℝ)
    {b : ℝ≥0∞} (hm : ∀ n, Measurable (exitCount box exit n x))
    (hb : ∀ n, (∫⁻ ω, exitCount box exit n x ω ^ 2 ∂μ) ≤ b) :
    (∫⁻ ω, (∑' n, ((testedGeneration ω (ExitAt box exit x ω) n).card : ℝ≥0∞)) ^ 2 ∂μ) ≤
      b := by
  have he (ω : ReproductionField) :
      (⨆ n, exitCount box exit n x ω) ^ 2 = ⨆ n, exitCount box exit n x ω ^ 2 := by
    let f := fun n => exitCount box exit n x ω
    have hmono : Monotone f := exitCount_mono box exit x ω
    change (⨆ n, f n) ^ 2 = ⨆ n, f n ^ 2
    simp only [pow_two, ENNReal.iSup_mul, ENNReal.mul_iSup]
    refine le_antisymm (iSup_le fun n => iSup_le fun m => ?_)
      (iSup_le fun n => (le_iSup (fun m => f m * f n) n).trans
        (le_iSup (fun k => ⨆ m, f m * f k) n))
    exact (mul_le_mul' (hmono (le_max_right n m)) (hmono (le_max_left n m))).trans
      (le_iSup (fun k => f k * f k) (max n m))
  simp_rw [← iSup_exitCount, he]
  rw [lintegral_iSup (fun n => (hm n).pow_const 2)
    (fun _ _ hnm ω => pow_le_pow_left' (exitCount_mono box exit x ω hnm) 2)]
  exact iSup_le hb

/-- The square of a sum over the root children, integrated: the diagonal terms are controlled
by the second moments of the children and the cross terms, over ordered pairs of distinct
children, by products of first moments (a d-ary version of the binary
`lintegral_two_children_sq_le`). -/
theorem lintegral_children_sq_le {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {C : ℝ → ReproductionField → ℝ≥0∞}
    (hm : Measurable (fun p : ℝ × ReproductionField => C p.1 p.2))
    {F G : ℝ → ℝ≥0∞} (hG : Measurable G)
    (hmean : ∀ z, (∫⁻ ω, C z ω ∂fieldLaw R) ≤ F z)
    (ih : ∀ z, (∫⁻ ω, C z ω ^ 2 ∂fieldLaw R) ≤ G z) (x : ℝ) :
    (∫⁻ ω, (∑ i : Fin d, C (x + (ω []).2 i.val) (subfield ω (i.val + 1))) ^ 2 ∂fieldLaw R) ≤
      (∫⁻ u, G (x + u) ∂intensity R) +
        ∫⁻ r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          F (x + r.2 i.val) * F (x + r.2 j.val) ∂R := by
  let c (i : Fin d) (p : Reproduction × (Fin d → ReproductionField)) :=
    C (x + p.1.2 i.val) (p.2 i)
  have hc (i : Fin d) : Measurable (c i) := hm.comp
    (show Measurable (fun p : Reproduction × (Fin d → ReproductionField) =>
      (x + p.1.2 i.val, p.2 i)) by fun_prop)
  rw [lintegral_splitField hR (F := fun p => (∑ i, c i p) ^ 2)
    ((Finset.measurable_fun_sum _ fun i _ => hc i).pow_const 2)]
  have hinner (r : Reproduction) :
      (∫⁻ f, (∑ i, c i (r, f)) ^ 2 ∂(Measure.pi fun _ : Fin d => fieldLaw R)) ≤
        ∑ i : Fin d, G (x + r.2 i.val) +
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, F (x + r.2 i.val) * F (x + r.2 j.val) := by
    let g (i : Fin d) := C (x + r.2 i.val)
    have hg (i : Fin d) : Measurable (g i) := hm.comp (measurable_const.prodMk measurable_id)
    have hgi (i : Fin d) : Measurable (fun f : Fin d → ReproductionField => g i (f i)) :=
      (hg i).comp (measurable_pi_apply i)
    have hgij (i j : Fin d) : Measurable (fun f : Fin d → ReproductionField =>
        g i (f i) * g j (f j)) := (hgi i).mul (hgi j)
    change (∫⁻ f, (∑ i, g i (f i)) ^ 2 ∂(Measure.pi fun _ : Fin d => fieldLaw R)) ≤ _
    have hexp (f : Fin d → ReproductionField) : (∑ i, g i (f i)) ^ 2 =
        ∑ i, g i (f i) ^ 2 + ∑ i, ∑ j ∈ Finset.univ.erase i, g i (f i) * g j (f j) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
    simp_rw [hexp]
    rw [lintegral_add_left (Finset.measurable_fun_sum _ fun i _ => (hgi i).pow_const 2)]
    refine add_le_add ?_ ?_
    · rw [lintegral_finsetSum _ (fun i _ => (hgi i).pow_const 2)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← lintegral_map ((hg i).pow_const 2) (measurable_pi_apply i),
        (measurePreserving_eval (fun _ : Fin d => fieldLaw R) i).map_eq]
      exact ih _
    · rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_fun_sum _ fun j _ => hgij i j)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [lintegral_finsetSum _ (fun j _ => hgij i j)]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [lintegral_pi_pair (fieldLaw R) (Finset.ne_of_mem_erase hj).symm (hg i) (hg j)]
      exact mul_le_mul' (hmean _) (hmean _)
  refine (lintegral_mono hinner).trans ?_
  have hGs : Measurable (fun r : Reproduction => ∑ i : Fin d, G (x + r.2 i.val)) :=
    Finset.measurable_fun_sum _ fun i _ => hG.comp (by fun_prop)
  have hGx : Measurable (fun u => G (x + u)) := hG.comp (measurable_const.add measurable_id)
  rw [lintegral_add_left hGs, lintegral_root_sum hR hGx]

/-- A supersolution absorbing the cross terms bounds the second moments of the truncated exit
counts (a d-ary version of the binary `lintegral_exitCount_sq_le`). -/
theorem lintegral_exitCount_sq_le {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d)
    {box exit : Set ℝ} (hdisj : Disjoint box exit)
    (hm : ∀ n, Measurable (fun p : ℝ × ReproductionField => exitCount box exit n p.1 p.2))
    {F G : ℝ → ℝ≥0∞} (hG : Measurable G)
    (hmean : ∀ n z, (∫⁻ ω, exitCount box exit n z ω ∂fieldLaw R) ≤ F z)
    (hterm : ∀ x ∈ exit, 1 ≤ G x)
    (hstep : ∀ x ∈ box, (∫⁻ u, G (x + u) ∂intensity R) +
      (∫⁻ r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        F (x + r.2 i.val) * F (x + r.2 j.val) ∂R) ≤ G x)
    (n : ℕ) (x : ℝ) :
    (∫⁻ ω, exitCount box exit n x ω ^ 2 ∂fieldLaw R) ≤ G x := by
  have hbase (z : ℝ) : ((if z ∈ exit then 1 else 0) : ℝ≥0∞) ^ 2 ≤ G z := by
    by_cases hz : z ∈ exit
    · simpa [hz] using hterm z hz
    · simp [hz]
  induction n generalizing x with
  | zero => simpa only [exitCount_zero, lintegral_const, measure_univ, mul_one] using hbase x
  | succ n ih =>
    by_cases hx : x ∈ box
    · have hnx : x ∉ exit := disjoint_left.mp hdisj hx
      have hC : (fun ω => exitCount box exit (n + 1) x ω ^ 2) =ᵐ[fieldLaw R] fun ω =>
          (∑ i : Fin d, exitCount box exit n (x + (ω []).2 i.val)
            (subfield ω (i.val + 1))) ^ 2 := by
        filter_upwards [ae_forall_count_eq R d hR] with ω hω
        simp [exitCount_succ_of_count (hω []), hx, hnx]
      rw [lintegral_congr_ae hC]
      exact (lintegral_children_sq_le hR (hm n) hG (hmean n) ih x).trans (hstep x hx)
    · have hC : (fun ω => exitCount box exit (n + 1) x ω ^ 2) =ᵐ[fieldLaw R]
          fun _ => ((if x ∈ exit then 1 else 0) : ℝ≥0∞) ^ 2 := by
        filter_upwards [ae_forall_count_eq R d hR] with ω hω
        simp [exitCount_succ_of_count (hω []), hx]
      rw [lintegral_congr_ae hC, lintegral_const, measure_univ, mul_one]
      exact hbase x

end BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
