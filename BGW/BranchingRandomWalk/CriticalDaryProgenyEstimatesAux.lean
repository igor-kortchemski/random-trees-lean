/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments

/-!
# Root decompositions and extinction for deterministic critical litters

These are implementation helpers for the critical deterministic d-ary progeny estimates. From a
nonnegative start, the total surviving progeny is the root plus the surviving progenies of the
root's children, and the first strict lower exits are the sum of those of the children, for an
arbitrary root litter. For a field whose litters all have size `d ≥ 1` and whose surviving
progeny is finite, this gives the count identity `L = 1 + (d - 1) Z` of the proof of Lemma 2 in
[AidekonHuZindy2013]. The extinction argument of [Kortchemski2013], proof of Proposition 3, is
stated for every reproduction law with unit exponential intensity at a nonnegative tilt whose
tilted walk enters the negative half-line almost surely. The binary versions are private helpers
of `BGW.BranchingRandomWalk.CriticalProgenyMoments` and its auxiliary modules; the arguments
below generalize them from two children to an arbitrary litter.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

open BGW.LocallyFinite

/-! ## Root decompositions for an arbitrary litter -/

/-- A cons address lies in generation `n + 1` exactly when its first letter is an existing child
and its tail lies in generation `n` of that child's subfield. -/
theorem cons_mem_generation_iff (ω : ReproductionField) (j : ℕ) (u : Address) (n : ℕ) :
    j :: u ∈ generation (tree ω) (n + 1) ↔
      (1 ≤ j ∧ j ≤ (ω []).1) ∧ u ∈ generation (tree (subfield ω j)) n := by
  rw [mem_generation, mem_generation]
  constructor
  · rintro ⟨⟨hj1, hjdeg, hpresent⟩, hlen⟩
    have hchild : child (tree ω) j = tree (subfield ω j) :=
      child_tree_eq ω ⟨hj1, by simpa only [degree_tree] using hjdeg⟩
    refine ⟨⟨hj1, by simpa only [degree_tree] using hjdeg⟩, ?_, by simpa using hlen⟩
    rwa [← hchild]
  · rintro ⟨⟨hj1, hjdeg⟩, hpresent, hlen⟩
    have hchild : child (tree ω) j = tree (subfield ω j) :=
      child_tree_eq ω ⟨hj1, by simpa only [degree_tree] using hjdeg⟩
    refine ⟨⟨hj1, by simpa only [degree_tree] using hjdeg, ?_⟩, by simpa using hlen⟩
    rwa [hchild]

/-- Survival along a cons address is nonnegativity of the start together with survival in the
child's subfield from the displaced start. -/
theorem survivesAt_cons_iff (x : ℝ) (ω : ReproductionField) (j : ℕ) (u : Address) :
    SurvivesAt x ω (j :: u) ↔ 0 ≤ x ∧
      SurvivesAt (x + (ω []).2 (j - 1)) (subfield ω j) u := by
  constructor
  · intro h
    have hx := h ⟨0, by simp⟩
    refine ⟨by simpa using hx, fun k => ?_⟩
    have hk := h ⟨k.val + 1, by simp only [List.length_cons]; omega⟩
    simpa only [List.take_succ_cons, position_cons] using hk
  · rintro ⟨hx, hs⟩ k
    refine Fin.cases ?_ (fun k => ?_) k
    · simpa using hx
    · simpa only [Fin.val_succ, List.take_succ_cons, position_cons] using hs k

/-- The predicate counted by `firstNegativeProgeny`: a strictly negative position whose strict
ancestors, the root included, are all nonnegative. -/
def FirstNegativeAt (x : ℝ) (ω : ReproductionField) (u : Address) : Prop :=
  (∀ k < u.length, 0 ≤ position x ω (u.take k)) ∧ position x ω u < 0

/-- A cons address is a first strict lower exit exactly when the start is nonnegative and its
tail is a first strict lower exit of the child's subfield from the displaced start. -/
theorem firstNegativeAt_cons_iff (x : ℝ) (ω : ReproductionField) (j : ℕ) (u : Address) :
    FirstNegativeAt x ω (j :: u) ↔ 0 ≤ x ∧
      FirstNegativeAt (x + (ω []).2 (j - 1)) (subfield ω j) u := by
  constructor
  · rintro ⟨hanc, hneg⟩
    have hx := hanc 0 (by simp)
    refine ⟨by simpa using hx, ?_, ?_⟩
    · intro k hk
      have h := hanc (k + 1) (by simp only [List.length_cons]; omega)
      simpa only [List.take_succ_cons, position_cons] using h
    · simpa only [position_cons] using hneg
  · rintro ⟨hx, hanc, hneg⟩
    refine ⟨?_, ?_⟩
    · intro k hk
      cases k with
      | zero => simpa using hx
      | succ k =>
        have h := hanc k (by simp only [List.length_cons] at hk; omega)
        simpa only [List.take_succ_cons, position_cons] using h
    · simpa only [position_cons] using hneg

open scoped Classical in
/-- The first strict lower exits in generation `n`. -/
def firstNegativeGeneration (x : ℝ) (ω : ReproductionField) (n : ℕ) : Finset Address :=
  (generation (tree ω) n).filter (fun u => FirstNegativeAt x ω u)

/-- Membership in `firstNegativeGeneration` is generation membership plus the first-exit
predicate. -/
theorem mem_firstNegativeGeneration (x : ℝ) (ω : ReproductionField) (n : ℕ) (u : Address) :
    u ∈ firstNegativeGeneration x ω n ↔
      u ∈ generation (tree ω) n ∧ FirstNegativeAt x ω u := by
  classical
  unfold firstNegativeGeneration
  rw [Finset.mem_filter]

/-- The first strict lower exits are the sum over generations of `firstNegativeGeneration`. -/
theorem firstNegativeProgeny_eq_tsum (x : ℝ) (ω : ReproductionField) :
    firstNegativeProgeny x ω =
      ∑' n : ℕ, ((firstNegativeGeneration x ω n).card : ℝ≥0∞) := by
  unfold firstNegativeProgeny
  apply tsum_congr
  intro n
  apply congrArg (fun s : Finset Address => (s.card : ℝ≥0∞))
  ext u
  rw [mem_firstNegativeGeneration, Finset.mem_filter]
  rfl

/-- A filtered generation `n + 1` whose predicate splits along the first letter is the union
over the root litter of the images of the corresponding filtered child generations. -/
theorem eq_biUnion_image_cons (ω : ReproductionField) (n : ℕ) (S : Finset Address)
    (C : ℕ → Finset Address) (P : Address → Prop) (Q : ℕ → Address → Prop)
    (hS : ∀ u, u ∈ S ↔ u ∈ generation (tree ω) (n + 1) ∧ P u)
    (hC : ∀ j u, u ∈ C j ↔ u ∈ generation (tree (subfield ω (j + 1))) n ∧ Q j u)
    (hPQ : ∀ j u, P ((j + 1) :: u) ↔ Q j u) :
    S = (Finset.range (ω []).1).biUnion fun j => (C j).image (List.cons (j + 1)) := by
  ext w
  rw [hS]
  cases w with
  | nil =>
    constructor
    · rintro ⟨hg, -⟩
      have hlen := ((mem_generation (tree ω) (n + 1) []).mp hg).2
      simp at hlen
    · intro h
      obtain ⟨j, -, himage⟩ := Finset.mem_biUnion.mp h
      obtain ⟨v, -, hv⟩ := Finset.mem_image.mp himage
      simp at hv
  | cons j v =>
    rw [cons_mem_generation_iff]
    constructor
    · rintro ⟨⟨⟨hj1, hjd⟩, hg⟩, hp⟩
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
      exact Finset.mem_image.mpr ⟨v, (hC k v).mpr ⟨hg, (hPQ k v).mp hp⟩, rfl⟩
    · intro h
      obtain ⟨k, hk, himage⟩ := Finset.mem_biUnion.mp h
      obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp himage
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      obtain ⟨hg, hq⟩ := (hC k v').mp hv'
      have hk' := Finset.mem_range.mp hk
      exact ⟨⟨⟨by omega, by omega⟩, hg⟩, (hPQ k v').mpr hq⟩

/-- Images of finite address sets under distinct cons maps are disjoint, so their union has the
sum of their cardinalities. -/
theorem card_biUnion_image_cons (k : ℕ) (s : ℕ → Finset Address) :
    ((Finset.range k).biUnion fun j => (s j).image (List.cons (j + 1))).card =
      ∑ j ∈ Finset.range k, (s j).card := by
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    exact Finset.card_image_of_injective _ (fun a b h => (List.cons.inj h).2)
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨w, _, he⟩ := Finset.mem_image.mp hv
    exact hij (by simpa using (List.cons.inj he).1.symm)

/-- A generation-indexed count whose later generations split along a litter of size `k` is its
generation-zero term plus the sum of the child counts. -/
theorem tsum_card_eq_add_sum (S : ℕ → Finset Address) (C : ℕ → ℕ → Finset Address) (k : ℕ)
    (hS : ∀ n, S (n + 1) =
      (Finset.range k).biUnion fun j => (C j n).image (List.cons (j + 1))) :
    ∑' n, ((S n).card : ℝ≥0∞) =
      (S 0).card + ∑ j ∈ Finset.range k, ∑' n, ((C j n).card : ℝ≥0∞) := by
  let f : ℕ → ℝ≥0∞ := fun n => ((S n).card : ℝ≥0∞)
  calc
    ∑' n, ((S n).card : ℝ≥0∞) = f 0 + ∑' n : ℕ, f (n + 1) := by
      have h := (ENNReal.summable.sum_add_tsum_nat_add' (f := f) (k := 1)).symm
      simpa only [Finset.sum_range_one] using h
    _ = (S 0).card + ∑' n : ℕ, ∑ j ∈ Finset.range k, ((C j n).card : ℝ≥0∞) := by
      congr 1
      apply tsum_congr
      intro n
      simp only [f]
      rw [hS n, card_biUnion_image_cons, Nat.cast_sum]
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]

/-- From a nonnegative start, the surviving generation `n + 1` splits along the root litter. -/
theorem survivingGeneration_succ {x : ℝ} (hx : 0 ≤ x) (ω : ReproductionField) (n : ℕ) :
    survivingGeneration x ω (n + 1) = (Finset.range (ω []).1).biUnion fun j =>
      (survivingGeneration (x + (ω []).2 j) (subfield ω (j + 1)) n).image
        (List.cons (j + 1)) :=
  eq_biUnion_image_cons ω n _ _ (SurvivesAt x ω)
    (fun j => SurvivesAt (x + (ω []).2 j) (subfield ω (j + 1)))
    (fun u => mem_survivingGeneration x ω (n + 1) u)
    (fun j u => mem_survivingGeneration _ _ n u)
    (fun j u => by rw [survivesAt_cons_iff]; simp [hx])

/-- From a nonnegative start, the first-exit generation `n + 1` splits along the root litter. -/
theorem firstNegativeGeneration_succ {x : ℝ} (hx : 0 ≤ x) (ω : ReproductionField) (n : ℕ) :
    firstNegativeGeneration x ω (n + 1) = (Finset.range (ω []).1).biUnion fun j =>
      (firstNegativeGeneration (x + (ω []).2 j) (subfield ω (j + 1)) n).image
        (List.cons (j + 1)) :=
  eq_biUnion_image_cons ω n _ _ (FirstNegativeAt x ω)
    (fun j => FirstNegativeAt (x + (ω []).2 j) (subfield ω (j + 1)))
    (fun u => mem_firstNegativeGeneration x ω (n + 1) u)
    (fun j u => mem_firstNegativeGeneration _ _ n u)
    (fun j u => by rw [firstNegativeAt_cons_iff]; simp [hx])

/-- From a nonnegative start, total surviving progeny is the root plus the surviving progenies of
the root's children from their displaced starts, for an arbitrary root litter. -/
theorem totalSurvivingProgeny_eq_one_add_sum {x : ℝ} (hx : 0 ≤ x) (ω : ReproductionField) :
    totalSurvivingProgeny x ω = 1 + ∑ j ∈ Finset.range (ω []).1,
      totalSurvivingProgeny (x + (ω []).2 j) (subfield ω (j + 1)) := by
  unfold totalSurvivingProgeny
  rw [tsum_card_eq_add_sum (survivingGeneration x ω)
    (fun j => survivingGeneration (x + (ω []).2 j) (subfield ω (j + 1))) (ω []).1
    (survivingGeneration_succ hx ω)]
  simp [survivingGeneration_zero, hx]

/-- From a nonnegative start, the first strict lower exits are the sum of those of the root's
children from their displaced starts, for an arbitrary root litter. -/
theorem firstNegativeProgeny_eq_sum {x : ℝ} (hx : 0 ≤ x) (ω : ReproductionField) :
    firstNegativeProgeny x ω = ∑ j ∈ Finset.range (ω []).1,
      firstNegativeProgeny (x + (ω []).2 j) (subfield ω (j + 1)) := by
  simp only [firstNegativeProgeny_eq_tsum]
  rw [tsum_card_eq_add_sum (firstNegativeGeneration x ω)
    (fun j => firstNegativeGeneration (x + (ω []).2 j) (subfield ω (j + 1))) (ω []).1
    (firstNegativeGeneration_succ hx ω)]
  have hgen : firstNegativeGeneration x ω 0 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hg, -, hneg⟩ := (mem_firstNegativeGeneration x ω 0 u).mp hu
    have hu0 : u = [] := by simpa [generation] using hg
    subst u
    exact (not_lt_of_ge hx) (by simpa using hneg)
  simp [hgen]

/-! ## The deterministic count identity -/

/-- For a field whose litters all have size `d ≥ 1` and whose total surviving progeny is at most
`n`, the first strict lower exits number one plus `d - 1` times the total surviving progeny. -/
theorem firstNegativeProgeny_eq_of_le {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∀ (x : ℝ) (ω : ReproductionField), (∀ u, (ω u).1 = d) →
      totalSurvivingProgeny x ω ≤ n →
        firstNegativeProgeny x ω = 1 + ((d : ℝ≥0∞) - 1) * totalSurvivingProgeny x ω := by
  induction n with
  | zero =>
    intro x ω _ hZ
    by_cases hx : 0 ≤ x
    · rw [totalSurvivingProgeny_eq_one_add_sum hx] at hZ
      simp at hZ
    · have hxneg : x < 0 := lt_of_not_ge hx
      rw [firstNegativeProgeny_eq_one_of_neg hxneg, totalSurvivingProgeny_eq_zero_of_neg hxneg,
        mul_zero, add_zero]
  | succ n ih =>
    intro x ω hdeg hZ
    by_cases hx : 0 ≤ x
    · have hZeq := totalSurvivingProgeny_eq_one_add_sum hx ω
      rw [hdeg []] at hZeq
      have hS : ∑ j ∈ Finset.range d,
          totalSurvivingProgeny (x + (ω []).2 j) (subfield ω (j + 1)) ≤ n := by
        rw [hZeq, Nat.cast_succ, add_comm (n : ℝ≥0∞) 1] at hZ
        exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hZ
      have hchild : ∀ j ∈ Finset.range d,
          firstNegativeProgeny (x + (ω []).2 j) (subfield ω (j + 1)) =
            1 + ((d : ℝ≥0∞) - 1) *
              totalSurvivingProgeny (x + (ω []).2 j) (subfield ω (j + 1)) :=
        fun j hj => ih _ _ (fun u => hdeg ((j + 1) :: u))
          ((Finset.single_le_sum (f := fun i =>
            totalSurvivingProgeny (x + (ω []).2 i) (subfield ω (i + 1)))
            (fun _ _ => zero_le) hj).trans hS)
      have hc : 1 + ((d : ℝ≥0∞) - 1) = d := add_tsub_cancel_of_le (by exact_mod_cast hd)
      rw [firstNegativeProgeny_eq_sum hx, hdeg [], Finset.sum_congr rfl hchild, hZeq]
      generalize ((d : ℝ≥0∞) - 1) = c at hc ⊢
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, ← hc]
      ring
    · have hxneg : x < 0 := lt_of_not_ge hx
      rw [firstNegativeProgeny_eq_one_of_neg hxneg, totalSurvivingProgeny_eq_zero_of_neg hxneg,
        mul_zero, add_zero]

/-- The count identity `L = 1 + (d - 1) Z` of [AidekonHuZindy2013], proof of Lemma 2, for a field
whose litters all have size `d ≥ 1` and whose total surviving progeny is finite: the survivors
are the internal vertices and the first strict lower exits the leaves of a finite full d-ary
tree. A negative start gives `1 = 1 + (d - 1) 0`. -/
theorem firstNegativeProgeny_eq_one_add_mul {d : ℕ} (hd : 1 ≤ d) {x : ℝ}
    {ω : ReproductionField} (hdeg : ∀ u, (ω u).1 = d)
    (hfin : totalSurvivingProgeny x ω ≠ ⊤) :
    firstNegativeProgeny x ω = 1 + ((d : ℝ≥0∞) - 1) * totalSurvivingProgeny x ω := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hfin
  exact firstNegativeProgeny_eq_of_le hd n x ω hdeg hn.le

/-! ## Deterministic litters under a field law -/

/-- The offspring count of a shared-shift reproduction has the prescribed count law. -/
theorem sharedShiftLaw_map_fst (μ : Measure ℕ) (η ξ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (sharedShiftLaw μ η ξ).map Prod.fst = μ := by
  let T : ((ℕ × ℝ) × (ℕ → ℝ)) → Reproduction :=
    fun p => (p.1.1, fun i => p.1.2 - p.2 i)
  have hT : Measurable T := by fun_prop
  change (Measure.map T ((μ.prod η).prod (Measure.infinitePi fun _ : ℕ => ξ))).map
    Prod.fst = _
  rw [Measure.map_map measurable_fst hT]
  change Measure.map (Prod.fst ∘ Prod.fst)
    ((μ.prod η).prod (Measure.infinitePi fun _ : ℕ => ξ)) = _
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

/-- Under the field law of a reproduction law with deterministic litter size `d`, every litter
has size `d` almost surely. -/
theorem ae_forall_count_eq (R : Measure Reproduction) [IsProbabilityMeasure R] (d : ℕ)
    (hR : R.map Prod.fst = Measure.dirac d) :
    ∀ᵐ ω ∂fieldLaw R, ∀ u, (ω u).1 = d := by
  rw [ae_all_iff]
  intro u
  have hu : (fieldLaw R).map (fun ω => ω u) = R := Measure.infinitePi_map_eval _ u
  have hmap : (fieldLaw R).map (fun ω => (ω u).1) = Measure.dirac d := by
    rw [show (fun ω : ReproductionField => (ω u).1) = Prod.fst ∘ (fun ω => ω u) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply u), hu, hR]
  have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have hs : MeasurableSet {k : ℕ | k = d} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs, hmap, ae_dirac_iff hs]

/-! ## Extinction after an exponential change of measure -/

/-- The many-to-one path intensity after the exponential change of measure at a tilt with unit
exponential intensity. -/
theorem lintegral_pathIntensity_tilt (R : Measure Reproduction) [IsProbabilityMeasure R]
    (t : ℝ) (ht : exponentialIntensity R t = 1) [IsProbabilityMeasure (tiltedStepLaw R t)]
    (n : ℕ) {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y ∂pathIntensity R n) =
      ∫⁻ y, ENNReal.ofReal (Real.exp (-t * ∑ i, y i)) * F y
        ∂Measure.pi (fun _ : Fin n => tiltedStepLaw R t) := by
  let ν := tiltedStepLaw R t
  have hstep {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
      (∫⁻ y, f y ∂intensity R) = ∫⁻ y, ENNReal.ofReal (Real.exp (-t * y)) * f y ∂ν := by
    rw [show ν = weightedIntensity R t from
      tiltedStepLaw_of_exponentialIntensity_eq_one R ht, weightedIntensity,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    apply lintegral_congr
    intro y
    simp only [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  change _ = ∫⁻ y, ENNReal.ofReal (Real.exp (-t * ∑ i, y i)) * F y
    ∂Measure.pi (fun _ : Fin n => ν)
  induction n with
  | zero =>
    rw [pathIntensity_zero, Measure.pi_of_empty (fun _ : Fin 0 => ν) Fin.elim0]
    simp
  | succ n ih =>
    have hpi : Measure.pi (fun _ : Fin (n + 1) => ν) =
        (ν.prod (Measure.pi fun _ : Fin n => ν)).map (fun p => Fin.cons p.1 p.2) := by
      have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm.map_eq
      simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv] using h.symm
    rw [pathIntensity_succ, hpi, lintegral_map hF (by fun_prop),
      lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop),
      lintegral_prod _ (by fun_prop), hstep (by fun_prop)]
    apply lintegral_congr
    intro y
    have hm : Measurable (fun z : Fin n → ℝ => F (Fin.cons y z)) := by fun_prop
    rw [ih hm, ← lintegral_const_mul _ (by fun_prop)]
    apply lintegral_congr
    intro z
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, Fin.sum_cons]
    congr 3
    ring

private def walkSurvival (x : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {ξ | ∀ k ≤ n, 0 ≤ walkPositions x ξ k}

private theorem measurableSet_walkSurvival (x : ℝ) (n : ℕ) :
    MeasurableSet (walkSurvival x n) := by
  unfold walkSurvival
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (measurable_walkPositions x k)

private theorem tendsto_walkSurvival (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ)
    (hwalk : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => ν),
      firstNegative (walkPositions x ξ) ≠ ⊤) :
    Tendsto (fun n => (Measure.infinitePi (fun _ : ℕ => ν)) (walkSurvival x n))
      atTop (𝓝 0) := by
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  have hzero : P (⋂ n, walkSurvival x n) = 0 := by
    rw [show (⋂ n, walkSurvival x n) = {ξ | ¬ξ ∉ ⋂ n, walkSurvival x n} by
      ext ξ; simp]
    rw [← ae_iff]
    filter_upwards [hwalk] with ξ hξ
    intro hmem
    have hall (n : ℕ) : (n : ℕ∞) < firstNegative (walkPositions x ξ) :=
      (nonnegative_prefix_iff_lt_firstNegative _ n).mp (Set.mem_iInter.mp hmem n)
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hξ
    exact (ne_of_lt (hall n)) hn
  rw [← hzero]
  exact tendsto_measure_iInter_atTop
    (fun n => (measurableSet_walkSurvival x n).nullMeasurableSet)
    (fun _ _ hnm _ hξ k hk => hξ k (hk.trans hnm)) ⟨0, measure_ne_top _ _⟩

private theorem pi_survivingPath_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ)
    (n : ℕ) :
    (Measure.pi (fun _ : Fin n => ν)) {y | SurvivingPath x y} =
      (Measure.infinitePi (fun _ : ℕ => ν)) (walkSurvival x n) := by
  have hm : Measurable (fun ξ : ℕ → ℝ => fun i : Fin n => ξ i) := by fun_prop
  have hmap : Measure.map (fun ξ : ℕ → ℝ => fun i : Fin n => ξ i)
      (Measure.infinitePi fun _ : ℕ => ν) = Measure.pi (fun _ : Fin n => ν) := by
    rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin n => (i : ℕ))
      Fin.val_injective, Measure.infinitePi_eq_pi]
  rw [← hmap, Measure.map_apply hm (measurableSet_survivingPath x n)]
  congr 1
  ext ξ
  exact (survivingPath_iff_lt_firstNegative x ξ n).trans
    (nonnegative_prefix_iff_lt_firstNegative _ n).symm

/-- For a reproduction law with unit exponential intensity at a nonnegative tilt, the expected
size of the surviving generations tends to zero when the tilted walk from `x` enters the
negative half-line almost surely: the change-of-measure step of [Kortchemski2013], proof of
Proposition 3. -/
theorem tendsto_lintegral_card_survivingGeneration (R : Measure Reproduction)
    [IsProbabilityMeasure R] {t : ℝ} (ht0 : 0 ≤ t) (ht : exponentialIntensity R t = 1)
    [IsProbabilityMeasure (tiltedStepLaw R t)] {x : ℝ}
    (hwalk : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => tiltedStepLaw R t),
      firstNegative (walkPositions x ξ) ≠ ⊤) :
    Tendsto (fun n => ∫⁻ ω, (survivingGeneration x ω n).card ∂fieldLaw R)
      atTop (𝓝 0) := by
  have hlim := ENNReal.Tendsto.const_mul (tendsto_walkSurvival _ x hwalk)
    (a := ENNReal.ofReal (Real.exp (t * x))) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) ?_
  intro n
  dsimp only
  have hm : Measurable ({y | SurvivingPath x y}.indicator (1 : (Fin n → ℝ) → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_survivingPath x n)
  rw [lintegral_card_survivingGeneration, ← pi_survivingPath_eq,
    ← lintegral_indicator_one (measurableSet_survivingPath x n),
    ← lintegral_indicator_one (measurableSet_survivingPath x n),
    lintegral_pathIntensity_tilt _ t ht n hm,
    ← lintegral_const_mul _ hm]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ {y | SurvivingPath x y}
  · have hlast := hy (Fin.last n)
    rw [pathPositions_last] at hlast
    simp only [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  · simp [Set.indicator_of_notMem hy]

private theorem present_take {T : Tree} {u : Address} (hu : Present T u) (k : ℕ) :
    Present T (u.take k) := by
  induction u generalizing T k with
  | nil => simp
  | cons j u ih =>
    cases k with
    | zero => simp
    | succ k =>
      change Present T (j :: u.take k)
      rw [present_cons]
      exact ⟨hu.1, hu.2.1, ih hu.2.2 k⟩

private theorem generation_take {ω : ReproductionField} {n : ℕ} {u : Address}
    (hu : u ∈ generation (tree ω) n) {k : ℕ} (hk : k ≤ u.length) :
    u.take k ∈ generation (tree ω) k := by
  rw [mem_generation] at hu ⊢
  exact ⟨present_take hu.1 k, by simp [hk]⟩

/-- If the expected sizes of the surviving generations tend to zero, the total surviving
progeny is finite almost surely. -/
theorem ae_totalSurvivingProgeny_ne_top_of_tendsto (R : Measure Reproduction)
    [IsProbabilityMeasure R] (x : ℝ)
    (hlim : Tendsto (fun n => ∫⁻ ω, (survivingGeneration x ω n).card ∂fieldLaw R)
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂fieldLaw R, totalSurvivingProgeny x ω ≠ ⊤ := by
  let A (n : ℕ) : Set ReproductionField := {ω | (survivingGeneration x ω n).Nonempty}
  have hanti : Antitone A := by
    intro k n hkn ω hω
    obtain ⟨u, hu⟩ := hω
    obtain ⟨hgen, hsurv⟩ := (mem_survivingGeneration _ _ _ _).mp hu
    have hlen := ((mem_generation _ _ _).mp hgen).2
    have hk : k ≤ u.length := by omega
    refine ⟨u.take k, (mem_survivingGeneration _ _ _ _).mpr ⟨generation_take hgen hk, ?_⟩⟩
    intro j
    have hj : j.val ≤ k := Nat.lt_succ_iff.mp (by
      simpa [List.length_take, hk] using j.isLt)
    rw [List.take_take, min_eq_left hj]
    exact hsurv ⟨j.val, by have := j.isLt; simp [List.length_take, hk] at this; omega⟩
  have hsub (n : ℕ) : {ω | ¬totalSurvivingProgeny x ω ≠ ⊤} ⊆ A n := by
    intro ω hω
    by_contra hn
    have hempty (k : ℕ) (hk : n ≤ k) : survivingGeneration x ω k = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (fun h => hn (hanti hk h))
    have hfin : totalSurvivingProgeny x ω ≠ ⊤ := by
      unfold totalSurvivingProgeny
      rw [tsum_eq_sum (s := Finset.range n)]
      · exact ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.natCast_ne_top _)
      · intro k hk
        simp [hempty k (by simpa using hk)]
    exact hω hfin
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  refine ge_of_tendsto' hlim (fun n => ?_)
  refine (measure_mono (hsub n)).trans ?_
  have hm : Measurable (fun ω : ReproductionField =>
      ((survivingGeneration x ω n).card : ℝ≥0∞)) :=
    (measurable_of_countable fun k : ℕ => (k : ℝ≥0∞)).comp
      (measurable_card_survivingGeneration x n)
  have he : A n = {ω | (1 : ℝ≥0∞) ≤ (survivingGeneration x ω n).card} := by
    ext ω
    simp [A, ← Finset.card_pos, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  rw [he]
  simpa using mul_meas_ge_le_lintegral₀ hm.aemeasurable (1 : ℝ≥0∞)

end BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
