/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxLiuLaw

/-!
# Leaves and surviving progeny of the subcritical d-ary field

Implementation helpers for the subcritical fixed-start AHZ asymptotic. For a field whose litters
all have size `d` and whose surviving progeny is finite, the first strict lower exits are the leaves
of a finite full d-ary tree whose internal vertices are the survivors: `L = 1 + (d - 1) Z`
([AidekonHuZindy2013], proof of Lemma 2). Under the subcritical d-ary field law this holds almost
surely from every start, so the strict tail of `Z` at `n` is the strict tail of `L` at
`1 + (d - 1) n`. From a nonnegative start the first strict lower exits split along the root
litter. The root decompositions are private versions of the corresponding helpers in
`CriticalDaryProgenyEstimatesAux`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite

/-! ## Root decompositions for an arbitrary litter -/

/-- A cons address lies in generation `n + 1` exactly when its first letter is an existing child
and its tail lies in generation `n` of that child's subfield. -/
private theorem cons_mem_generation_iff (ω : ReproductionField) (j : ℕ) (u : Address) (n : ℕ) :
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
private theorem survivesAt_cons_iff (x : ℝ) (ω : ReproductionField) (j : ℕ) (u : Address) :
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
private def FirstNegativeAt (x : ℝ) (ω : ReproductionField) (u : Address) : Prop :=
  (∀ k < u.length, 0 ≤ position x ω (u.take k)) ∧ position x ω u < 0

/-- A cons address is a first strict lower exit exactly when the start is nonnegative and its
tail is a first strict lower exit of the child's subfield from the displaced start. -/
private theorem firstNegativeAt_cons_iff (x : ℝ) (ω : ReproductionField) (j : ℕ) (u : Address) :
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
private def firstNegativeGeneration (x : ℝ) (ω : ReproductionField) (n : ℕ) : Finset Address :=
  (generation (tree ω) n).filter (fun u => FirstNegativeAt x ω u)

/-- Membership in `firstNegativeGeneration` is generation membership plus the first-exit
predicate. -/
private theorem mem_firstNegativeGeneration (x : ℝ) (ω : ReproductionField) (n : ℕ) (u : Address) :
    u ∈ firstNegativeGeneration x ω n ↔
      u ∈ generation (tree ω) n ∧ FirstNegativeAt x ω u := by
  classical
  unfold firstNegativeGeneration
  rw [Finset.mem_filter]

/-- The first strict lower exits are the sum over generations of `firstNegativeGeneration`. -/
private theorem firstNegativeProgeny_eq_tsum (x : ℝ) (ω : ReproductionField) :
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
private theorem eq_biUnion_image_cons (ω : ReproductionField) (n : ℕ) (S : Finset Address)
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
private theorem card_biUnion_image_cons (k : ℕ) (s : ℕ → Finset Address) :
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
private theorem tsum_card_eq_add_sum (S : ℕ → Finset Address) (C : ℕ → ℕ → Finset Address) (k : ℕ)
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
private theorem survivingGeneration_succ {x : ℝ} (hx : 0 ≤ x) (ω : ReproductionField) (n : ℕ) :
    survivingGeneration x ω (n + 1) = (Finset.range (ω []).1).biUnion fun j =>
      (survivingGeneration (x + (ω []).2 j) (subfield ω (j + 1)) n).image
        (List.cons (j + 1)) :=
  eq_biUnion_image_cons ω n _ _ (SurvivesAt x ω)
    (fun j => SurvivesAt (x + (ω []).2 j) (subfield ω (j + 1)))
    (fun u => mem_survivingGeneration x ω (n + 1) u)
    (fun j u => mem_survivingGeneration _ _ n u)
    (fun j u => by rw [survivesAt_cons_iff]; simp [hx])

/-- From a nonnegative start, the first-exit generation `n + 1` splits along the root litter. -/
private theorem firstNegativeGeneration_succ {x : ℝ} (hx : 0 ≤ x) (ω : ReproductionField) (n : ℕ) :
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
private theorem totalSurvivingProgeny_eq_one_add_sum {x : ℝ} (hx : 0 ≤ x) (ω : ReproductionField) :
    totalSurvivingProgeny x ω = 1 + ∑ j ∈ Finset.range (ω []).1,
      totalSurvivingProgeny (x + (ω []).2 j) (subfield ω (j + 1)) := by
  unfold totalSurvivingProgeny
  rw [tsum_card_eq_add_sum (survivingGeneration x ω)
    (fun j => survivingGeneration (x + (ω []).2 j) (subfield ω (j + 1))) (ω []).1
    (survivingGeneration_succ hx ω)]
  simp [survivingGeneration_zero, hx]

/-- From a nonnegative start, the first strict lower exits are the sum of those of the root's
children from their displaced starts, for an arbitrary root litter. -/
private theorem firstNegativeProgeny_eq_sum {x : ℝ} (hx : 0 ≤ x) (ω : ReproductionField) :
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
private theorem firstNegativeProgeny_eq_of_le {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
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
private theorem firstNegativeProgeny_eq_one_add_mul {d : ℕ} (hd : 1 ≤ d) {x : ℝ}
    {ω : ReproductionField} (hdeg : ∀ u, (ω u).1 = d)
    (hfin : totalSurvivingProgeny x ω ≠ ⊤) :
    firstNegativeProgeny x ω = 1 + ((d : ℝ≥0∞) - 1) * totalSurvivingProgeny x ω := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hfin
  exact firstNegativeProgeny_eq_of_le hd n x ω hdeg hn.le

/-! ## The subcritical d-ary field -/

/-- Every litter of the subcritical d-ary field has size `d` almost surely. -/
theorem ae_subcriticalDary_count (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub), ∀ u, (ω u).1 = d := by
  rw [ae_all_iff]
  intro u
  have hu : (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).map (fun ω => ω u) =
      sharedShiftSubcriticalDaryLaw d hd lam hlam hsub := Measure.infinitePi_map_eval _ u
  have hmap : (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).map
      (fun ω => (ω u).1) = Measure.dirac d := by
    rw [show (fun ω : ReproductionField => (ω u).1) = Prod.fst ∘ (fun ω => ω u) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply u), hu,
      sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub]
  have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have hs : MeasurableSet {k : ℕ | k = d} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs, hmap, ae_dirac_iff hs]

/-- Almost surely, from every start, `L = 1 + (d - 1) Z` under the subcritical d-ary field. -/
theorem ae_firstNegativeProgeny_eq_one_add_mul (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (x : ℝ) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub),
      firstNegativeProgeny x ω = 1 + ((d : ℝ≥0∞) - 1) * totalSurvivingProgeny x ω := by
  filter_upwards [ae_subcriticalDary_count d hd lam hlam hsub,
    ae_subcriticalDaryTotalSurvivingProgeny_ne_top d hd lam hlam hsub x] with ω hdeg hfin
  exact firstNegativeProgeny_eq_one_add_mul (by omega) hdeg hfin

/-- The strict tail of the total surviving progeny at `n` is the strict tail of the first strict
lower exits at `1 + (d - 1) n`. -/
theorem progenyTail_eq_leafTail (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (x : ℝ) (n : ℕ) :
    subcriticalDaryProgenyTailStart d hd lam hlam hsub x n =
      (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
        {ω | ((1 + (d - 1) * n : ℕ) : ℝ≥0∞) < firstNegativeProgeny x ω}).toReal := by
  have hc0 : ((d : ℝ≥0∞) - 1) ≠ 0 := by
    have h1 : (1 : ℝ≥0∞) < d := by exact_mod_cast (show 1 < d by omega)
    exact (tsub_pos_of_lt h1).ne'
  have hctop : ((d : ℝ≥0∞) - 1) ≠ ⊤ := ENNReal.sub_ne_top (ENNReal.natCast_ne_top d)
  have hcast : ((1 + (d - 1) * n : ℕ) : ℝ≥0∞) = 1 + ((d : ℝ≥0∞) - 1) * n := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ENNReal.natCast_sub]
  unfold subcriticalDaryProgenyTailStart
  congr 1
  apply measure_congr
  filter_upwards [ae_firstNegativeProgeny_eq_one_add_mul d hd lam hlam hsub x] with ω hω
  rw [hω, hcast, ENNReal.add_lt_add_iff_left ENNReal.one_ne_top,
    ENNReal.mul_lt_mul_iff_right hc0 hctop]

/-- From a nonnegative start, the first strict lower exits of a field with litters of size `d`
split along the root litter. -/
private theorem firstNegativeProgeny_eq_sum_of_count {d : ℕ} {x : ℝ} (hx : 0 ≤ x)
    {ω : ReproductionField} (hω : (ω []).1 = d) :
    firstNegativeProgeny x ω = ∑ j ∈ Finset.range d,
      firstNegativeProgeny (x + (ω []).2 j) (subfield ω (j + 1)) := by
  rw [firstNegativeProgeny_eq_sum hx, hω]

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
