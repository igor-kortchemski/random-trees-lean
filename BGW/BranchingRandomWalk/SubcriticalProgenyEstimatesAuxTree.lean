/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments

/-!
# Box counts of a branching random walk with deterministic litters

Implementation helpers for the subcritical deterministic d-ary progeny estimates. For a
reproduction law whose litters all have size `d`, the field splits at the root into the root
reproduction and `d` independent subfields. This gives a supersolution bound for the expected
number of exits from a box and, for every `m ≥ 1`, a supersolution bound for the `(m + 1)`-st
moment of the number of particles whose whole ancestral path stays in a box, in terms of the
first and `m`-th moments of the children ([AidekonHuZindy2013], proof of Lemma 19). Without an
upper exit, every surviving particle stays in the box `[0, L)`.

The splitting, the exit counts and the first-moment recursion are copied, with a source note on
each declaration, from `CriticalDaryProgenyEstimatesAuxTree` and `CriticalDaryProgenyEstimatesAux`
and from the binary helpers of `CriticalProgenyMoments`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical

namespace BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAux

open BGW.LocallyFinite

/-! ## Generations along the root litter -/

-- Copied from `CriticalDaryProgenyEstimatesAux.cons_mem_generation_iff`.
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

-- Copied from `CriticalDaryProgenyEstimatesAux.eq_biUnion_image_cons`.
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

-- Copied from `CriticalDaryProgenyEstimatesAux.card_biUnion_image_cons`.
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

-- Copied from `CriticalDaryProgenyEstimatesAux.ae_forall_count_eq`.
private theorem ae_forall_count_eq (R : Measure Reproduction) [IsProbabilityMeasure R] (d : ℕ)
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

-- Copied from the private `CriticalDaryProgenyEstimatesAux.present_take`.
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

-- Copied from the private `CriticalDaryProgenyEstimatesAux.generation_take`.
private theorem generation_take {ω : ReproductionField} {n : ℕ} {u : Address}
    (hu : u ∈ generation (tree ω) n) {k : ℕ} (hk : k ≤ u.length) :
    u.take k ∈ generation (tree ω) k := by
  rw [mem_generation] at hu ⊢
  exact ⟨present_take hu.1 k, by simp [hk]⟩

/-! ## Splitting a field with deterministic litters at the root -/

-- Copied from `CriticalDaryProgenyEstimatesAuxTree.ae_root_count`.
private theorem ae_root_count {R : Measure Reproduction} {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) : ∀ᵐ r ∂R, r.1 = d := by
  have hs : MeasurableSet {k : ℕ | k = d} := measurableSet_singleton _
  rw [← ae_map_iff measurable_fst.aemeasurable hs, hR, ae_dirac_iff hs]

-- Copied from `CriticalDaryProgenyEstimatesAuxTree.lintegral_splitField`.
private theorem lintegral_splitField {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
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

/-- With deterministic litters of size `d`, summing a shifted function over the `d` root
children integrates it against the one-step intensity (copied from
`CriticalDaryProgenyEstimatesAuxTree.lintegral_root_sum`, with the shift built in). -/
theorem lintegral_root_sum {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) (x : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ r, ∑ i : Fin d, g (x + r.2 i.val) ∂R) = ∫⁻ u, g (x + u) ∂intensity R := by
  have hgx : Measurable (fun u => g (x + u)) := hg.comp (measurable_const.add measurable_id)
  refine Eq.trans ?_ (lintegral_intensity R hgx).symm
  apply lintegral_congr_ae
  filter_upwards [ae_root_count hR] with r hr
  rcases r with ⟨k, e⟩
  change k = d at hr
  subst k
  rfl

-- Copied from `CriticalDaryProgenyEstimatesAuxTree.lintegral_pi_pair`.
private theorem lintegral_pi_pair {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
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
`exit` (copied from `CriticalDaryProgenyEstimatesAuxTree.ExitAt`). -/
def ExitAt (box exit : Set ℝ) (x : ℝ) (ω : ReproductionField) (u : Address) : Prop :=
  (∀ k < u.length, position x ω (u.take k) ∈ box) ∧ position x ω u ∈ exit

-- Copied from `CriticalDaryProgenyEstimatesAuxTree.exitAt_cons`.
private theorem exitAt_cons (box exit : Set ℝ) (x : ℝ) (ω : ReproductionField) (j : ℕ)
    (u : Address) :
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

/-- The generation of present addresses passing a given test (copied from
`CriticalDaryProgenyEstimatesAuxTree.testedGeneration`). -/
def testedGeneration (ω : ReproductionField) (test : Address → Prop) (n : ℕ) :
    Finset Address :=
  (generation (tree ω) n).filter test

-- Copied from `CriticalDaryProgenyEstimatesAuxTree.card_testedGeneration_succ`.
private theorem card_testedGeneration_succ (ω : ReproductionField) (test : Address → Prop)
    (n : ℕ) :
    ((testedGeneration ω test (n + 1)).card : ℝ≥0∞) =
      ∑ j ∈ Finset.range (ω []).1, ((testedGeneration (subfield ω (j + 1))
        (fun u => test ((j + 1) :: u)) n).card : ℝ≥0∞) := by
  rw [eq_biUnion_image_cons ω n (testedGeneration ω test (n + 1))
    (fun j => testedGeneration (subfield ω (j + 1)) (fun u => test ((j + 1) :: u)) n)
    test (fun j u => test ((j + 1) :: u))
    (fun u => by simp [testedGeneration]) (fun j u => by simp [testedGeneration])
    (fun j u => Iff.rfl), card_biUnion_image_cons, Nat.cast_sum]

/-- The count of exits through a finite depth (copied from
`CriticalDaryProgenyEstimatesAuxTree.exitCount`). -/
def exitCount (box exit : Set ℝ) (n : ℕ) (x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n + 1), ((testedGeneration ω (ExitAt box exit x ω) k).card : ℝ≥0∞)

-- Copied from `CriticalDaryProgenyEstimatesAuxTree.card_testedGeneration_exitAt_zero`.
private theorem card_testedGeneration_exitAt_zero (box exit : Set ℝ) (x : ℝ)
    (ω : ReproductionField) :
    ((testedGeneration ω (ExitAt box exit x ω) 0).card : ℝ≥0∞) =
      if x ∈ exit then 1 else 0 := by
  by_cases hx : x ∈ exit <;> simp [testedGeneration, generation, ExitAt,
    Finset.filter_singleton, hx]

/-- The exit count at depth zero (copied from `CriticalDaryProgenyEstimatesAuxTree`). -/
private theorem exitCount_zero (box exit : Set ℝ) (x : ℝ) (ω : ReproductionField) :
    exitCount box exit 0 x ω = if x ∈ exit then 1 else 0 := by
  rw [exitCount, Finset.sum_range_one, card_testedGeneration_exitAt_zero]

/-- The exit-count recursion along the root litter (copied from
`CriticalDaryProgenyEstimatesAuxTree.exitCount_succ`). -/
private theorem exitCount_succ (box exit : Set ℝ) (n : ℕ) (x : ℝ) (ω : ReproductionField) :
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

/-- The exit-count recursion for a root litter of size `d`, as a sum over `Fin d` (copied from
`CriticalDaryProgenyEstimatesAuxTree.exitCount_succ_of_count`). -/
private theorem exitCount_succ_of_count {box exit : Set ℝ} {n : ℕ} {x : ℝ} {ω : ReproductionField}
    {d : ℕ} (hω : (ω []).1 = d) :
    exitCount box exit (n + 1) x ω = (if x ∈ exit then 1 else 0) + if x ∈ box then
      ∑ i : Fin d, exitCount box exit n (x + (ω []).2 i.val) (subfield ω (i.val + 1))
      else 0 := by
  rw [exitCount_succ, hω, Fin.sum_univ_eq_sum_range
    (fun j => exitCount box exit n (x + (ω []).2 j) (subfield ω (j + 1)))]

/-- Outside the box, a box count with `exit = box` vanishes at every depth. -/
theorem exitCount_self_eq_zero {A : Set ℝ} {x : ℝ} (hx : x ∉ A) (n : ℕ)
    (ω : ReproductionField) : exitCount A A n x ω = 0 := by
  cases n with
  | zero => simp [exitCount_zero, hx]
  | succ n => simp [exitCount_succ, hx]

/-- The truncated exit counts increase to the total exit count (copied from
`CriticalDaryProgenyEstimatesAuxTree.iSup_exitCount`). -/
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

/-- The truncated exit counts are monotone in the depth (copied from
`CriticalDaryProgenyEstimatesAuxTree.exitCount_mono`). -/
private theorem exitCount_mono (box exit : Set ℝ) (x : ℝ) (ω : ReproductionField) :
    Monotone fun n => exitCount box exit n x ω := by
  intro n m hnm
  unfold exitCount
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hnm))

/-! ## Measurability, jointly in the start -/

-- Copied from `CriticalDaryProgenyEstimatesAuxTree.measurable_position_joint`.
private theorem measurable_position_joint (u : Address) :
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

-- Copied from `CriticalDaryProgenyEstimatesAuxTree.measurableSet_exitAt`.
private theorem measurableSet_exitAt {box exit : Set ℝ} (hbox : MeasurableSet box)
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

-- Copied from `CriticalDaryProgenyEstimatesAuxTree.measurable_testedGeneration`.
private theorem measurable_testedGeneration (T : ℝ × ReproductionField → Address → Prop)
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

/-- The truncated exit counts are jointly measurable (copied from
`CriticalDaryProgenyEstimatesAuxTree.measurable_exitCount`). -/
theorem measurable_exitCount {box exit : Set ℝ} (hbox : MeasurableSet box)
    (hexit : MeasurableSet exit) (n : ℕ) :
    Measurable (fun p : ℝ × ReproductionField => exitCount box exit n p.1 p.2) := by
  unfold exitCount
  apply Finset.measurable_fun_sum
  intro k _
  exact (measurable_of_countable fun s : Finset Address => (s.card : ℝ≥0∞)).comp
    (measurable_testedGeneration (fun p u => ExitAt box exit p.1 p.2 u)
      (measurableSet_exitAt hbox hexit) k)

/-! ## The first-moment recursions -/

-- Copied from `CriticalDaryProgenyEstimatesAuxTree.lintegral_children_sum`.
private theorem lintegral_children_sum {R : Measure Reproduction} [IsProbabilityMeasure R]
    {d : ℕ} (hR : R.map Prod.fst = Measure.dirac d) {C : ℝ → ReproductionField → ℝ≥0∞}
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
from a box into a disjoint exit set (copied from
`CriticalDaryProgenyEstimatesAuxTree.lintegral_exitCount_le`). -/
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
      rw [lintegral_root_sum hR x hF]
      exact hstep x hx
    · have hC : (fun ω => exitCount box exit (n + 1) x ω) =ᵐ[fieldLaw R]
          fun _ => if x ∈ exit then 1 else 0 := by
        filter_upwards [ae_forall_count_eq R d hR] with ω hω
        simp [exitCount_succ_of_count (hω []), hx]
      rw [lintegral_congr_ae hC, lintegral_const, measure_univ, mul_one]
      exact hbase x

/-- A supersolution of `1 + P F ≤ F` on a box bounds the expected truncated number of particles
whose ancestral path stays in the box. -/
theorem lintegral_exitCount_self_le {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {A : Set ℝ}
    (hm : ∀ n, Measurable (fun p : ℝ × ReproductionField => exitCount A A n p.1 p.2))
    {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    (hstep : ∀ x ∈ A, 1 + (∫⁻ u, F (x + u) ∂intensity R) ≤ F x) (n : ℕ) (x : ℝ) :
    (∫⁻ ω, exitCount A A n x ω ∂fieldLaw R) ≤ F x := by
  by_cases hx : x ∈ A
  · induction n generalizing x with
    | zero =>
      simp only [exitCount_zero, hx, ↓reduceIte, lintegral_const, measure_univ, mul_one]
      exact le_trans le_self_add (hstep x hx)
    | succ n ih =>
      have hC : (fun ω => exitCount A A (n + 1) x ω) =ᵐ[fieldLaw R] fun ω =>
          1 + ∑ i : Fin d, exitCount A A n (x + (ω []).2 i.val) (subfield ω (i.val + 1)) := by
        filter_upwards [ae_forall_count_eq R d hR] with ω hω
        simp [exitCount_succ_of_count (hω []), hx]
      rw [lintegral_congr_ae hC, lintegral_add_left measurable_const,
        lintegral_children_sum hR (hm n) x]
      simp only [lintegral_const, measure_univ, mul_one]
      refine le_trans ?_ (hstep x hx)
      refine add_le_add le_rfl ?_
      refine (lintegral_mono fun r => Finset.sum_le_sum fun i _ => ?_).trans
        (lintegral_root_sum hR x hF).le
      by_cases hy : x + r.2 i.val ∈ A
      · exact ih (x + r.2 i.val) hy
      · simp only [exitCount_self_eq_zero hy, lintegral_zero]
        exact zero_le
  · simp [exitCount_self_eq_zero hx]

/-! ## Elementary moment inequalities -/

private theorem pow_term_le (x y : ℝ≥0∞) {m k : ℕ} (hk : k ≤ m) :
    y ^ (k + 1) * x ^ (m - k) ≤ x ^ m * y + y ^ (m + 1) := by
  rcases le_total x y with hxy | hyx
  · calc y ^ (k + 1) * x ^ (m - k) ≤ y ^ (k + 1) * y ^ (m - k) := by gcongr
      _ = y ^ (m + 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := le_add_self
  · calc y ^ (k + 1) * x ^ (m - k) = y * (y ^ k * x ^ (m - k)) := by ring
      _ ≤ y * (x ^ k * x ^ (m - k)) := by gcongr
      _ = x ^ m * y := by rw [← pow_add, Nat.add_sub_cancel' hk, mul_comm]
      _ ≤ _ := le_self_add

/-- A binomial bound keeping the leading power with coefficient one. -/
private theorem add_pow_le (x y : ℝ≥0∞) (m : ℕ) :
    (x + y) ^ (m + 1) ≤ x ^ (m + 1) + 2 ^ (m + 1) * (x ^ m * y + y ^ (m + 1)) := by
  have hterm : ∀ k ∈ Finset.range (m + 1),
      y ^ (k + 1) * x ^ (m + 1 - (k + 1)) * ((m + 1).choose (k + 1) : ℝ≥0∞) ≤
        ((m + 1).choose (k + 1) : ℝ≥0∞) * (x ^ m * y + y ^ (m + 1)) := by
    intro k hk
    rw [mul_comm, Nat.add_sub_add_right]
    gcongr
    exact pow_term_le x y (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hchoose : (∑ k ∈ Finset.range (m + 1), ((m + 1).choose (k + 1) : ℝ≥0∞)) ≤
      2 ^ (m + 1) := by
    have h := Nat.sum_range_choose (m + 1)
    rw [Finset.sum_range_succ'] at h
    have h' : ∑ k ∈ Finset.range (m + 1), (m + 1).choose (k + 1) ≤ 2 ^ (m + 1) := by omega
    exact_mod_cast h'
  calc (x + y) ^ (m + 1) = x ^ (m + 1) + ∑ k ∈ Finset.range (m + 1),
        y ^ (k + 1) * x ^ (m + 1 - (k + 1)) * ((m + 1).choose (k + 1) : ℝ≥0∞) := by
        rw [add_comm x y, add_pow, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        exact add_comm _ _
    _ ≤ x ^ (m + 1) + ∑ k ∈ Finset.range (m + 1),
        ((m + 1).choose (k + 1) : ℝ≥0∞) * (x ^ m * y + y ^ (m + 1)) :=
        add_le_add le_rfl (Finset.sum_le_sum hterm)
    _ = x ^ (m + 1) + (∑ k ∈ Finset.range (m + 1), ((m + 1).choose (k + 1) : ℝ≥0∞)) *
        (x ^ m * y + y ^ (m + 1)) := by rw [Finset.sum_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_left hchoose _)

/-- A crude power-mean bound. -/
private theorem sum_pow_le {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0∞) {m : ℕ} (hm : m ≠ 0) :
    (∑ i ∈ s, c i) ^ m ≤ (s.card : ℝ≥0∞) ^ m * ∑ i ∈ s, c i ^ m := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [zero_pow hm]
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image c hs
  calc (∑ i ∈ s, c i) ^ m ≤ ((s.card : ℝ≥0∞) * c i₀) ^ m := by
        apply pow_le_pow_left' _ m
        calc ∑ i ∈ s, c i ≤ ∑ _i ∈ s, c i₀ := Finset.sum_le_sum fun i hi => hmax i hi
          _ = s.card * c i₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (s.card : ℝ≥0∞) ^ m * c i₀ ^ m := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_right
        (Finset.single_le_sum (f := fun i => c i ^ m) (fun _ _ => zero_le) hi₀) _

private theorem sum_erase_swap {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ι → ℝ≥0∞) :
    ∑ i ∈ s, ∑ i' ∈ s.erase i, f i i' = ∑ i ∈ s, ∑ i' ∈ s.erase i, f i' i := by
  rw [Finset.sum_comm' (t' := s) (s' := fun i' => s.erase i')]
  intro i i'
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨hi, hne, hi'⟩
    exact ⟨⟨Ne.symm hne, hi⟩, hi'⟩
  · rintro ⟨⟨hne, hi⟩, hi'⟩
    exact ⟨hi, Ne.symm hne, hi'⟩

/-- The `(m + 1)`-st power of a finite sum: the diagonal terms with coefficient one and the
cross terms over ordered pairs of distinct indices. -/
private theorem sum_pow_succ_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ≥0∞)
    {m : ℕ} (hm : m ≠ 0) :
    (∑ i ∈ s, c i) ^ (m + 1) ≤ ∑ i ∈ s, c i ^ (m + 1) +
      2 ^ m * (1 + (s.card : ℝ≥0∞) ^ m) *
        ∑ i ∈ s, ∑ i' ∈ s.erase i, c i ^ m * c i' := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hi (i : ι) (hi : i ∈ s) : c i * (∑ j ∈ s, c j) ^ (m' + 1) ≤
      c i ^ (m' + 1 + 1) + 2 ^ (m' + 1) * (∑ i' ∈ s.erase i, c i ^ (m' + 1) * c i' +
        (s.card : ℝ≥0∞) ^ (m' + 1) * ∑ i' ∈ s.erase i, c i * c i' ^ (m' + 1)) := by
    rw [← Finset.add_sum_erase s c hi]
    have h1 := add_pow_le (c i) (∑ j ∈ s.erase i, c j) m'
    have h2 : (∑ j ∈ s.erase i, c j) ^ (m' + 1) ≤
        (s.card : ℝ≥0∞) ^ (m' + 1) * ∑ i' ∈ s.erase i, c i' ^ (m' + 1) := by
      calc (∑ j ∈ s.erase i, c j) ^ (m' + 1) ≤
            ((s.erase i).card : ℝ≥0∞) ^ (m' + 1) * ∑ i' ∈ s.erase i, c i' ^ (m' + 1) :=
            sum_pow_le _ _ (Nat.succ_ne_zero m')
        _ ≤ _ := by
            gcongr
            exact Finset.erase_subset i s
    calc c i * (c i + ∑ j ∈ s.erase i, c j) ^ (m' + 1) ≤
          c i * (c i ^ (m' + 1) + 2 ^ (m' + 1) * (c i ^ m' * ∑ j ∈ s.erase i, c j +
            (∑ j ∈ s.erase i, c j) ^ (m' + 1))) := mul_le_mul_right h1 _
      _ = c i ^ (m' + 1 + 1) + 2 ^ (m' + 1) * (c i ^ (m' + 1) * ∑ j ∈ s.erase i, c j +
            c i * (∑ j ∈ s.erase i, c j) ^ (m' + 1)) := by ring
      _ ≤ c i ^ (m' + 1 + 1) + 2 ^ (m' + 1) * (c i ^ (m' + 1) * ∑ j ∈ s.erase i, c j +
            c i * ((s.card : ℝ≥0∞) ^ (m' + 1) * ∑ i' ∈ s.erase i, c i' ^ (m' + 1))) := by
          gcongr
      _ = _ := by
          have hA : c i ^ (m' + 1) * ∑ j ∈ s.erase i, c j =
              ∑ i' ∈ s.erase i, c i ^ (m' + 1) * c i' := Finset.mul_sum _ _ _
          have hB : c i * ((s.card : ℝ≥0∞) ^ (m' + 1) * ∑ i' ∈ s.erase i, c i' ^ (m' + 1)) =
              (s.card : ℝ≥0∞) ^ (m' + 1) * ∑ i' ∈ s.erase i, c i * c i' ^ (m' + 1) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          rw [hA, hB]
  calc (∑ i ∈ s, c i) ^ (m' + 1 + 1) = ∑ i ∈ s, c i * (∑ j ∈ s, c j) ^ (m' + 1) := by
        rw [pow_succ, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ ≤ ∑ i ∈ s, (c i ^ (m' + 1 + 1) + 2 ^ (m' + 1) * (∑ i' ∈ s.erase i, c i ^ (m' + 1) * c i' +
        (s.card : ℝ≥0∞) ^ (m' + 1) * ∑ i' ∈ s.erase i, c i * c i' ^ (m' + 1))) :=
        Finset.sum_le_sum hi
    _ = ∑ i ∈ s, c i ^ (m' + 1 + 1) + 2 ^ (m' + 1) *
        (∑ i ∈ s, ∑ i' ∈ s.erase i, c i ^ (m' + 1) * c i' + (s.card : ℝ≥0∞) ^ (m' + 1) *
          ∑ i ∈ s, ∑ i' ∈ s.erase i, c i * c i' ^ (m' + 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := by
        rw [sum_erase_swap s (fun i i' => c i * c i' ^ (m' + 1))]
        have h : ∑ i ∈ s, ∑ i' ∈ s.erase i, c i' * c i ^ (m' + 1) =
            ∑ i ∈ s, ∑ i' ∈ s.erase i, c i ^ (m' + 1) * c i' := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro i' _
          ring
        rw [h]
        ring

/-- The constant of the moment recursion: `2^(m+1) (1 + d^m)`. -/
def momentConstant (d m : ℕ) : ℝ≥0∞ :=
  2 ^ (m + 1) * (1 + (d : ℝ≥0∞) ^ m)

/-- The moment constant is at least one. -/
private theorem one_le_momentConstant (d m : ℕ) : 1 ≤ momentConstant d m := by
  unfold momentConstant
  calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
    _ ≤ 2 ^ (m + 1) * (1 + (d : ℝ≥0∞) ^ m) :=
      mul_le_mul' (one_le_pow₀ one_le_two) le_self_add

/-- The moment constant is finite. -/
theorem momentConstant_ne_top (d m : ℕ) : momentConstant d m ≠ ⊤ := by
  unfold momentConstant
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.pow_ne_top (ENNReal.natCast_ne_top d)⟩)

/-- The pointwise moment inequality for a root plus `d` children: the `(m + 1)`-st powers of the
children with coefficient one, the constant term, the `m`-th powers, and the cross terms over
ordered pairs of distinct children. -/
private theorem one_add_sum_pow_le (d m : ℕ) (hm : m ≠ 0) (c : Fin d → ℝ≥0∞) :
    (1 + ∑ i, c i) ^ (m + 1) ≤ ∑ i, c i ^ (m + 1) + momentConstant d m *
      (1 + ∑ i, c i ^ m + ∑ i, ∑ i' ∈ Finset.univ.erase i, c i ^ m * c i') := by
  have h1 := add_pow_le (∑ i, c i) 1 m
  have h2 := sum_pow_succ_le (Finset.univ : Finset (Fin d)) c hm
  have h3 := sum_pow_le (Finset.univ : Finset (Fin d)) c hm
  simp only [Finset.card_univ, Fintype.card_fin, one_pow, mul_one] at h1 h2 h3
  have hA : (2 : ℝ≥0∞) ^ m * (1 + (d : ℝ≥0∞) ^ m) ≤ momentConstant d m := by
    unfold momentConstant
    exact mul_le_mul_left (pow_le_pow_right₀ one_le_two (Nat.le_succ m)) _
  have hB : (2 : ℝ≥0∞) ^ (m + 1) * (d : ℝ≥0∞) ^ m ≤ momentConstant d m := by
    unfold momentConstant
    exact mul_le_mul_right le_add_self _
  have hC : (2 : ℝ≥0∞) ^ (m + 1) ≤ momentConstant d m := by
    unfold momentConstant
    exact le_mul_of_one_le_right zero_le le_self_add
  rw [add_comm (1 : ℝ≥0∞)]
  calc (∑ i, c i + 1) ^ (m + 1) ≤
        (∑ i, c i) ^ (m + 1) + 2 ^ (m + 1) * ((∑ i, c i) ^ m + 1) := h1
    _ ≤ (∑ i, c i ^ (m + 1) + 2 ^ m * (1 + (d : ℝ≥0∞) ^ m) *
          ∑ i, ∑ i' ∈ Finset.univ.erase i, c i ^ m * c i') +
        2 ^ (m + 1) * ((d : ℝ≥0∞) ^ m * ∑ i, c i ^ m + 1) := by
        gcongr
    _ = ∑ i, c i ^ (m + 1) + (2 ^ m * (1 + (d : ℝ≥0∞) ^ m) *
          ∑ i, ∑ i' ∈ Finset.univ.erase i, c i ^ m * c i' +
        2 ^ (m + 1) * (d : ℝ≥0∞) ^ m * ∑ i, c i ^ m + 2 ^ (m + 1)) := by ring
    _ ≤ ∑ i, c i ^ (m + 1) + (momentConstant d m *
          ∑ i, ∑ i' ∈ Finset.univ.erase i, c i ^ m * c i' +
        momentConstant d m * ∑ i, c i ^ m + momentConstant d m) := by
        gcongr
    _ = _ := by ring

/-! ## The higher-moment recursion -/

/-- The `(m + 1)`-st power of a root plus a sum over the root children, integrated: the diagonal
terms are controlled by the `(m + 1)`-st moments of the children, the remaining terms by their
`m`-th moments and, over ordered pairs of distinct children, by products of `m`-th and first
moments (a higher-moment version of `CriticalDaryProgenyEstimatesAuxTree.lintegral_children_sq_le`;
[AidekonHuZindy2013], proof of Lemma 19). -/
private theorem lintegral_children_pow_le {R : Measure Reproduction} [IsProbabilityMeasure R]
    {d : ℕ} (hR : R.map Prod.fst = Measure.dirac d) {C : ℝ → ReproductionField → ℝ≥0∞}
    (hmC : Measurable (fun p : ℝ × ReproductionField => C p.1 p.2)) {m : ℕ} (hm : m ≠ 0)
    {M₁ Mm G : ℝ → ℝ≥0∞} (hM₁ : Measurable M₁) (hMm : Measurable Mm) (hG : Measurable G)
    (h₁ : ∀ z, (∫⁻ ω, C z ω ∂fieldLaw R) ≤ M₁ z)
    (hmom : ∀ z, (∫⁻ ω, C z ω ^ m ∂fieldLaw R) ≤ Mm z)
    (ih : ∀ z, (∫⁻ ω, C z ω ^ (m + 1) ∂fieldLaw R) ≤ G z) (x : ℝ) :
    (∫⁻ ω, (1 + ∑ i : Fin d, C (x + (ω []).2 i.val) (subfield ω (i.val + 1))) ^ (m + 1)
      ∂fieldLaw R) ≤
      (∫⁻ u, G (x + u) ∂intensity R) + momentConstant d m *
        (1 + (∫⁻ u, Mm (x + u) ∂intensity R) +
          ∫⁻ r, ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
            Mm (x + r.2 i.val) * M₁ (x + r.2 i'.val) ∂R) := by
  let c (i : Fin d) (p : Reproduction × (Fin d → ReproductionField)) :=
    C (x + p.1.2 i.val) (p.2 i)
  have hc (i : Fin d) : Measurable (c i) := hmC.comp
    (show Measurable (fun p : Reproduction × (Fin d → ReproductionField) =>
      (x + p.1.2 i.val, p.2 i)) by fun_prop)
  rw [lintegral_splitField hR (F := fun p => (1 + ∑ i, c i p) ^ (m + 1))
    ((measurable_const.add (Finset.measurable_fun_sum _ fun i _ => hc i)).pow_const _)]
  have hinner (r : Reproduction) :
      (∫⁻ f, (1 + ∑ i, c i (r, f)) ^ (m + 1) ∂(Measure.pi fun _ : Fin d => fieldLaw R)) ≤
        ∑ i : Fin d, G (x + r.2 i.val) + momentConstant d m *
          (1 + ∑ i : Fin d, Mm (x + r.2 i.val) +
            ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
              Mm (x + r.2 i.val) * M₁ (x + r.2 i'.val)) := by
    let g (i : Fin d) := C (x + r.2 i.val)
    have hg (i : Fin d) : Measurable (g i) := hmC.comp (measurable_const.prodMk measurable_id)
    have hgi (i : Fin d) : Measurable (fun f : Fin d → ReproductionField => g i (f i)) :=
      (hg i).comp (measurable_pi_apply i)
    change (∫⁻ f, (1 + ∑ i, g i (f i)) ^ (m + 1)
      ∂(Measure.pi fun _ : Fin d => fieldLaw R)) ≤ _
    have hmarg (i : Fin d) (k : ℕ) :
        (∫⁻ f, g i (f i) ^ k ∂(Measure.pi fun _ : Fin d => fieldLaw R)) =
          ∫⁻ ω, g i ω ^ k ∂fieldLaw R := by
      rw [← lintegral_map ((hg i).pow_const k) (measurable_pi_apply i),
        (measurePreserving_eval (fun _ : Fin d => fieldLaw R) i).map_eq]
    have hA : Measurable (fun f : Fin d → ReproductionField => ∑ i, g i (f i) ^ (m + 1)) :=
      Finset.measurable_fun_sum _ fun i _ => (hgi i).pow_const _
    have hB : Measurable (fun f : Fin d → ReproductionField => ∑ i, g i (f i) ^ m) :=
      Finset.measurable_fun_sum _ fun i _ => (hgi i).pow_const _
    have hgg (i i' : Fin d) : Measurable (fun f : Fin d → ReproductionField =>
        g i (f i) ^ m * g i' (f i')) := ((hgi i).pow_const m).mul (hgi i')
    have hgs (i : Fin d) : Measurable (fun f : Fin d → ReproductionField =>
        ∑ i' ∈ Finset.univ.erase i, g i (f i) ^ m * g i' (f i')) :=
      Finset.measurable_fun_sum _ fun i' _ => hgg i i'
    have hX : Measurable (fun f : Fin d → ReproductionField =>
        ∑ i, ∑ i' ∈ Finset.univ.erase i, g i (f i) ^ m * g i' (f i')) :=
      Finset.measurable_fun_sum _ fun i _ => hgs i
    have hIA : (∫⁻ f, ∑ i, g i (f i) ^ (m + 1) ∂(Measure.pi fun _ : Fin d => fieldLaw R)) ≤
        ∑ i : Fin d, G (x + r.2 i.val) := by
      rw [lintegral_finsetSum _ (fun i _ => (hgi i).pow_const _)]
      exact Finset.sum_le_sum fun i _ => (hmarg i (m + 1)).trans_le (ih _)
    have hIB : (∫⁻ f, ∑ i, g i (f i) ^ m ∂(Measure.pi fun _ : Fin d => fieldLaw R)) ≤
        ∑ i : Fin d, Mm (x + r.2 i.val) := by
      rw [lintegral_finsetSum _ (fun i _ => (hgi i).pow_const _)]
      exact Finset.sum_le_sum fun i _ => (hmarg i m).trans_le (hmom _)
    have hIX : (∫⁻ f, ∑ i, ∑ i' ∈ Finset.univ.erase i, g i (f i) ^ m * g i' (f i')
        ∂(Measure.pi fun _ : Fin d => fieldLaw R)) ≤
        ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i, Mm (x + r.2 i.val) * M₁ (x + r.2 i'.val) := by
      rw [lintegral_finsetSum _ (fun i _ => hgs i)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [lintegral_finsetSum _ (fun i' _ => hgg i i')]
      refine Finset.sum_le_sum fun i' hi' => ?_
      have hp := lintegral_pi_pair (fieldLaw R) (Finset.ne_of_mem_erase hi').symm
        (f := fun ω => g i ω ^ m) (g := g i') ((hg i).pow_const m) (hg i')
      rw [hp]
      exact mul_le_mul' (hmom _) (h₁ _)
    calc (∫⁻ f, (1 + ∑ i, g i (f i)) ^ (m + 1) ∂(Measure.pi fun _ : Fin d => fieldLaw R))
        ≤ ∫⁻ f, ((∑ i, g i (f i) ^ (m + 1)) + momentConstant d m * (1 + ∑ i, g i (f i) ^ m +
            ∑ i, ∑ i' ∈ Finset.univ.erase i, g i (f i) ^ m * g i' (f i')))
            ∂(Measure.pi fun _ : Fin d => fieldLaw R) :=
          lintegral_mono fun f => one_add_sum_pow_le d m hm (fun i => g i (f i))
      _ = (∫⁻ f, ∑ i, g i (f i) ^ (m + 1) ∂(Measure.pi fun _ : Fin d => fieldLaw R)) +
            momentConstant d m * (1 + (∫⁻ f, ∑ i, g i (f i) ^ m
              ∂(Measure.pi fun _ : Fin d => fieldLaw R)) +
            ∫⁻ f, ∑ i, ∑ i' ∈ Finset.univ.erase i, g i (f i) ^ m * g i' (f i')
              ∂(Measure.pi fun _ : Fin d => fieldLaw R)) := by
          have hYm : Measurable (fun f : Fin d → ReproductionField => 1 + ∑ i, g i (f i) ^ m +
              ∑ i, ∑ i' ∈ Finset.univ.erase i, g i (f i) ^ m * g i' (f i')) :=
            (measurable_const.add hB).add hX
          have h1B : Measurable (fun f : Fin d → ReproductionField =>
              1 + ∑ i, g i (f i) ^ m) := measurable_const.add hB
          rw [lintegral_add_left hA, lintegral_const_mul _ hYm, lintegral_add_left h1B,
            lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ _ := add_le_add hIA (mul_le_mul_right (add_le_add (add_le_add le_rfl hIB) hIX) _)
  refine (lintegral_mono hinner).trans ?_
  have hGs : Measurable (fun r : Reproduction => ∑ i : Fin d, G (x + r.2 i.val)) :=
    Finset.measurable_fun_sum _ fun i _ => hG.comp (by fun_prop)
  have hMs : Measurable (fun r : Reproduction => ∑ i : Fin d, Mm (x + r.2 i.val)) :=
    Finset.measurable_fun_sum _ fun i _ => hMm.comp (by fun_prop)
  have hXs : Measurable (fun r : Reproduction => ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
      Mm (x + r.2 i.val) * M₁ (x + r.2 i'.val)) :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun i' _ =>
      (hMm.comp (by fun_prop)).mul (hM₁.comp (by fun_prop))
  have hYs : Measurable (fun r : Reproduction => 1 + ∑ i : Fin d, Mm (x + r.2 i.val) +
      ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i, Mm (x + r.2 i.val) * M₁ (x + r.2 i'.val)) :=
    (measurable_const.add hMs).add hXs
  have h1s : Measurable (fun r : Reproduction => 1 + ∑ i : Fin d, Mm (x + r.2 i.val)) :=
    measurable_const.add hMs
  rw [lintegral_add_left hGs, lintegral_const_mul _ hYs,
    lintegral_add_left h1s, lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one, lintegral_root_sum hR x hG,
    lintegral_root_sum hR x hMm]

/-- A supersolution absorbing the lower-moment terms bounds the `(m + 1)`-st moments of the
truncated numbers of particles whose ancestral path stays in a box. -/
theorem lintegral_exitCount_pow_le {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {A : Set ℝ}
    (hmeas : ∀ n, Measurable (fun p : ℝ × ReproductionField => exitCount A A n p.1 p.2))
    {m : ℕ} (hm : m ≠ 0) {M₁ Mm G : ℝ → ℝ≥0∞} (hM₁ : Measurable M₁) (hMm : Measurable Mm)
    (hG : Measurable G)
    (h₁ : ∀ n z, (∫⁻ ω, exitCount A A n z ω ∂fieldLaw R) ≤ M₁ z)
    (hmom : ∀ n z, (∫⁻ ω, exitCount A A n z ω ^ m ∂fieldLaw R) ≤ Mm z)
    (hstep : ∀ x ∈ A, (∫⁻ u, G (x + u) ∂intensity R) + momentConstant d m *
      (1 + (∫⁻ u, Mm (x + u) ∂intensity R) +
        ∫⁻ r, ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
          Mm (x + r.2 i.val) * M₁ (x + r.2 i'.val) ∂R) ≤ G x)
    (n : ℕ) (x : ℝ) :
    (∫⁻ ω, exitCount A A n x ω ^ (m + 1) ∂fieldLaw R) ≤ G x := by
  by_cases hx : x ∈ A
  · induction n generalizing x with
    | zero =>
      simp only [exitCount_zero, hx, ↓reduceIte, one_pow, lintegral_const, measure_univ, mul_one]
      refine le_trans ?_ (le_trans le_add_self (hstep x hx))
      calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
        _ ≤ _ := mul_le_mul' (one_le_momentConstant d m) (le_add_right (le_add_right le_rfl))
    | succ n ih =>
      have hC : (fun ω => exitCount A A (n + 1) x ω ^ (m + 1)) =ᵐ[fieldLaw R] fun ω =>
          (1 + ∑ i : Fin d, exitCount A A n (x + (ω []).2 i.val)
            (subfield ω (i.val + 1))) ^ (m + 1) := by
        filter_upwards [ae_forall_count_eq R d hR] with ω hω
        simp [exitCount_succ_of_count (hω []), hx]
      have ih' : ∀ z, (∫⁻ ω, exitCount A A n z ω ^ (m + 1) ∂fieldLaw R) ≤ G z := by
        intro z
        by_cases hz : z ∈ A
        · exact ih z hz
        · simp [exitCount_self_eq_zero hz, zero_pow (Nat.succ_ne_zero m)]
      rw [lintegral_congr_ae hC]
      exact (lintegral_children_pow_le hR (hmeas n) hm hM₁ hMm hG (h₁ n) (hmom n) ih' x).trans
        (hstep x hx)
  · simp [exitCount_self_eq_zero hx, zero_pow (Nat.succ_ne_zero m)]

/-- Monotone convergence for powers of the exit counts. -/
theorem lintegral_tsum_exit_pow_le {μ : Measure ReproductionField} (box exit : Set ℝ) (x : ℝ)
    (j : ℕ) {b : ℝ≥0∞} (hm : ∀ n, Measurable (exitCount box exit n x))
    (hb : ∀ n, (∫⁻ ω, exitCount box exit n x ω ^ j ∂μ) ≤ b) :
    (∫⁻ ω, (∑' n, ((testedGeneration ω (ExitAt box exit x ω) n).card : ℝ≥0∞)) ^ j ∂μ) ≤
      b := by
  simp_rw [← iSup_exitCount, ENNReal.iSup_pow]
  rw [lintegral_iSup (fun n => (hm n).pow_const j)
    (fun _ _ hnm ω => pow_le_pow_left' (exitCount_mono box exit x ω hnm) j)]
  exact iSup_le hb

/-! ## Surviving particles without an upper exit -/

/-- Without an exit above `L`, every surviving particle has its whole ancestral path in
`[0, L)`. -/
private theorem totalSurvivingProgeny_le_of_forall_eq_empty (L x : ℝ) (ω : ReproductionField)
    (hH : ∀ n, testedGeneration ω (ExitAt (Ico 0 L) (Ici L) x ω) n = ∅) :
    totalSurvivingProgeny x ω ≤
      ∑' n, ((testedGeneration ω (ExitAt (Ico 0 L) (Ico 0 L) x ω) n).card : ℝ≥0∞) := by
  unfold totalSurvivingProgeny
  refine ENNReal.tsum_le_tsum fun n => ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro u hu
  obtain ⟨hgen, hsurv⟩ := (mem_survivingGeneration x ω n u).mp hu
  have hlt : ∀ k, k ≤ u.length → position x ω (u.take k) < L := by
    by_contra hcon
    push Not at hcon
    let P : ℕ → Prop := fun k => k ≤ u.length ∧ L ≤ position x ω (u.take k)
    have hex : ∃ k, P k := hcon
    have hk₀ : P (Nat.find hex) := Nat.find_spec hex
    have hmem : u.take (Nat.find hex) ∈
        testedGeneration ω (ExitAt (Ico 0 L) (Ici L) x ω) (Nat.find hex) := by
      rw [testedGeneration, Finset.mem_filter]
      refine ⟨generation_take hgen hk₀.1, ?_, hk₀.2⟩
      intro k hk
      have hklen : k < Nat.find hex := by
        simpa [List.length_take, hk₀.1] using hk
      rw [List.take_take, min_eq_left hklen.le]
      refine ⟨hsurv ⟨k, by omega⟩, ?_⟩
      by_contra hge
      push Not at hge
      exact Nat.find_min hex hklen ⟨by omega, hge⟩
    rw [hH (Nat.find hex)] at hmem
    simp at hmem
  rw [testedGeneration, Finset.mem_filter]
  refine ⟨hgen, fun k hk => ⟨hsurv ⟨k, by omega⟩, hlt k hk.le⟩, ?_⟩
  have h0 := hsurv ⟨u.length, by omega⟩
  have h1 := hlt u.length le_rfl
  simp only [List.take_length] at h0 h1
  exact ⟨h0, h1⟩

/-- A strict tail of the total surviving progeny needs an exit above `L` or a strict tail of the
number of particles staying in `[0, L)`. -/
theorem setOf_lt_totalSurvivingProgeny_subset (L x : ℝ) (n : ℕ) :
    {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω} ⊆
      {ω | (1 : ℝ≥0∞) ≤
        ∑' k, ((testedGeneration ω (ExitAt (Ico 0 L) (Ici L) x ω) k).card : ℝ≥0∞)} ∪
      {ω | (n : ℝ≥0∞) <
        ∑' k, ((testedGeneration ω (ExitAt (Ico 0 L) (Ico 0 L) x ω) k).card : ℝ≥0∞)} := by
  intro ω hω
  by_cases hH : ∀ k, testedGeneration ω (ExitAt (Ico 0 L) (Ici L) x ω) k = ∅
  · right
    exact lt_of_lt_of_le hω (totalSurvivingProgeny_le_of_forall_eq_empty L x ω hH)
  · left
    push Not at hH
    obtain ⟨k, hk⟩ := hH
    have hpos : (1 : ℝ≥0∞) ≤
        ((testedGeneration ω (ExitAt (Ico 0 L) (Ici L) x ω) k).card : ℝ≥0∞) := by
      have h := Finset.card_pos.mpr hk
      exact_mod_cast h
    exact hpos.trans (ENNReal.le_tsum (f := fun k =>
      ((testedGeneration ω (ExitAt (Ico 0 L) (Ici L) x ω) k).card : ℝ≥0∞)) k)

end BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAux
