/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAuxTree
public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxExitBase

/-!
# Weighted exit sums of a branching random walk with deterministic litters

Implementation helpers for the subcritical fixed-start AHZ asymptotic. For a box and a disjoint
exit set, the weighted exit sum through depth `n` adds a weight `w(V(u))` over the exits `u` of
generation at most `n` (every strict ancestor in the box, the vertex in the exit set). It obeys the
root recursion `S_{n+1}(x) = 1_{exit}(x) w(x) + 1_{box}(x) Σ_j S_n(x + X_j)`. With deterministic
litters this gives a supersolution upper bound for its mean, and a harmonic lower bound with a
geometrically small remainder ([AidekonHuZindy2013], proofs of Proposition 3 and Lemma 19, in the
analytic form). The splitting and exit-predicate helpers are private versions of the
corresponding helpers in `SubcriticalProgenyEstimatesAuxTree`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite SubcriticalProgenyEstimatesAux

/-! ## Copied helpers -/

-- Copied from `SubcriticalProgenyEstimatesAux.cons_mem_generation_iff` (private there).
private theorem cons_mem_generation_iff' (ω : ReproductionField) (j : ℕ) (u : Address) (n : ℕ) :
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

-- Copied from `SubcriticalProgenyEstimatesAux.eq_biUnion_image_cons` (private there).
private theorem eq_biUnion_image_cons' (ω : ReproductionField) (n : ℕ) (S : Finset Address)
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
    rw [cons_mem_generation_iff']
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

-- Copied from `SubcriticalProgenyEstimatesAux.exitAt_cons` (private there).
private theorem exitAt_cons' (box exit : Set ℝ) (x : ℝ) (ω : ReproductionField) (j : ℕ)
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

-- Copied from `SubcriticalProgenyEstimatesAux.ae_forall_count_eq` (private there).
private theorem ae_forall_count_eq' (R : Measure Reproduction) [IsProbabilityMeasure R] (d : ℕ)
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

-- Copied from `SubcriticalProgenyEstimatesAux.ae_root_count` (private there).
private theorem ae_root_count' {R : Measure Reproduction} {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) : ∀ᵐ r ∂R, r.1 = d := by
  have hs : MeasurableSet {k : ℕ | k = d} := measurableSet_singleton _
  rw [← ae_map_iff measurable_fst.aemeasurable hs, hR, ae_dirac_iff hs]

-- Copied from `SubcriticalProgenyEstimatesAux.lintegral_splitField` (private there).
private theorem lintegral_splitField' {R : Measure Reproduction} [IsProbabilityMeasure R]
    {d : ℕ} (hR : R.map Prod.fst = Measure.dirac d)
    {F : Reproduction × (Fin d → ReproductionField) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, F (ω [], fun i : Fin d => subfield ω (i.val + 1)) ∂fieldLaw R) =
      ∫⁻ r, ∫⁻ f, F (r, f) ∂(Measure.pi fun _ : Fin d => fieldLaw R) ∂R := by
  have hP : (fieldLaw R).restrict {ω | (ω []).1 = d} = fieldLaw R :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_forall_count_eq' R d hR).mono fun ω hω => hω [])
  have hR' : R.restrict {r | r.1 = d} = R := by
    apply Measure.restrict_eq_self_of_ae_mem
    change ∀ᵐ r ∂R, r.1 = d
    exact ae_root_count' hR
  have hsplit : Measurable (fun ω : ReproductionField =>
      (ω [], fun i : Fin d => subfield ω (i.val + 1))) :=
    (measurable_pi_apply []).prodMk (Measurable.of_eval fun i => measurable_subfield (i.val + 1))
  have hmap := fieldLaw_restrict_root R d
  rw [hP, hR'] at hmap
  rw [← lintegral_map hF hsplit, hmap, lintegral_prod _ hF.aemeasurable]

-- Copied from `SubcriticalProgenyEstimatesAux.lintegral_children_sum` (private there).
private theorem lintegral_children_sum' {R : Measure Reproduction} [IsProbabilityMeasure R]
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
      lintegral_splitField' hR hF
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

-- Copied from `SubcriticalProgenyEstimatesAux.measurable_position_joint` (private there).
private theorem measurable_position_joint' (u : Address) :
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

-- Copied from `SubcriticalProgenyEstimatesAux.measurableSet_exitAt` (private there).
private theorem measurableSet_exitAt' {box exit : Set ℝ} (hbox : MeasurableSet box)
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
  exact (MeasurableSet.iInter fun k => hbox.preimage (measurable_position_joint' _)).inter
    (hexit.preimage (measurable_position_joint' u))

-- Copied from `SubcriticalProgenyEstimatesAux.measurable_testedGeneration` (private there).
private theorem measurable_testedGeneration' (T : ℝ × ReproductionField → Address → Prop)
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

/-! ## Weighted exit sums -/

/-- The weighted exit sum through depth `n`: `Σ_{k ≤ n} Σ_u w(V(u))` over the exits `u` of
generation `k` (every strict ancestor in `box`, the vertex in `exit`). -/
def wExitSum (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (n : ℕ) (x : ℝ) (ω : ReproductionField) :
    ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n + 1), ∑ u ∈ testedGeneration ω (ExitAt box exit x ω) k,
    w (position x ω u)

private theorem sum_testedGeneration_zero (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (x : ℝ)
    (ω : ReproductionField) :
    (∑ u ∈ testedGeneration ω (ExitAt box exit x ω) 0, w (position x ω u)) =
      if x ∈ exit then w x else 0 := by
  by_cases hx : x ∈ exit <;> simp [testedGeneration, generation, ExitAt,
    Finset.filter_singleton, hx]

private theorem sum_testedGeneration_succ (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (x : ℝ)
    (ω : ReproductionField) (k : ℕ) :
    (∑ u ∈ testedGeneration ω (ExitAt box exit x ω) (k + 1), w (position x ω u)) =
      if x ∈ box then ∑ j ∈ Finset.range (ω []).1,
        ∑ v ∈ testedGeneration (subfield ω (j + 1))
          (ExitAt box exit (x + (ω []).2 j) (subfield ω (j + 1))) k,
          w (position (x + (ω []).2 j) (subfield ω (j + 1)) v)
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

/-- The weighted exit sum at depth zero. -/
theorem wExitSum_zero (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (x : ℝ) (ω : ReproductionField) :
    wExitSum box exit w 0 x ω = if x ∈ exit then w x else 0 := by
  rw [wExitSum, Finset.sum_range_one, sum_testedGeneration_zero]

/-- The root recursion of the weighted exit sum. -/
private theorem wExitSum_succ (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (n : ℕ) (x : ℝ)
    (ω : ReproductionField) :
    wExitSum box exit w (n + 1) x ω = (if x ∈ exit then w x else 0) +
      if x ∈ box then ∑ j ∈ Finset.range (ω []).1,
        wExitSum box exit w n (x + (ω []).2 j) (subfield ω (j + 1)) else 0 := by
  unfold wExitSum
  rw [Finset.sum_range_succ', sum_testedGeneration_zero, add_comm]
  simp_rw [sum_testedGeneration_succ]
  by_cases hb : x ∈ box
  · simp only [hb, ↓reduceIte]
    rw [Finset.sum_comm]
  · simp [hb]

/-- The root recursion for a root litter of size `d`, as a sum over `Fin d`. -/
theorem wExitSum_succ_of_count {box exit : Set ℝ} {w : ℝ → ℝ≥0∞} {n : ℕ} {x : ℝ}
    {ω : ReproductionField} {d : ℕ} (hω : (ω []).1 = d) :
    wExitSum box exit w (n + 1) x ω = (if x ∈ exit then w x else 0) + if x ∈ box then
      ∑ i : Fin d, wExitSum box exit w n (x + (ω []).2 i.val) (subfield ω (i.val + 1))
      else 0 := by
  rw [wExitSum_succ, hω, Fin.sum_univ_eq_sum_range
    (fun j => wExitSum box exit w n (x + (ω []).2 j) (subfield ω (j + 1)))]

/-- The weighted exit sums are monotone in the depth. -/
theorem wExitSum_mono (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (x : ℝ) (ω : ReproductionField) :
    Monotone fun n => wExitSum box exit w n x ω := by
  intro n m hnm
  unfold wExitSum
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hnm))

/-- The weighted exit sums increase to the full weighted exit sum. -/
theorem iSup_wExitSum (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (x : ℝ) (ω : ReproductionField) :
    (⨆ n, wExitSum box exit w n x ω) =
      ∑' n, ∑ u ∈ testedGeneration ω (ExitAt box exit x ω) n, w (position x ω u) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm (iSup_le fun n => le_iSup
    (fun m => ∑ k ∈ Finset.range m,
      ∑ u ∈ testedGeneration ω (ExitAt box exit x ω) k, w (position x ω u)) (n + 1)) ?_
  refine iSup_le fun n => ?_
  cases n with
  | zero => simp
  | succ n => exact le_iSup (fun n => wExitSum box exit w n x ω) n

/-- The weighted exit sums are jointly measurable in the start and the field. -/
theorem measurable_wExitSum {box exit : Set ℝ} (hbox : MeasurableSet box)
    (hexit : MeasurableSet exit) {w : ℝ → ℝ≥0∞} (hw : Measurable w) (n : ℕ) :
    Measurable (fun p : ℝ × ReproductionField => wExitSum box exit w n p.1 p.2) := by
  unfold wExitSum
  refine Finset.measurable_fun_sum _ fun k _ => ?_
  have hT := measurable_testedGeneration' (fun p u => ExitAt box exit p.1 p.2 u)
    (measurableSet_exitAt' hbox hexit) k
  have heq : (fun p : ℝ × ReproductionField =>
      ∑ u ∈ testedGeneration p.2 (ExitAt box exit p.1 p.2) k, w (position p.1 p.2 u)) =
      fun p => ∑' u : Address, (↑(testedGeneration p.2 (ExitAt box exit p.1 p.2) k) :
        Set Address).indicator (fun u => w (position p.1 p.2 u)) u := by
    funext p
    exact sum_eq_tsum_indicator _ _
  rw [heq]
  refine Measurable.tsum fun u => ?_
  have hmem : MeasurableSet {p : ℝ × ReproductionField |
      u ∈ testedGeneration p.2 (ExitAt box exit p.1 p.2) k} :=
    (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage hT
  have hf : Measurable (fun p : ℝ × ReproductionField => w (position p.1 p.2 u)) :=
    hw.comp (measurable_position_joint' u)
  have h2 : (fun p : ℝ × ReproductionField => (↑(testedGeneration p.2
      (ExitAt box exit p.1 p.2) k) : Set Address).indicator (fun u => w (position p.1 p.2 u)) u) =
      {p : ℝ × ReproductionField | u ∈ testedGeneration p.2 (ExitAt box exit p.1 p.2) k}.indicator
        (fun p => w (position p.1 p.2 u)) := by
    funext p
    by_cases hp : u ∈ testedGeneration p.2 (ExitAt box exit p.1 p.2) k
    · rw [Set.indicator_of_mem (by exact_mod_cast hp), Set.indicator_of_mem (by exact hp)]
    · rw [Set.indicator_of_notMem (by exact_mod_cast hp), Set.indicator_of_notMem (by exact hp)]
  rw [h2]
  exact hf.indicator hmem

/-! ## Mean recursions -/

/-- The mean of the weighted exit sum obeys the one-step recursion against the intensity. -/
theorem lintegral_wExitSum_succ {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {box exit : Set ℝ} (hbox : MeasurableSet box)
    (hexit : MeasurableSet exit) {w : ℝ → ℝ≥0∞} (hw : Measurable w) (n : ℕ) (x : ℝ) :
    (∫⁻ ω, wExitSum box exit w (n + 1) x ω ∂fieldLaw R) =
      (if x ∈ exit then w x else 0) + if x ∈ box then
        ∫⁻ u, (∫⁻ ω, wExitSum box exit w n (x + u) ω ∂fieldLaw R) ∂intensity R else 0 := by
  have hm := measurable_wExitSum hbox hexit hw n
  have hC : (fun ω => wExitSum box exit w (n + 1) x ω) =ᵐ[fieldLaw R] fun ω =>
      (if x ∈ exit then w x else 0) + if x ∈ box then
        ∑ i : Fin d, wExitSum box exit w n (x + (ω []).2 i.val) (subfield ω (i.val + 1))
        else 0 := by
    filter_upwards [ae_forall_count_eq' R d hR] with ω hω
    exact wExitSum_succ_of_count (hω [])
  rw [lintegral_congr_ae hC]
  have hG : Measurable (fun y : ℝ => ∫⁻ ω, wExitSum box exit w n y ω ∂fieldLaw R) :=
    hm.lintegral_prod_right'
  by_cases hb : x ∈ box
  · simp only [hb, ↓reduceIte]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_children_sum' hR hm x, lintegral_root_sum hR x hG]
  · simp only [hb, ↓reduceIte, add_zero, lintegral_const, measure_univ, mul_one]

/-- A supersolution of the one-step intensity operator on the box that dominates the weight on the
exit set bounds the means of the weighted exit sums. -/
theorem lintegral_wExitSum_le {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {box exit : Set ℝ} (hbox : MeasurableSet box)
    (hexit : MeasurableSet exit) {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {F : ℝ → ℝ≥0∞} (hexitF : ∀ y ∈ exit, w y ≤ F y)
    (hstep : ∀ y ∈ box, (∫⁻ u, F (y + u) ∂intensity R) ≤ F y)
    (hboth : ∀ y ∈ box, y ∈ exit → w y + F y ≤ F y) (n : ℕ) (x : ℝ) :
    (∫⁻ ω, wExitSum box exit w n x ω ∂fieldLaw R) ≤ F x := by
  induction n generalizing x with
  | zero =>
    simp only [wExitSum_zero, lintegral_const, measure_univ, mul_one]
    split_ifs with hx
    · exact hexitF x hx
    · exact zero_le
  | succ n ih =>
    rw [lintegral_wExitSum_succ hR hbox hexit hw n x]
    have hint : (∫⁻ u, (∫⁻ ω, wExitSum box exit w n (x + u) ω ∂fieldLaw R) ∂intensity R) ≤
        ∫⁻ u, F (x + u) ∂intensity R := lintegral_mono fun u => ih (x + u)
    by_cases hb : x ∈ box
    · by_cases he : x ∈ exit
      · simp only [hb, he, ↓reduceIte]
        exact (add_le_add le_rfl (hint.trans (hstep x hb))).trans (hboth x hb he)
      · simp only [hb, he, ↓reduceIte, zero_add]
        exact hint.trans (hstep x hb)
    · by_cases he : x ∈ exit
      · simp only [hb, he, ↓reduceIte, add_zero]
        exact hexitF x he
      · simp only [hb, he, ↓reduceIte, add_zero]
        exact zero_le

/-- A subharmonic function on the box, vanishing outside the box and the exit set, bounded by
the weight on the exit set and by `B` on the box, where `B` contracts by `q` under the one-step
intensity operator, is at most the mean of the weighted exit sum through depth `n` plus
`q^n B`. -/
theorem le_lintegral_wExitSum_add {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {box exit : Set ℝ} (hbox : MeasurableSet box)
    (hexit : MeasurableSet exit) {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {F B : ℝ → ℝ≥0∞} {q : ℝ≥0∞} (hq : q ≠ ⊤) (hexitF : ∀ y ∈ exit, F y ≤ w y)
    (hout : ∀ y, y ∉ box → y ∉ exit → F y = 0)
    (hharm : ∀ y ∈ box, F y ≤ ∫⁻ u, F (y + u) ∂intensity R)
    (hFB : ∀ y ∈ box, F y ≤ B y) (hBstep : ∀ y, (∫⁻ u, B (y + u) ∂intensity R) ≤ q * B y)
    (n : ℕ) (x : ℝ) :
    F x ≤ (∫⁻ ω, wExitSum box exit w n x ω ∂fieldLaw R) + q ^ n * B x := by
  induction n generalizing x with
  | zero =>
    simp only [wExitSum_zero, lintegral_const, measure_univ, mul_one, pow_zero, one_mul]
    by_cases hb : x ∈ box
    · exact (hFB x hb).trans le_add_self
    · by_cases he : x ∈ exit
      · simp only [he, ↓reduceIte]
        exact (hexitF x he).trans le_self_add
      · simp only [he, ↓reduceIte, zero_add, hout x hb he]
        exact zero_le
  | succ n ih =>
    rw [lintegral_wExitSum_succ hR hbox hexit hw n x]
    by_cases hb : x ∈ box
    · have hGm : Measurable (fun u => ∫⁻ ω, wExitSum box exit w n (x + u) ω ∂fieldLaw R) :=
        (measurable_wExitSum hbox hexit hw n).lintegral_prod_right'.comp
          (measurable_const.add measurable_id)
      calc F x ≤ ∫⁻ u, F (x + u) ∂intensity R := hharm x hb
        _ ≤ ∫⁻ u, ((∫⁻ ω, wExitSum box exit w n (x + u) ω ∂fieldLaw R) + q ^ n * B (x + u))
            ∂intensity R := lintegral_mono fun u => ih (x + u)
        _ = (∫⁻ u, (∫⁻ ω, wExitSum box exit w n (x + u) ω ∂fieldLaw R) ∂intensity R) +
            ∫⁻ u, q ^ n * B (x + u) ∂intensity R := lintegral_add_left hGm _
        _ = (∫⁻ u, (∫⁻ ω, wExitSum box exit w n (x + u) ω ∂fieldLaw R) ∂intensity R) +
            q ^ n * ∫⁻ u, B (x + u) ∂intensity R := by
            rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hq)]
        _ ≤ (∫⁻ u, (∫⁻ ω, wExitSum box exit w n (x + u) ω ∂fieldLaw R) ∂intensity R) +
            q ^ n * (q * B x) := add_le_add le_rfl (mul_le_mul_right (hBstep x) _)
        _ ≤ ((if x ∈ exit then w x else 0) + if x ∈ box then
              ∫⁻ u, (∫⁻ ω, wExitSum box exit w n (x + u) ω ∂fieldLaw R) ∂intensity R
              else 0) + q ^ (n + 1) * B x := by
            rw [ite_eq_left hb, pow_succ, mul_assoc]
            exact add_le_add le_add_self le_rfl
    · by_cases he : x ∈ exit
      · simp only [hb, he, ↓reduceIte, add_zero]
        exact (hexitF x he).trans le_self_add
      · simp only [hout x hb he]
        exact zero_le

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
