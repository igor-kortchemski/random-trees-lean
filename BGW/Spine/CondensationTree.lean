/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.ExtendedTree
public import BGW.LocallyFinite.NongenericInvariance
public import BGW.LocallyFinite.SizeConditioning
public import BGW.Spine.Construction
public import BGW.Spine.SizeBias
public import Mathlib.Probability.Distributions.Geometric
public import BGW.Spine.FiniteGeneration
public import BGW.Spine.OneEnded
import BGW.Spine.CondensationTreeAuxBridge

/-!
# The subcritical condensation tree

The geometric spine, size-biased ordered steps, independent BGW branches, and extended-tree law
used for the local limit of size-conditioned subcritical non-generic BGW trees.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open BGW BGW.LocallyFinite
open scoped ENNReal BigOperators Topology

namespace BGW.Spine


/-- The depth law `P(S-1=i)=(1-m)m^i`; it is `dirac 0` at `m=0`. -/
def spineDepthLaw (m : ℝ) (hm : 0 ≤ m) (hm1 : m < 1) : Measure ℕ :=
  geometricMeasure ⟨1 - m, by constructor <;> linarith⟩

/-- The geometric atom at depth `i`, including `i=0`. -/
theorem spineDepthLaw_apply (m : ℝ) (hm : 0 ≤ m) (hm1 : m < 1) (i : ℕ) :
    spineDepthLaw m hm hm1 {i} = ENNReal.ofReal ((1 - m) * m ^ i) := by
  have hp : (⟨1 - m, by constructor <;> linarith⟩ : unitInterval) ≠ 0 := by
    intro h
    have hv := congrArg Subtype.val h
    dsimp at hv
    linarith
  rw [spineDepthLaw, geometricMeasure_singleton hp]
  congr 1
  simp
  ring


/-- The number of off-spine children, distributed as `ζ*-1`; zero is allowed. -/
def offSpineDegreeLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) : PMF ℕ :=
  (sizeBiased μ hm0 hmfin).map (fun k => k - 1)

/-- The off-spine degree has atom `P(ζ*-1=k)=P(ζ*=k+1)`. -/
theorem offSpineDegreeLaw_apply (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) (k : ℕ) :
    offSpineDegreeLaw μ hm0 hmfin k =
      ((k + 1 : ℕ) : ℝ≥0∞) * μ {k + 1} / offspringMean μ := by
  classical
  rw [offSpineDegreeLaw, PMF.map_apply]
  rw [tsum_eq_single (k + 1)]
  · simp [sizeBiased_apply]
  · intro b hb
    by_cases hb0 : b = 0
    · subst b
      simp [sizeBiased_apply]
    · have hne : k ≠ b - 1 := by omega
      rw [ite_eq_right hne]


/-- Uniform left allocation on `0,…,k`, represented by a PMF on `ℕ`. -/
def leftAllocationLaw (k : ℕ) : PMF ℕ :=
  (PMF.ofFintype (fun _ : Fin (k + 1) => ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by simp) (by simp))).map Fin.val

/-- The left-allocation atom is `(k+1)⁻¹` exactly on `0,…,k`. -/
theorem leftAllocationLaw_apply (k j : ℕ) :
    leftAllocationLaw k j = if j ≤ k then ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  by_cases hj : j ≤ k
  · let jf : Fin (k + 1) := ⟨j, by omega⟩
    rw [leftAllocationLaw, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single jf]
    · simp [jf, hj]
    · intro b hb hne
      have hv : b.val ≠ j := by
        intro h
        apply hne
        apply Fin.ext
        simpa [jf] using h
      simp [Ne.symm hv]
    · simp
  · rw [leftAllocationLaw, PMF.map_apply, ite_eq_right hj]
    apply ENNReal.tsum_eq_zero.mpr
    intro b
    have hne : b.val ≠ j := by omega
    rw [ite_eq_right (Ne.symm hne)]


/-- Joint law obtained by shifting the size-biased degree and spine-child law. -/
def degreeLeftLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) : PMF (ℕ × ℕ) :=
  (spineStepLaw μ hm0 hmfin).map (fun p => (p.1.1 - 1, p.1.2 - 1))

/-- The shifted pair law is exactly the map of the `spineStepLaw`. -/
theorem degreeLeftLaw_eq_map_spineStepLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    degreeLeftLaw μ hm0 hmfin =
      (spineStepLaw μ hm0 hmfin).map (fun p => (p.1.1 - 1, p.1.2 - 1)) := by
  rfl


/-- The degree marginal is `ζ*-1`; the left count is not averaged into this law. -/
theorem degreeLeftLaw_map_fst (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    (degreeLeftLaw μ hm0 hmfin).map Prod.fst = offSpineDegreeLaw μ hm0 hmfin := by
  classical
  rw [degreeLeftLaw, PMF.map_comp, offSpineDegreeLaw, ← spineStepLaw_map_fst,
    PMF.map_comp]
  rfl


/-- Conditional on `k`, the left coordinate is uniform on `0,…,k`. -/
theorem degreeLeftLaw_cond_snd (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (k : ℕ) (hk : offSpineDegreeLaw μ hm0 hmfin k ≠ 0) :
    (ProbabilityTheory.cond (degreeLeftLaw μ hm0 hmfin).toMeasure {p | p.1 = k}).map
      Prod.snd = (leftAllocationLaw k).toMeasure := by
  classical
  rw [Measure.ext_iff_singleton]
  intro j
  rw [Measure.map_apply measurable_snd (measurableSet_singleton j),
    ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]
  have hdeg : (degreeLeftLaw μ hm0 hmfin).toMeasure {p | p.1 = k} =
      ((k + 1 : ℕ) : ℝ≥0∞) * μ {k + 1} / offspringMean μ := by
    have hm := congrArg (fun q : PMF ℕ => q.toMeasure {k})
      (degreeLeftLaw_map_fst μ hm0 hmfin)
    rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
      (measurableSet_singleton k), PMF.toMeasure_apply_singleton _ _
      (measurableSet_singleton k)] at hm
    have hset : Prod.fst ⁻¹' ({k} : Set ℕ) = {p : ℕ × ℕ | p.1 = k} := by
      ext p
      simp
    rw [hset] at hm
    calc
      (degreeLeftLaw μ hm0 hmfin).toMeasure {p | p.1 = k} =
          offSpineDegreeLaw μ hm0 hmfin k := by simpa using hm
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * μ {k + 1} / offspringMean μ :=
        offSpineDegreeLaw_apply μ hm0 hmfin k
  have hjoint : (degreeLeftLaw μ hm0 hmfin).toMeasure
      ({p | p.1 = k} ∩ Prod.snd ⁻¹' {j}) =
        if j ≤ k then μ {k + 1} / offspringMean μ else 0 := by
    rw [degreeLeftLaw, PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
      (Set.to_countable _).measurableSet]
    have heq : (fun p : SpineStep => (p.1.1 - 1, p.1.2 - 1)) ⁻¹'
        ({p : ℕ × ℕ | p.1 = k} ∩ Prod.snd ⁻¹' {j}) =
        {p : SpineStep | p.1.1 = k + 1 ∧ p.1.2 = j + 1} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      have hp := p.property
      omega
    rw [heq, spineStepLaw_toMeasure_apply]
    by_cases hj : j ≤ k
    · simp [hj]
    · have hn : ¬j + 1 ≤ k + 1 := by omega
      simp [hj, hn]
  rw [hjoint, hdeg, leftAllocationLaw_apply]
  have hμk : μ {k + 1} ≠ 0 := by
    intro hz
    apply hk
    rw [offSpineDegreeLaw_apply, hz]
    simp
  by_cases hj : j ≤ k
  · simp only [hj, ite_eq_left]
    have hk0 : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
    have hkfin : ((k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hdiv : ((k + 1 : ℕ) : ℝ≥0∞) * μ {k + 1} / offspringMean μ =
        ((k + 1 : ℕ) : ℝ≥0∞) * (μ {k + 1} / offspringMean μ) := by
      simp only [div_eq_mul_inv]
      ac_rfl
    rw [hdiv, ENNReal.mul_inv (Or.inl hk0) (Or.inl hkfin)]
    calc
      _ = ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          ((μ {k + 1} / offspringMean μ)⁻¹ * (μ {k + 1} / offspringMean μ)) := by
            ac_rfl
      _ = ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.inv_mul_cancel (ENNReal.div_ne_zero.mpr ⟨hμk, hmfin⟩)
          (ENNReal.div_ne_top (measure_ne_top _ _) hm0), mul_one]
  · simp [hj]


/-- Deterministic coordinates used to assemble a condensation tree. Independence is supplied by
the product law below. -/
structure CondensationInput where
  /-- Number of finite spine edges, namely `S-1`. -/
  depth : ℕ
  /-- Steps at indices strictly below `depth`; assembly never reads any later entry. -/
  steps : ℕ → SpineStep
  /-- The BGW branch at nonterminal depth `n` and one-based child `j`. -/
  off : ℕ → ℕ → LocallyFinite.Tree
  /-- The BGW branch at the terminal vertex and one-based child `j`. -/
  terminal : ℕ → LocallyFinite.Tree

/-- The raw field along and away from the spine; unused coordinates have zero junk. -/
private def condensationRawField (z : CondensationInput) : ℕ → Address → ℕ∞
  | n, [] => if n < z.depth then (z.steps n).1.1 else if n = z.depth then ⊤ else 0
  | n, j :: v =>
      if n < z.depth then
        if j = (z.steps n).1.2 then condensationRawField z (n + 1) v
        else if 1 ≤ j ∧ j ≤ (z.steps n).1.1 then ((z.off n j).val v : ℕ∞) else 0
      else if n = z.depth then
        if 1 ≤ j then ((z.terminal j).val v : ℕ∞) else 0
      else 0

/-- The distinguished spine address, directly reusing the `SpineStep` address. It reads
`z.steps n` at every index, including the unused steps at `n ≥ z.depth`; only its values up to
`z.depth` are spine vertices of `condensationTree z`. -/
def condensationSpineAddress (z : CondensationInput) : ℕ → Address := spineAddress z.steps

/-- The condensation spine address is definitionally the `spineAddress`. -/
theorem condensationSpineAddress_eq_spineAddress (z : CondensationInput) :
    condensationSpineAddress z = spineAddress z.steps := by
  rfl


/-- Prune the raw condensation field to a canonical extended plane tree. -/
@[no_expose] def condensationTree (z : CondensationInput) : Extended.Tree :=
  Extended.prune (condensationRawField z 0)


private theorem extended_subtree_append (T : Extended.Tree) (u v : Address) :
    Extended.subtree T (u ++ v) = Extended.subtree (Extended.subtree T u) v := by
  apply Subtype.ext
  funext w
  simp only [Extended.subtree_offspring, List.append_assoc]

private theorem extended_subtree_singleton (T : Extended.Tree) (j : ℕ) :
    Extended.subtree T [j] = Extended.child T j := by
  rfl

private theorem extended_present_append (T : Extended.Tree) (u v : Address) :
    Extended.Present T (u ++ v) ↔
      Extended.Present T u ∧ Extended.Present (Extended.subtree T u) v := by
  induction u generalizing T with
  | nil =>
      simp only [List.nil_append, Extended.present_nil, true_and]
      rfl
  | cons j u ih =>
      rw [List.cons_append, Extended.present_cons, Extended.present_cons, ih]
      simp only [and_assoc]
      rfl

private theorem extended_present_append_single (T : Extended.Tree) (u : Address) (j : ℕ) :
    Extended.Present T (u ++ [j]) ↔ Extended.Present T u ∧ 1 ≤ j ∧
      (j : ℕ∞) ≤ Extended.degree (Extended.subtree T u) := by
  rw [extended_present_append, Extended.present_cons]
  simp

private theorem subtree_condensation_spine_aux (z : CondensationInput) (n : ℕ)
    (hn : n ≤ z.depth) :
    Extended.subtree (condensationTree z) (condensationSpineAddress z n) =
      Extended.prune (condensationRawField z n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hnlt : n < z.depth := by omega
      calc
        Extended.subtree (condensationTree z) (condensationSpineAddress z (n + 1)) =
            Extended.child
              (Extended.subtree (condensationTree z) (condensationSpineAddress z n))
              (z.steps n).1.2 := by
                rw [condensationSpineAddress, spineAddress, extended_subtree_append,
                  extended_subtree_singleton]
        _ = Extended.child (Extended.prune (condensationRawField z n))
              (z.steps n).1.2 := by rw [ih (by omega)]
        _ = Extended.prune (condensationRawField z (n + 1)) := by
          rw [Extended.child_prune]
          have hv : 1 ≤ (z.steps n).1.2 ∧
              ((z.steps n).1.2 : ℕ∞) ≤ condensationRawField z n [] := by
            simp [condensationRawField, hnlt, (z.steps n).property.1,
              (z.steps n).property.2]
          rw [ite_eq_left hv]
          apply congrArg Extended.prune
          funext v
          simp [condensationRawField, hnlt]

/-- Depth zero gives terminal root degree `⊤`; positive depth gives the first total degree. -/
theorem degree_condensationTree (z : CondensationInput) :
    Extended.degree (condensationTree z) =
      if 0 < z.depth then (((z.steps 0).1.1 : ℕ) : ℕ∞) else ⊤ := by
  change Extended.degree (Extended.prune (condensationRawField z 0)) = _
  rw [Extended.degree_prune]
  by_cases h : 0 < z.depth
  · simp [condensationRawField, h]
  · have hz : z.depth = 0 := by omega
    simp [condensationRawField, hz]


/-- Every spine prefix through the terminal vertex is present. -/
theorem present_condensationSpineAddress (z : CondensationInput) (n : ℕ) (hn : n ≤ z.depth) :
    Extended.Present (condensationTree z) (condensationSpineAddress z n) := by
  induction n with
  | zero => simp [condensationSpineAddress, spineAddress]
  | succ n ih =>
      rw [condensationSpineAddress, spineAddress, extended_present_append_single]
      refine ⟨ih (by omega), (z.steps n).property.1, ?_⟩
      change ((z.steps n).1.2 : ℕ∞) ≤ Extended.degree (Extended.subtree
        (condensationTree z) (condensationSpineAddress z n))
      rw [subtree_condensation_spine_aux z n (by omega), Extended.degree_prune]
      have hnlt : n < z.depth := by omega
      simp only [condensationRawField, hnlt, ite_eq_left]
      exact_mod_cast (z.steps n).property.2


/-- Nonterminal spine degrees are finite and terminal spine degree is `⊤`. -/
theorem degree_condensationSpineAddress (z : CondensationInput) (n : ℕ) (hn : n ≤ z.depth) :
    Extended.degree (Extended.subtree (condensationTree z) (condensationSpineAddress z n)) =
      if n < z.depth then (((z.steps n).1.1 : ℕ) : ℕ∞) else ⊤ := by
  rw [subtree_condensation_spine_aux z n hn, Extended.degree_prune]
  by_cases h : n < z.depth
  · simp [condensationRawField, h]
  · have heq : n = z.depth := by omega
    simp [condensationRawField, heq]


/-- Every positive child of the terminal vertex carries the recorded branch `z.terminal j`: a
deterministic placement; independence of the branches comes from `condensationInputLaw`. -/
theorem subtree_condensationTree_terminal (z : CondensationInput) (j : ℕ) (hj : 1 ≤ j) :
    Extended.subtree (condensationTree z) (condensationSpineAddress z z.depth ++ [j]) =
      Extended.ofTree (z.terminal j) := by
  rw [extended_subtree_append, extended_subtree_singleton,
    subtree_condensation_spine_aux z z.depth le_rfl, Extended.child_prune]
  have hv : 1 ≤ j ∧ (j : ℕ∞) ≤ condensationRawField z z.depth [] := by
    simp [condensationRawField, hj]
  rw [ite_eq_left hv]
  apply congrArg Extended.prune
  funext v
  simp [condensationRawField, hj]


/-- Every valid nonspine child carries its recorded branch at its position: a deterministic
placement; independence of the branches comes from `condensationInputLaw`. -/
theorem subtree_condensationTree_off (z : CondensationInput) (n : ℕ) (hn : n < z.depth)
    (j : ℕ) (hj : 1 ≤ j ∧ j ≤ (z.steps n).1.1) (hne : j ≠ (z.steps n).1.2) :
    Extended.subtree (condensationTree z) (condensationSpineAddress z n ++ [j]) =
      Extended.ofTree (z.off n j) := by
  rw [extended_subtree_append, extended_subtree_singleton,
    subtree_condensation_spine_aux z n (by omega), Extended.child_prune]
  have hv : 1 ≤ j ∧ (j : ℕ∞) ≤ condensationRawField z n [] := by
    simp [condensationRawField, hn, hj.1, hj.2]
  rw [ite_eq_left hv]
  apply congrArg Extended.prune
  funext v
  simp [condensationRawField, hn, hj.1, hj.2, hne]


/-- The product law supplies independence of all coordinates; `m` is independent of `μ`. -/
def condensationInputLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (m : ℝ) (hm : 0 ≤ m) (hm1 : m < 1) :
    Measure (ℕ × (ℕ → SpineStep) × (ℕ → ℕ → LocallyFinite.Tree) ×
      (ℕ → LocallyFinite.Tree)) :=
  (spineDepthLaw m hm hm1).prod
    ((Measure.infinitePi (fun _ : ℕ => (spineStepLaw μ hm0 hmfin).toMeasure)).prod
      ((Measure.infinitePi (fun _ : ℕ => Measure.infinitePi
        (fun _ : ℕ => bienaymeLaw μ))).prod
        (Measure.infinitePi (fun _ : ℕ => bienaymeLaw μ))))

/-- Assemble the product coordinates into a named condensation input. -/
private def toCondensationInput
    (z : ℕ × (ℕ → SpineStep) × (ℕ → ℕ → LocallyFinite.Tree) ×
      (ℕ → LocallyFinite.Tree)) : CondensationInput :=
  ⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩

/-- The terminal branch coordinates alone have independent ordinary BGW laws. -/
theorem condensationInputLaw_map_terminal (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (m : ℝ) (hm : 0 ≤ m) (hm1 : m < 1) :
    (condensationInputLaw μ hm0 hmfin m hm hm1).map
      (fun z => z.2.2.2) = Measure.infinitePi (fun _ : ℕ => bienaymeLaw μ) := by
  let _ : IsProbabilityMeasure (spineDepthLaw m hm hm1) := by
    unfold spineDepthLaw
    infer_instance
  unfold condensationInputLaw
  rw [show (fun z : ℕ × (ℕ → SpineStep) × (ℕ → ℕ → LocallyFinite.Tree) ×
      (ℕ → LocallyFinite.Tree) => z.2.2.2) = Prod.snd ∘ Prod.snd ∘ Prod.snd from rfl]
  rw [← Measure.map_map measurable_snd (measurable_snd.comp measurable_snd)]
  rw [← Measure.map_map measurable_snd measurable_snd]
  simp only [Measure.map_snd_prod, measure_univ, one_smul]

/-- The off-spine branch array has independent ordinary BGW laws in both indices. -/
theorem condensationInputLaw_map_off (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (m : ℝ) (hm : 0 ≤ m) (hm1 : m < 1) :
    (condensationInputLaw μ hm0 hmfin m hm hm1).map
      (fun z => z.2.2.1) = Measure.infinitePi (fun _ : ℕ => Measure.infinitePi
        (fun _ : ℕ => bienaymeLaw μ)) := by
  let _ : IsProbabilityMeasure (spineDepthLaw m hm hm1) := by
    unfold spineDepthLaw
    infer_instance
  unfold condensationInputLaw
  rw [show (fun z : ℕ × (ℕ → SpineStep) × (ℕ → ℕ → LocallyFinite.Tree) ×
      (ℕ → LocallyFinite.Tree) => z.2.2.1) = Prod.fst ∘ Prod.snd ∘ Prod.snd from rfl]
  rw [← Measure.map_map measurable_fst (measurable_snd.comp measurable_snd)]
  rw [← Measure.map_map measurable_snd measurable_snd]
  simp only [Measure.map_snd_prod, Measure.map_fst_prod, measure_univ, one_smul]

/-- Tuple-specific measurability used only to construct the tree law. -/
private theorem measurable_condensationTree :
    Measurable (fun z : ℕ × (ℕ → SpineStep) × (ℕ → ℕ → LocallyFinite.Tree) ×
      (ℕ → LocallyFinite.Tree) => condensationTree (toCondensationInput z)) := by
  let Z := ℕ × (ℕ → SpineStep) × (ℕ → ℕ → LocallyFinite.Tree) ×
    (ℕ → LocallyFinite.Tree)
  have hsteps : Measurable (fun z : Z => z.2.1) := measurable_fst.comp measurable_snd
  have hoff : Measurable (fun z : Z => z.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hterminal : Measurable (fun z : Z => z.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hstep (n : ℕ) : Measurable (fun z : Z => z.2.1 n) :=
    (measurable_pi_apply n).comp hsteps
  have hdegree (n : ℕ) : Measurable (fun z : Z => (z.2.1 n).1.1) :=
    measurable_fst.comp (measurable_subtype_coe.comp (hstep n))
  have hchild (n : ℕ) : Measurable (fun z : Z => (z.2.1 n).1.2) :=
    measurable_snd.comp (measurable_subtype_coe.comp (hstep n))
  have hraw (n : ℕ) (u : Address) :
      Measurable (fun z : Z => condensationRawField (toCondensationInput z) n u) := by
    induction u generalizing n with
    | nil =>
        have hlt : MeasurableSet {z : Z | n < z.1} :=
          (Set.to_countable {k : ℕ | n < k}).measurableSet.preimage measurable_fst
        have heq : MeasurableSet {z : Z | n = z.1} :=
          (Set.to_countable {k : ℕ | n = k}).measurableSet.preimage measurable_fst
        have hdeg : Measurable (fun z : Z =>
            (((z.2.1 n).1.1 : ℕ) : ℕ∞)) :=
          (measurable_of_countable (fun k : ℕ => (k : ℕ∞))).comp (hdegree n)
        exact Measurable.ite hlt hdeg
          (Measurable.ite heq measurable_const measurable_const)
    | cons j v ih =>
        have hlt : MeasurableSet {z : Z | n < z.1} :=
          (Set.to_countable {k : ℕ | n < k}).measurableSet.preimage measurable_fst
        have heq : MeasurableSet {z : Z | n = z.1} :=
          (Set.to_countable {k : ℕ | n = k}).measurableSet.preimage measurable_fst
        have hsp : MeasurableSet {z : Z | j = (z.2.1 n).1.2} :=
          (Set.to_countable {k : ℕ | j = k}).measurableSet.preimage (hchild n)
        have hv : MeasurableSet {z : Z | 1 ≤ j ∧ j ≤ (z.2.1 n).1.1} :=
          (Set.to_countable {k : ℕ | 1 ≤ j ∧ j ≤ k}).measurableSet.preimage (hdegree n)
        have htree (n' : ℕ) : Measurable (fun z : Z =>
            (((z.2.2.1 n' j).val v : ℕ) : ℕ∞)) := by
          apply (measurable_of_countable (fun k : ℕ => (k : ℕ∞))).comp
          exact (LocallyFinite.continuous_offspring v).measurable.comp
            ((measurable_pi_apply j).comp ((measurable_pi_apply n').comp hoff))
        have ht : Measurable (fun z : Z => (((z.2.2.2 j).val v : ℕ) : ℕ∞)) := by
          apply (measurable_of_countable (fun k : ℕ => (k : ℕ∞))).comp
          exact (LocallyFinite.continuous_offspring v).measurable.comp
            ((measurable_pi_apply j).comp hterminal)
        exact Measurable.ite hlt
          (Measurable.ite hsp (ih (n + 1))
            (Measurable.ite hv (htree n) measurable_const))
          (Measurable.ite heq
            (Measurable.ite (MeasurableSet.const (1 ≤ j)) ht
              measurable_const) measurable_const)
  exact Extended.measurable_prune.comp (Measurable.of_eval fun u => hraw 0 u)


/-- The tree marginal; the free parameter `m` is not linked to `μ` by this definition. -/
@[no_expose] def condensationLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (m : ℝ) (hm : 0 ≤ m) (hm1 : m < 1) : Measure Extended.Tree :=
  (condensationInputLaw μ hm0 hmfin m hm hm1).map
    (fun z => condensationTree (toCondensationInput z))

/-- Evaluate the condensation law through the product input law on a measurable set. -/
theorem condensationLaw_apply (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (m : ℝ) (hm : 0 ≤ m) (hm1 : m < 1) (s : Set Extended.Tree) (hs : MeasurableSet s) :
    condensationLaw μ hm0 hmfin m hm hm1 s =
      condensationInputLaw μ hm0 hmfin m hm hm1
        ((fun z => condensationTree ⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩) ⁻¹' s) := by
  rw [condensationLaw, Measure.map_apply measurable_condensationTree hs]
  rfl


/-- The source-facing condensation law specializes the free depth parameter to the mean. -/
abbrev condensationLawOfMean (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (hm1 : (offspringMean μ).toReal < 1) : Measure Extended.Tree :=
  condensationLaw μ hm0 hmfin (offspringMean μ).toReal ENNReal.toReal_nonneg hm1

/-- The condensation law is a probability measure on extended plane trees. -/
theorem condensationLaw_probability (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (m : ℝ) (hm : 0 ≤ m) (hm1 : m < 1) :
    IsProbabilityMeasure (condensationLaw μ hm0 hmfin m hm hm1) := by
  let _ : IsProbabilityMeasure (condensationInputLaw μ hm0 hmfin m hm hm1) := by
    unfold condensationInputLaw spineDepthLaw
    infer_instance
  rw [condensationLaw]
  infer_instance


/-- Push the size-conditioned finite-tree law through the extended embedding. When the
size event is null, the conditioned law (`ProbabilityTheory.cond`) is the zero measure. -/
def sizeConditionedExtendedLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    Measure Extended.Tree :=
  ((bienaymeLaw μ)[|sizeEvent n]).map Extended.ofTree

/-- Size-conditioned convergence on every mixed finite-equation/`⊤`-threshold window
([Kortchemski2015NongenericTrees], `thm:local`). At sizes whose event is null the left side is
the zero measure; this does not affect the limit. -/
theorem sizeConditioned_cappedCylinder_tendsto (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (hθ : IsNongenericLaw μ θ L)
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (hm1 : (offspringMean μ).toReal < 1) (A : Finset Address) (a : Address → ℕ∞)
    (K : Address → ℕ) :
    Tendsto
      (fun n => sizeConditionedExtendedLaw μ n (Extended.cappedCylinder A a K)) atTop
      (𝓝 (condensationLawOfMean μ hm0 hmfin hm1 (Extended.cappedCylinder A a K))) := by
  let C := Extended.cappedCylinder A a K
  let P (n : ℕ) := sizeConditionedExtendedLaw μ n
  let Q := condensationLawOfMean μ hm0 hmfin hm1
  let R (n : ℕ) := (bridgeCountsLaw μ n).map (deletedIncrements n)
  let I (n : ℕ) := Measure.pi fun _ : Fin (n - 1) =>
    BGW.Probability.WordStatistics.incrementLaw μ
  let W (x : List ℤ) : Prop := ∃ (t : PlaneTree) (i : ℕ),
    t.increments = x.rotate i ∧ Extended.ofPlaneTree t ∈ C
  have hrot (x : List ℤ) (i : ℕ) : W (x.rotate i) ↔ W x := by
    constructor
    · rintro ⟨t, j, hj, hC⟩
      exact ⟨t, i + j, hj.trans (List.rotate_rotate _ _ _), hC⟩
    · rintro ⟨t, j, hj, hC⟩
      have hx : x = (x.rotate i).rotate ((x.rotate i).length - i % (x.rotate i).length) :=
        List.rotate_eq_iff.mp rfl
      have h := congrArg (fun w : List ℤ => w.rotate j) hx
      rw [List.rotate_rotate] at h
      exact ⟨t, (x.rotate i).length - i % (x.rotate i).length + j, hj.trans h, hC⟩
  have htreeUnique (s t : PlaneTree) (i : ℕ)
      (hi : s.increments = t.increments.rotate i) : s = t := by
    have hex : IsTreeExcursion (t.increments.rotate (i % t.increments.length)) := by
      rw [List.rotate_mod, ← hi]
      exact PlaneTree.isTreeExcursion_increments s
    have hlen : 0 < t.increments.length := by
      rw [PlaneTree.length_increments]
      exact PlaneTree.size_pos t
    obtain ⟨_, _, hunique⟩ :=
      exists_unique_rotate_isTreeExcursion (PlaneTree.increments_mem_bridgeWords t)
    have hidx := (hunique (i % t.increments.length)
      ⟨by simpa [PlaneTree.length_increments] using Nat.mod_lt i hlen, hex⟩).trans
      (hunique 0 ⟨PlaneTree.size_pos t, by
        simpa only [List.rotate_zero] using PlaneTree.isTreeExcursion_increments t⟩).symm
    have heq : s.increments = t.increments := by
      simpa only [← List.rotate_mod t.increments i, hidx, List.rotate_zero] using hi
    exact PlaneTree.increments_injective heq
  have hC : MeasurableSet C := by
    change MeasurableSet (Extended.cappedCylinder A a K)
    rw [show Extended.cappedCylinder A a K = ⋂ u : Address, ⋂ (_ : u ∈ A),
      (fun T : Extended.Tree => T.val u) ⁻¹'
        {k | min k ((K u : ℕ∞) + 1) = min (a u) ((K u : ℕ∞) + 1)} by
          ext T
          simp [Extended.cappedCylinder]]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
      (Set.to_countable _).measurableSet.preimage
        ((measurable_pi_apply u).comp measurable_subtype_coe)
  have hbridge (n : ℕ) : P n C =
      bridgeCountsLaw μ n {ω | W (stepWord ω)} := by
    unfold P sizeConditionedExtendedLaw
    rw [bridgeCountsLaw, Measure.map_apply Extended.measurable_ofTree hC,
      conditioned_bridge_rotation_invariant_event μ W hrot]
    apply measure_congr
    filter_upwards [ae_cond_mem (μ := bienaymeLaw μ) (measurableSet_sizeEvent n)] with T hT
    obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT.1
    rw [toLocallyFinite_mem_finiteIncrementEvent_iff]
    apply propext
    change Extended.ofPlaneTree t ∈ C ↔ W t.increments
    constructor
    · intro ht
      exact ⟨t, 0, by simp, ht⟩
    · rintro ⟨s, i, hi, hs⟩
      rwa [htreeUnique s t i hi] at hs
  let E (n : ℕ) : Set (Fin (n - 1) → ℤ) :=
    {y | W (List.ofFn y ++ [-1 - (List.ofFn y).sum])}
  have hresidual :
      Tendsto (fun n =>
        (bridgeCountsLaw μ n).real {ω | W (stepWord ω)} - (R n).real (E n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (I n).real (E n)) atTop (𝓝 (Q.real C)) := by
    refine ⟨CondensationTreeAux.bridge_sub_deleted_tendsto μ hθ W hrot, ?_⟩
    classical
    let C' (b : Bool) := if b then C else Cᶜ
    let Y := ℕ × (ℕ → SpineStep) × (ℕ → ℕ → LocallyFinite.Tree) ×
      (ℕ → LocallyFinite.Tree)
    let ν : Measure Y :=
      condensationInputLaw μ hm0 hmfin _ ENNReal.toReal_nonneg hm1
    let transform (z : Y) := condensationTree ⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩
    let idx (z : Y) := ∑ r ∈ Finset.range z.1, (1 + ∑ j ∈ Finset.Ico 1 (z.2.1 r).1.2,
      {u | LocallyFinite.Present (z.2.2.1 r j) u}.ncard)
    let F (b : Bool) : Set Y := transform ⁻¹' C' b
    let X (n : ℕ) (b : Bool) : Set (Fin (n - 1) → ℤ) :=
      {y | ∃ (t : PlaneTree) (k : ℕ),
        t.increments = (List.ofFn y ++ [-1 - (List.ofFn y).sum]).rotate k ∧
          Extended.ofPlaneTree t ∈ C' b}
    let J (n : ℕ) (b : Bool) (i : ℕ) : Set (Fin (n - 1) → ℤ) :=
      {y | ∃ (t : PlaneTree) (k : ℕ),
        t.increments = (List.ofFn y ++ [-1 - (List.ofFn y).sum]).rotate k ∧
          Extended.ofPlaneTree t ∈ C' b ∧ firstMaxIndex t.degrees = i}
    let D (b : Bool) (i : ℕ) : Set Y := F b ∩ idx ⁻¹' {i}
    have hsize : Measurable (fun T : LocallyFinite.Tree =>
        {u | LocallyFinite.Present T u}.ncard) := by
      apply (measurable_const (a := (0 : ℕ))).measurable_of_countable_ne
      apply (Set.countable_range PlaneTree.toLocallyFinite).mono
      intro T hT
      by_contra hn
      have hi : ¬ FiniteVertices T := by
        simpa only [LocallyFinite.range_toLocallyFinite, Set.mem_ofPred_eq] using hn
      exact hT (Set.Infinite.ncard hi).symm
    have hidx : Measurable idx := by
      have hfamily (f : ℕ → Y → ℕ) (hf : ∀ k, Measurable (f k))
          (g : Y → ℕ) (hg : Measurable g) : Measurable (fun z => f (g z) z) :=
        (measurable_from_prod_countable_left (f := fun p : Y × ℕ => f p.2 p.1) hf).comp
          (measurable_id.prodMk hg)
      have hcount (r j : ℕ) : Measurable (fun z : Y =>
          {u | LocallyFinite.Present (z.2.2.1 r j) u}.ncard) :=
        hsize.comp ((measurable_pi_apply j).comp ((measurable_pi_apply r).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))
      have hstep (r : ℕ) : Measurable (fun z : Y => (z.2.1 r).1.2) :=
        measurable_snd.comp (measurable_subtype_coe.comp
          ((measurable_pi_apply r).comp (measurable_fst.comp measurable_snd)))
      have hsum (r : ℕ) (k : ℕ) : Measurable (fun z : Y =>
          1 + ∑ j ∈ Finset.Ico 1 k, {u | LocallyFinite.Present (z.2.2.1 r j) u}.ncard) := by
        exact measurable_const.add (Finset.measurable_sum _ fun j _ => hcount r j)
      have htotal (k : ℕ) : Measurable (fun z : Y =>
          ∑ r ∈ Finset.range k, (1 + ∑ j ∈ Finset.Ico 1 (z.2.1 r).1.2,
            {u | LocallyFinite.Present (z.2.2.1 r j) u}.ncard)) := by
        apply Finset.measurable_sum
        intro r _
        exact hfamily _ (hsum r) _ (hstep r)
      exact hfamily _ htotal _ measurable_fst
    have hC' (b : Bool) : MeasurableSet (C' b) := by
      cases b
      · exact hC.compl
      · exact hC
    have hF (b : Bool) : MeasurableSet (F b) := (hC' b).preimage measurable_condensationTree
    have hD (b : Bool) (i : ℕ) : MeasurableSet (D b i) :=
      (hF b).inter (measurableSet_singleton i |>.preimage hidx)
    have hsub (n : ℕ) (b : Bool) (i : ℕ) : J n b i ⊆ X n b := by
      rintro y ⟨t, k, ht, hc, _⟩
      exact ⟨t, k, ht, hc⟩
    have hwitness (y : List ℤ) (s t : PlaneTree) (k l : ℕ)
        (hs : s.increments = y.rotate k) (ht : t.increments = y.rotate l) : s = t := by
      have hy : y = (y.rotate l).rotate ((y.rotate l).length - l % (y.rotate l).length) :=
        List.rotate_eq_iff.mp rfl
      apply htreeUnique _ _ (((y.rotate l).length - l % (y.rotate l).length) + k)
      rw [hs, ht, ← List.rotate_rotate, ← hy]
    have hdis (n : ℕ) (b : Bool) (i j : ℕ) (hij : i ≠ j) :
        Disjoint (J n b i) (J n b j) := by
      apply Set.disjoint_left.mpr
      rintro y ⟨s, k, hs, _, hi⟩ ⟨t, l, ht, _, hj⟩
      exact hij (hi.symm.trans ((hwitness _ s t k l hs ht) ▸ hj))
    have hdisX (n : ℕ) : Disjoint (X n true) (X n false) := by
      apply Set.disjoint_left.mpr
      rintro y ⟨s, k, hs, hc⟩ ⟨t, l, ht, hnc⟩
      exact hnc ((hwitness _ s t k l hs ht) ▸ hc)
    let _ : IsProbabilityMeasure ν := by
      unfold ν condensationInputLaw spineDepthLaw
      infer_instance
    let _ : IsProbabilityMeasure (BGW.Probability.WordStatistics.incrementLaw μ) := by
      unfold BGW.Probability.WordStatistics.incrementLaw
      infer_instance
    let _ (n : ℕ) : IsProbabilityMeasure (I n) := by unfold I; infer_instance
    have hjoint (b : Bool) (i : ℕ) :
        Tendsto (fun n => (I n).real (J n b i)) atTop (𝓝 (ν.real (D b i))) := by
      let q := A.sup (fun u => max (K u) u.sum) + 1
      have hcap (u) (hu : u ∈ A) : K u < q := Nat.lt_succ_of_le
        ((le_max_left _ _).trans (Finset.le_sup (f := fun u => max (K u) u.sum) hu))
      have hlabel (u) (hu : u ∈ A) (j) (hj : j ∈ u) : j ≤ q := by
        have h := (List.le_sum_of_mem hj).trans
          ((le_max_right (K u) _).trans (Finset.le_sup (f := fun u => max (K u) u.sum) hu))
        exact h.trans (Nat.le_succ _)
      let S := {s : List CondensationTreeAux.SpineLayer × PlaneForest // s.2.length = q}
      let Z (s : S) : Set Y := CondensationTreeAux.DecorationRect s.val.1 s.val.2
      let B (n : ℕ) (s : S) : Set (Fin (n - 1) → ℤ) :=
        {y | CondensationTreeAux.DecorationBlock s.val.1 s.val.2 y}
      let mark (s : S) : Prop :=
        Extended.ofPlaneTree (CondensationTreeAux.fill s.val.1 s.val.2) ∈ C' b ∧
          (CondensationTreeAux.before s.val.1).length = i
      let m := (offspringMean μ).toReal
      let γ := 1 - m
      have hγ : 0 < γ := sub_pos.mpr hm1
      have hmean : ∫ k, (k : ℝ) ∂μ = 1 - γ := by
        rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun k => Nat.cast_nonneg k)
          (measurable_of_countable _).aestronglyMeasurable]
        simp [γ, m, offspringMean]
      have hdep (k : ℕ) : spineDepthLaw m ENNReal.toReal_nonneg hm1 {k} =
          ENNReal.ofReal γ * (offspringMean μ) ^ k := by
        rw [spineDepthLaw_apply, ENNReal.ofReal_mul hγ.le, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hmfin]
      have hfinite : ∀ᵐ T ∂bienaymeLaw μ, FiniteVertices T := by
        have hm : offspringMean μ < 1 :=
          (ENNReal.toReal_lt_toReal hmfin ENNReal.one_ne_top).mp (by simpa using hm1)
        apply ae_finiteVertices_bienaymeLaw μ hm.le
        intro h
        have hone : μ {1} ≤ offspringMean μ := by
          rw [offspringMean, lintegral_countable']
          simpa using ENNReal.le_tsum (f := fun k : ℕ => (k : ℝ≥0∞) * μ {k}) 1
        exact hm.not_ge (h ▸ hone)
      have hoff : MeasurePreserving (fun z : Y => z.2.2.1) ν
          (Measure.infinitePi (fun _ : ℕ => Measure.infinitePi
            (fun _ : ℕ => bienaymeLaw μ))) :=
        ⟨measurable_fst.comp (measurable_snd.comp measurable_snd),
          condensationInputLaw_map_off μ hm0 hmfin m ENNReal.toReal_nonneg hm1⟩
      have hterminal : MeasurePreserving (fun z : Y => z.2.2.2) ν
          (Measure.infinitePi (fun _ : ℕ => bienaymeLaw μ)) :=
        ⟨measurable_snd.comp (measurable_snd.comp measurable_snd),
          condensationInputLaw_map_terminal μ hm0 hmfin m ENNReal.toReal_nonneg hm1⟩
      have haoff : ∀ᵐ z ∂ν, ∀ r j, FiniteVertices (z.2.2.1 r j) := by
        simp only [ae_all_iff]
        intro r j
        exact ((measurePreserving_eval_infinitePi _ j).comp
          ((measurePreserving_eval_infinitePi _ r).comp hoff)).quasiMeasurePreserving.ae hfinite
      have haterm : ∀ᵐ z ∂ν, ∀ j, FiniteVertices (z.2.2.2 j) := by
        simp only [ae_all_iff]
        intro j
        exact ((measurePreserving_eval_infinitePi _ j).comp
          hterminal).quasiMeasurePreserving.ae hfinite
      have hex : ∀ᵐ z ∂ν, ∃ s : S, z ∈ Z s := by
        filter_upwards [haoff, haterm] with z hz hz'
        obtain ⟨s, f, hlen, hmem⟩ := CondensationTreeAux.exists_decorationRect z q hz hz'
        exact ⟨⟨(s, f), hlen⟩, hmem⟩
      have hZd : Pairwise (Function.onFun Disjoint Z) := by
        intro s s' h
        apply Set.disjoint_left.mpr
        intro z hz hz'
        obtain ⟨he, hf⟩ := CondensationTreeAux.decorationRect_eq
          (s.property.trans s'.property.symm) hz hz'
        exact h (Subtype.ext (Prod.ext he hf))
      have hBd (n : ℕ) : Pairwise (Function.onFun Disjoint (B n)) := by
        intro s s' h
        apply Set.disjoint_left.mpr
        intro y hy hy'
        obtain ⟨he, hf⟩ := CondensationTreeAux.decorationBlock_eq
          (s.property.trans s'.property.symm)
          (fun t t' k k' => hwitness _ t t' k k') hy hy'
        exact h (Subtype.ext (Prod.ext he hf))
      have hlim (s : S) :
          Tendsto (fun n => (I n).real (B n s)) atTop (𝓝 (ν.real (Z s))) := by
        change Tendsto _ atTop (𝓝 (((spineDepthLaw m ENNReal.toReal_nonneg hm1).prod _).real
          (CondensationTreeAux.DecorationRect s.val.1 s.val.2)))
        rw [CondensationTreeAux.decorationRect_mass μ hm0 hmfin _ γ hγ.le hdep]
        exact CondensationTreeAux.decorationBlock_limit hθ hmean hγ _ _
      have hwindow (s : S) (f : PlaneForest) {T : Extended.Tree}
          (h : CondensationTreeAux.Matches s.val.1 s.val.2 T) :
          Extended.ofPlaneTree (CondensationTreeAux.fill s.val.1 (s.val.2 ++ f)) ∈ C' b ↔
            T ∈ C' b := by
        have hc := CondensationTreeAux.cappedCylinder_fill s.val.1 s.val.2 f h A a K
          (by rw [s.property]; exact hlabel) (by rw [s.property]; exact hcap)
        cases b
        · exact not_congr hc
        · exact hc
      refine CondensationTreeAux.tendsto_of_marked_blocks ν I Z B (D b i) (fun n => J n b i)
        (hD b i) (fun _ => (Set.to_countable _).measurableSet)
        (fun _ => CondensationTreeAux.measurableSet_decorationRect _ _) hZd
        (fun _ _ => (Set.to_countable _).measurableSet) hBd hlim mark hex ?_ ?_
      · intro s z hz
        let input := toCondensationInput z
        let T (k : ℕ) := Extended.subtree (transform z) (condensationSpineAddress input k)
        obtain ⟨hd, hs, hoff', hterm⟩ := CondensationTreeAux.decorationRect_data hz
        have hmatch : CondensationTreeAux.Matches s.val.1 s.val.2 (transform z) := by
          change CondensationTreeAux.Matches s.val.1 s.val.2 (T 0)
          apply CondensationTreeAux.matches_of_spine
          · rw [← hd]
            refine ⟨?_, fun j => ?_⟩
            · change (s.val.2.length : ℕ∞) ≤ Extended.degree (T input.depth)
              rw [show Extended.degree (T input.depth) = ⊤ by
                simpa [T, transform, input, toCondensationInput] using
                  degree_condensationSpineAddress input input.depth le_rfl]
              exact le_top
            · rw [show Extended.child (T z.1) ((j : ℕ) + 1) =
                  Extended.ofTree (z.2.2.2 ((j : ℕ) + 1)) by
                rw [← extended_subtree_singleton, ← extended_subtree_append]
                exact subtree_condensationTree_terminal input _ (by omega)]
              exact congrArg Extended.ofTree (by
                simpa only [Nat.add_comm 1, Fin.getElem_fin] using
                  CondensationTreeAux.mem_branchRect.mp hterm j)
          · intro k hk
            have hlt : k < input.depth := by change k < z.1; omega
            let l := (CondensationTreeAux.layerAt s.val.1 k).1
            let r := (CondensationTreeAux.layerAt s.val.1 k).2
            have hp : input.steps k = CondensationTreeAux.layerStep (l, r) := hs k hk
            have hside (j : ℕ) (hj : 1 ≤ j ∧ j ≤ l.length + 1 + r.length)
                (hne : j ≠ l.length + 1) :
                Extended.child (T k) j = Extended.ofTree (z.2.2.1 k j) := by
              rw [← extended_subtree_singleton, ← extended_subtree_append]
              exact subtree_condensationTree_off input k hlt j (by rw [hp]; exact hj)
                (by rw [hp]; exact hne)
            refine ⟨?_, ?_, fun j => ?_, fun j => ?_⟩
            · change Extended.degree
                (Extended.subtree (condensationTree input) (condensationSpineAddress input k)) = _
              rw [degree_condensationSpineAddress input k hlt.le, ite_eq_left hlt, hp]
              rfl
            · change Extended.child (T k) (l.length + 1) = T (k + 1)
              unfold T
              rw [condensationSpineAddress, spineAddress, hp, extended_subtree_append,
                extended_subtree_singleton]
              rfl
            · have hj : (j : ℕ) < l.length := j.isLt
              change Extended.child (T k) ((j : ℕ) + 1) = Extended.ofPlaneTree l[j]
              rw [hside _ (by omega) (by omega)]
              exact congrArg Extended.ofTree (by
                simpa only [Nat.add_comm 1, Fin.getElem_fin] using
                  CondensationTreeAux.mem_branchRect.mp (hoff' k hk).1 j)
            · have hj : (j : ℕ) < r.length := j.isLt
              change Extended.child (T k) (l.length + 2 + (j : ℕ)) = Extended.ofPlaneTree r[j]
              rw [hside _ (by omega) (by omega)]
              exact congrArg Extended.ofTree (by simpa only [Fin.getElem_fin] using
                CondensationTreeAux.mem_branchRect.mp (hoff' k hk).2 j)
        have hwin := hwindow s [] hmatch
        rw [List.append_nil] at hwin
        change (transform z ∈ C' b ∧ idx z = i) ↔ mark s
        have hindex : idx z = (CondensationTreeAux.before s.val.1).length :=
          (CondensationTreeAux.before_eq_input_index hz).symm
        rw [hindex]
        exact and_congr hwin.symm Iff.rfl
      · intro n s y hy
        obtain ⟨f, k, hdom, ht⟩ := CondensationTreeAux.decorationBlock_fill hy
        let t := CondensationTreeAux.fill s.val.1 (s.val.2 ++ f)
        have hi : firstMaxIndex t.degrees = (CondensationTreeAux.before s.val.1).length :=
          CondensationTreeAux.firstMaxIndex_fill _ _ _
            (by simpa only [CondensationTreeAux.Dominates, List.length_append] using hdom)
        have hwin := hwindow s f (CondensationTreeAux.matches_fill s.val.1 s.val.2)
        constructor
        · rintro ⟨t', k', ht', hc, hi'⟩
          have he := hwitness _ t' t k' k ht' ht
          subst t'
          exact ⟨hwin.mp hc, hi.symm.trans hi'⟩
        · rintro ⟨hc, hi'⟩
          exact ⟨t, k, ht, hwin.mpr hc, hi.trans hi'⟩
    have hlower (b : Bool) (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ n in atTop, ν.real (F b) - ε < (I n).real (X n b) := by
      let V (N : ℕ) : Set Y := ⋃ i : Fin N, D b i
      have hV (N : ℕ) : V N = {z ∈ F b | idx z < N} := by
        ext z
        simp only [V, Set.mem_iUnion, D, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff, Set.mem_sep_iff]
        exact ⟨fun ⟨i, hz, hi⟩ => ⟨hz, hi ▸ i.isLt⟩,
          fun ⟨hz, hi⟩ => ⟨⟨idx z, hi⟩, hz, rfl⟩⟩
      have hmono : Monotone V := by
        intro N M hNM z
        rw [hV, hV]
        exact fun hz => ⟨hz.1, hz.2.trans_le hNM⟩
      have hu : (⋃ N, V N) = F b := by
        ext z
        simp only [Set.mem_iUnion, hV, Set.mem_sep_iff]
        exact ⟨fun ⟨_, hz, _⟩ => hz, fun hz => ⟨idx z + 1, hz, Nat.lt_succ_self _⟩⟩
      have ht : Tendsto (fun N => ν.real (V N)) atTop (𝓝 (ν.real (F b))) := by
        apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (measure_ne_top _ _)).mpr
        rw [← hu]
        exact tendsto_measure_iUnion_atTop hmono
      obtain ⟨N, hN⟩ := (ht.eventually (eventually_gt_nhds (sub_lt_self _ hε))).exists
      have hlim : Tendsto (fun n => ∑ i : Fin N, (I n).real (J n b i)) atTop
          (𝓝 (ν.real (V N))) := by
        have hd : Pairwise fun i j : Fin N => Disjoint (D b i) (D b j) := by
          intro i j hij
          apply Set.disjoint_left.mpr
          rintro z ⟨_, hi⟩ ⟨_, hj⟩
          exact hij (Fin.ext (hi.symm.trans hj))
        rw [measureReal_iUnion_fintype hd (fun i => hD b i)]
        exact tendsto_finsetSum _ fun i _ => hjoint b i
      filter_upwards [hlim.eventually (eventually_gt_nhds hN)] with n hn
      apply hn.trans_le
      rw [← measureReal_iUnion_fintype (μ := I n) (f := fun i : Fin N => J n b i)
        (fun i j hij => hdis n b i j (fun h => hij (Fin.ext h)))
        (fun i => (Set.to_countable (J n b i)).measurableSet)
        (fun _ => measure_ne_top _ _)]
      exact measureReal_mono (Set.iUnion_subset fun i => hsub n b i)
    change Tendsto (fun n => (I n).real (X n true)) atTop (𝓝 (Q.real C))
    have hQ : Q.real C = ν.real (F true) := by
      exact congrArg ENNReal.toReal (condensationLaw_apply μ hm0 hmfin _ _ hm1 C (hC' true))
    rw [hQ]
    have hcompl : ν.real (F false) = 1 - ν.real (F true) := by
      change ν.real (F true)ᶜ = _
      rw [measureReal_compl (hF true), probReal_univ]
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hlower true ε hε).and (hlower false ε hε))
    refine ⟨N, fun n hn => ?_⟩
    have hsum : (I n).real (X n true) + (I n).real (X n false) ≤ 1 := by
      rw [← measureReal_union (hdisX n) (Set.to_countable _).measurableSet]
      exact measureReal_le_one
    obtain ⟨hleft, hright⟩ := hN n hn
    rw [hcompl] at hright
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have htransport : Tendsto (fun n => (P n).real C - (R n).real (E n)) atTop (𝓝 0) := by
    refine hresidual.1.congr fun n => ?_
    simp only [Measure.real, hbridge n]
  have htv : Tendsto (fun n => (R n).real (E n) - (I n).real (E n)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      hθ.tendsto_tvDist_deletedIncrements
    refine Eventually.of_forall fun n => ?_
    let _ : IsZeroOrProbabilityMeasure (bridgeCountsLaw μ n) := by
      unfold bridgeCountsLaw
      infer_instance
    let _ : IsProbabilityMeasure (BGW.Probability.WordStatistics.incrementLaw μ) := by
      unfold BGW.Probability.WordStatistics.incrementLaw
      infer_instance
    let V := (R n).toSignedMeasure - (I n).toSignedMeasure
    have hE : MeasurableSet (E n) := (Set.to_countable _).measurableSet
    have hv : ENNReal.ofReal |(R n).real (E n) - (I n).real (E n)| ≤
        etvDist (R n) (I n) := by
      rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
      change _ ≤ V.variation Set.univ
      rw [← Measure.toSignedMeasure_sub_apply hE, ← Real.enorm_eq_ofReal_abs]
      exact (V.enorm_measure_le_variation (E n)).trans (measure_mono (Set.subset_univ _))
    have hv' := ENNReal.toReal_mono (etvDist_ne_top (R n) (I n)) hv
    simpa only [Real.dist_eq, sub_zero, ENNReal.toReal_ofReal (abs_nonneg _), tvDist] using hv'
  let _ : IsProbabilityMeasure Q :=
    condensationLaw_probability μ hm0 hmfin _ ENNReal.toReal_nonneg hm1
  have hP (n : ℕ) : P n C ≠ ⊤ := by
    unfold P sizeConditionedExtendedLaw
    exact measure_ne_top _ _
  apply (ENNReal.tendsto_toReal_iff hP (measure_ne_top Q C)).mp
  have hsum := (htransport.add htv).add hresidual.2
  simpa only [zero_add, sub_add_sub_cancel, sub_add_cancel, Measure.real] using hsum

/-- Finite-valued exact-cylinder convergence is the large-cap special case. -/
theorem sizeConditioned_cylinder_tendsto (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (hθ : IsNongenericLaw μ θ L)
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (hm1 : (offspringMean μ).toReal < 1) (A : Finset Address) (a : Address → ℕ) :
    Tendsto
      (fun n => sizeConditionedExtendedLaw μ n
        (Extended.cylinder A (fun u => (a u : ℕ∞)))) atTop
      (𝓝 (condensationLawOfMean μ hm0 hmfin hm1
        (Extended.cylinder A (fun u => (a u : ℕ∞))))) := by
  let K : Address → ℕ := fun u => if u ∈ A then a u else 0
  have hK : ∀ u ∈ A, a u ≤ K u := by
    intro u hu
    simp [K, hu]
  rw [← Extended.cappedCylinder_eq_cylinder A a K hK]
  exact sizeConditioned_cappedCylinder_tendsto μ hθ hm0 hmfin hm1 A
    (fun u => (a u : ℕ∞)) K


/-- Root thresholds are the singleton-root, `⊤`-pattern special case of capped windows. -/
theorem sizeConditioned_rootDegree_tendsto (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (hθ : IsNongenericLaw μ θ L)
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (hm1 : (offspringMean μ).toReal < 1) (K : ℕ) :
    Tendsto
      (fun n => sizeConditionedExtendedLaw μ n
        {T | (K : ℕ∞) < Extended.degree T}) atTop
      (𝓝 (condensationLawOfMean μ hm0 hmfin hm1
        {T | (K : ℕ∞) < Extended.degree T})) := by
  have h := sizeConditioned_cappedCylinder_tendsto μ hθ hm0 hmfin hm1 {[]}
    (fun _ => ⊤) (fun _ => K)
  simpa only [Extended.cappedCylinder_singleton_top, Extended.degree] using h


end BGW.Spine
