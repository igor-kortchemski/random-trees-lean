/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.SizeBias
public import BGW.LocallyFinite.Law
public import BGW.LocallyFinite.Prune
public import BGW.LocallyFinite.Groups
public import BGW.LocallyFinite.Branching

/-! # Explicit product construction of a size-biased spinal tree

Independent spinal steps and an independent raw offspring field produce a canonical locally
finite tree and its observable sequence of distinguished child indices.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open BGW BGW.LocallyFinite
open scoped ENNReal BigOperators

namespace BGW.Spine

/-- The distinguished one-based address at each depth. -/
def spineAddress (x : ℕ → SpineStep) : ℕ → Address
  | 0 => []
  | n + 1 => spineAddress x n ++ [(x n).1.2]

/-- Overwrite exactly the coordinates on the distinguished spine. -/
def spinalField (x : ℕ → SpineStep) (f : Offspring) : Offspring :=
  fun u => if u = spineAddress x u.length then (x u.length).1.1 else f u

/-- Prune the raw field with size-biased spinal coordinates into a canonical tree. -/
def spinalTree (x : ℕ → SpineStep) (f : Offspring) : Tree :=
  prune (spinalField x f)

private theorem spineAddress_length (x : ℕ → SpineStep) (n : ℕ) :
    (spineAddress x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spineAddress, ih]

private theorem measurableSet_spineAddress_eq (n : ℕ) (u : Address) :
    MeasurableSet {x : ℕ → SpineStep | spineAddress x n = u} := by
  induction n generalizing u with
  | zero =>
    cases u with
    | nil => simp [spineAddress]
    | cons j u => simp [spineAddress]
  | succ n ih =>
    cases u using List.reverseRecOn with
    | nil => simp [spineAddress]
    | append_singleton v j =>
      have he : {x : ℕ → SpineStep | spineAddress x (n + 1) = v ++ [j]} =
          {x | spineAddress x n = v} ∩ {x | (x n).1.2 = j} := by
        ext x
        simp [spineAddress]
      rw [he]
      apply (ih v).inter
      exact (measurable_snd.comp (measurable_subtype_coe.comp (measurable_pi_apply n)))
        (measurableSet_singleton j)

private theorem measurable_spinalField :
    Measurable (fun z : (ℕ → SpineStep) × Offspring => spinalField z.1 z.2) := by
  apply Measurable.of_eval
  intro u
  apply Measurable.ite
  · simpa [eq_comm] using
      (measurableSet_spineAddress_eq u.length u).preimage measurable_fst
  · fun_prop
  · exact (measurable_pi_apply u).comp measurable_snd

/-- Measurable for the product σ-algebra on `(ℕ → SpineStep) × Offspring`, where `SpineStep`
carries the subtype σ-algebra from `ℕ × ℕ`, `Offspring = List ℕ → ℕ` carries the product
σ-algebra, and `Tree` carries its existing subtype σ-algebra induced by the product σ-algebra on
`Offspring`.
-/
theorem measurable_spinalTree :
    Measurable (fun z : (ℕ → SpineStep) × Offspring => spinalTree z.1 z.2) := by
  exact measurable_prune.comp measurable_spinalField

private theorem degree_spinalTree (x : ℕ → SpineStep) (f : Offspring) :
    degree (spinalTree x f) = (x 0).1.1 := by
  simp [spinalTree, spinalField, spineAddress]

private theorem spineAddress_succ (x : ℕ → SpineStep) (n : ℕ) :
    spineAddress x (n + 1) =
      (x 0).1.2 :: spineAddress (fun m => x (m + 1)) n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change spineAddress x (n + 1) ++ [(x (n + 1)).1.2] = _
    rw [ih]
    rfl

private theorem child_spinalTree (x : ℕ → SpineStep) (f : Offspring) :
    child (spinalTree x f) (x 0).1.2 =
      spinalTree (fun n => x (n + 1)) (fun v => f ((x 0).1.2 :: v)) := by
  rw [spinalTree, child_prune]
  have hj : 1 ≤ (x 0).1.2 ∧ (x 0).1.2 ≤ spinalField x f [] := by
    simpa [spinalField, spineAddress] using (x 0).2
  rw [ite_eq_left hj]
  congr 1
  funext u
  simp only [spinalField, List.length_cons]
  have haddr : (x 0).1.2 :: u = spineAddress x (u.length + 1) ↔
      u = spineAddress (fun n => x (n + 1)) u.length := by
    rw [spineAddress_succ]
    simp
  by_cases hu : (x 0).1.2 :: u = spineAddress x (u.length + 1)
  · rw [ite_eq_left hu, ite_eq_left (haddr.mp hu)]
  · rw [ite_eq_right hu, ite_eq_right (fun h => hu (haddr.mpr h))]

/-- The distinguished address is present at every finite depth, for every raw field. -/
theorem present_spineAddress (x : ℕ → SpineStep) (f : Offspring) (n : ℕ) :
    Present (spinalTree x f) (spineAddress x n) := by
  induction n generalizing x f with
  | zero => trivial
  | succ n ih =>
    rw [spineAddress_succ, present_cons, degree_spinalTree, child_spinalTree]
    exact ⟨(x 0).2.1, (x 0).2.2, ih (fun m => x (m + 1))
      (fun v => f ((x 0).1.2 :: v))⟩

/-- Every tree produced by the explicit construction has infinitely many vertices. -/
theorem not_finiteVertices_spinalTree (x : ℕ → SpineStep) (f : Offspring) :
    ¬ FiniteVertices (spinalTree x f) := by
  intro hfin
  have hinj : Function.Injective (spineAddress x) := by
    intro m n h
    have hl := congrArg List.length h
    simpa only [spineAddress_length] using hl
  have hmem : ∀ n, spineAddress x n ∈ {u | Present (spinalTree x f) u} :=
    fun n => present_spineAddress x f n
  exact (Set.infinite_of_injective_forall_mem hinj hmem) hfin

/-- Joint law of the constructed tree and its observable one-based spinal index sequence. The
independent raw field supplies every off-spine subtree. -/
noncomputable def jointLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    Measure (Tree × (ℕ → ℕ)) :=
  ((Measure.infinitePi (fun _ : ℕ => (spineStepLaw μ hm0 hmfin).toMeasure)).prod
    (offspringFieldLaw μ)).map
      (fun z => (spinalTree z.1 z.2, fun n => (z.1 n).1.2))

private theorem measurable_jointPair :
    Measurable (fun z : (ℕ → SpineStep) × Offspring =>
      (spinalTree z.1 z.2, fun n => (z.1 n).1.2)) := by
  apply measurable_spinalTree.prodMk
  apply Measurable.of_eval
  intro n
  fun_prop

/-- The constructed joint law is a probability measure. -/
instance jointLaw_probability (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    IsProbabilityMeasure (jointLaw μ hm0 hmfin) := by
  unfold jointLaw
  infer_instance

/-- The tree marginal of the explicit size-biased spinal construction. -/
noncomputable def treeLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) : Measure Tree :=
  (jointLaw μ hm0 hmfin).map Prod.fst

/-- The constructed tree law is a probability measure. -/
instance treeLaw_probability (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    IsProbabilityMeasure (treeLaw μ hm0 hmfin) := by
  unfold treeLaw
  infer_instance

/-- The root degree under `treeLaw` has exactly the size-biased offspring law. -/
theorem treeLaw_map_degree (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    (treeLaw μ hm0 hmfin).map degree = (sizeBiased μ hm0 hmfin).toMeasure := by
  let X := Measure.infinitePi (fun _ : ℕ => (spineStepLaw μ hm0 hmfin).toMeasure)
  let F := offspringFieldLaw μ
  have hmap : (X.prod F).map (fun z => (z.1 0).1.1) =
      (spineStepLaw μ hm0 hmfin).toMeasure.map (fun p => p.1.1) := by
    have hfst : (X.prod F).map (fun z => z.1 0) =
        (spineStepLaw μ hm0 hmfin).toMeasure := by
      rw [show (fun z : (ℕ → SpineStep) × Offspring => z.1 0) =
        (fun x : ℕ → SpineStep => x 0) ∘ Prod.fst from rfl]
      rw [← Measure.map_map (measurable_pi_apply 0) measurable_fst]
      simp [X, Measure.infinitePi_map_eval]
    calc
      _ = ((X.prod F).map (fun z => z.1 0)).map (fun p : SpineStep => p.1.1) :=
        (Measure.map_map (measurable_fst.comp measurable_subtype_coe)
          ((measurable_pi_apply 0).comp measurable_fst)).symm
      _ = _ := by rw [hfst]
  rw [treeLaw, jointLaw, Measure.map_map continuous_degree.measurable measurable_fst,
    Measure.map_map (continuous_degree.measurable.comp measurable_fst) measurable_jointPair]
  change (X.prod F).map (fun z => degree (spinalTree z.1 z.2)) = _
  rw [show (fun z : (ℕ → SpineStep) × Offspring => degree (spinalTree z.1 z.2)) =
    (fun z => (z.1 0).1.1) by funext z; exact degree_spinalTree z.1 z.2]
  rw [hmap]
  calc
    _ = ((spineStepLaw μ hm0 hmfin).map (fun p => p.1.1)).toMeasure :=
      PMF.toMeasure_map _ _ (measurable_fst.comp measurable_subtype_coe)
    _ = _ := by rw [spineStepLaw_map_fst]

/-- The equivalence between a sequence and its head and tail. -/
private noncomputable def natSplit (α : Type) [MeasurableSpace α] : (ℕ → α) ≃ᵐ α × (ℕ → α) where
  toFun x := (x 0, fun n => x (n + 1))
  invFun z := fun n => match n with | 0 => z.1 | n + 1 => z.2 n
  left_inv x := by funext n; cases n <;> rfl
  right_inv z := rfl
  measurable_toFun := by
    change Measurable (fun x : ℕ → α => (x 0, fun n => x (n + 1)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : α × (ℕ → α) =>
      fun n => match n with | 0 => z.1 | n + 1 => z.2 n)
    apply Measurable.of_eval
    intro n
    cases n <;> fun_prop

private theorem natSplit_apply {α : Type} [MeasurableSpace α] (x : ℕ → α) :
    natSplit α x = (x 0, fun n => x (n + 1)) := rfl

private theorem map_natSplit {α : Type} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.infinitePi (fun _ : ℕ => ν)).map (natSplit α) =
      ν.prod (Measure.infinitePi (fun _ : ℕ => ν)) := by
  let P : Measure (ℕ → α) := Measure.infinitePi (fun _ : ℕ => ν)
  let S : Set ℕ := {0}
  let T : Set ℕ := {n | n ≠ 0}
  let eT : ℕ ≃ T :=
    { toFun := fun n => ⟨n + 1, by simp [T]⟩
      invFun := fun n => n.1 - 1
      left_inv := fun n => by simp
      right_inv := fun n => by
        apply Subtype.ext
        change n.1 - 1 + 1 = n.1
        have hn : n.1 ≠ 0 := n.2
        omega }
  let hhead : ((i : S) → α) → α := fun x => x ⟨0, by simp [S]⟩
  let htail : ((i : T) → α) → (ℕ → α) :=
    MeasurableEquiv.piCongrLeft (fun _ : ℕ => α) eT.symm
  have hdisj : Disjoint S T := by
    simp [S, T]
  have hi : iIndepFun (fun i (x : ℕ → α) => x i) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ (a : α) => a) (by fun_prop)
  have hb := hi.indepFun_set S T hdisj (by fun_prop)
  have hc : IndepFun (fun x : ℕ → α => x 0) (fun x : ℕ → α => fun n => x (n + 1)) P := by
    have htm : Measurable htail := MeasurableEquiv.measurable _
    have hh := hb.comp (by fun_prop : Measurable hhead) htm
    have hfun : (fun x : ℕ → α => fun n => x (n + 1)) =
        htail ∘ (fun a (i : T) => a i) := by
      funext x n
      simpa [htail, eT] using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ => α) eT.symm
        (fun i : T => x i) (eT n)).symm
    convert hh using 1
    rfl
  have htail_law : P.map (fun x : ℕ → α => fun n => x (n + 1)) =
      Measure.infinitePi (fun _ : ℕ => ν) := by
    have hr : P.map (fun x (i : T) => x i) = Measure.infinitePi (fun _ : T => ν) := by
      change P.map T.domRestrict = _
      simpa [P] using (Measure.infinitePi_map_restrict' (fun _ : ℕ => ν) (I := T))
    have hfun : (fun x : ℕ → α => fun n => x (n + 1)) =
        htail ∘ (fun a (i : T) => a i) := by
      funext x n
      simpa [htail, eT] using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ => α) eT.symm
        (fun i : T => x i) (eT n)).symm
    rw [hfun]
    calc
      _ = (P.map (fun x (i : T) => x i)).map htail :=
        (Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)).symm
      _ = _ := by
        rw [hr]
        exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => ν) eT.symm
  have hhead_law : P.map (fun x : ℕ → α => x 0) = ν := by
    exact Measure.infinitePi_map_eval (fun _ : ℕ => ν) 0
  have hm := hc.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (Measurable.of_eval fun n => measurable_pi_apply (n + 1)).aemeasurable
  change P.map (fun x : ℕ → α => (x 0, fun n => x (n + 1))) = _
  rw [hm, hhead_law, htail_law]

/-- Cons a root step onto a shifted spinal sequence. -/
private def stepCons (p : SpineStep) (x : ℕ → SpineStep) : ℕ → SpineStep
  | 0 => p
  | n + 1 => x n

private theorem natSplit_stepCons (p : SpineStep) (x : ℕ → SpineStep) :
    natSplit SpineStep (stepCons p x) = (p, x) := by
  rw [natSplit_apply]
  rfl

private theorem stepCons_zero (p : SpineStep) (x : ℕ → SpineStep) :
    stepCons p x 0 = p := rfl

private theorem stepCons_succ (p : SpineStep) (x : ℕ → SpineStep) (n : ℕ) :
    stepCons p x (n + 1) = x n := rfl

private theorem degree_spinalTree_stepCons (p : SpineStep) (x : ℕ → SpineStep) (f : Offspring) :
    degree (spinalTree (stepCons p x) f) = p.1.1 := by
  rw [degree_spinalTree]
  rfl

private theorem child_spinalTree_stepCons (p : SpineStep) (x : ℕ → SpineStep) (f : Offspring) :
    child (spinalTree (stepCons p x) f) p.1.2 = spinalTree x (fun v => f (p.1.2 :: v)) := by
  convert child_spinalTree (stepCons p x) f using 1 <;> rfl

private theorem child_spinalTree_stepCons_ne {k : ℕ}
    (p : SpineStep) (hp : p.1.1 = k) (x : ℕ → SpineStep) (f : Offspring)
    (i : Fin k) (hij : p.1.2 ≠ i.val + 1) :
    child (spinalTree (stepCons p x) f) (i.val + 1) =
      prune (fun v => f ((i.val + 1) :: v)) := by
  rw [spinalTree, child_prune]
  have hvalid : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ spinalField (stepCons p x) f [] := by
    rw [show spinalField (stepCons p x) f [] = k by simp [spinalField, spineAddress, stepCons, hp]]
    exact ⟨by omega, by omega⟩
  rw [ite_eq_left hvalid]
  congr 1
  funext u
  simp only [spinalField, List.length_cons]
  have hne : (i.val + 1) :: u ≠ spineAddress (stepCons p x) (u.length + 1) := by
    rw [spineAddress_succ]
    intro h
    exact hij (List.cons.inj h).1.symm
  rw [ite_eq_right hne]


private theorem fixedStepLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    {k : ℕ} (j : Fin k) (E : Fin k → Set Tree) (hE : ∀ i, MeasurableSet (E i))
    (S : Set (ℕ → ℕ)) (hS : MeasurableSet S) :
    let p : SpineStep := ⟨(k, j.val + 1), by omega⟩
    ((Measure.infinitePi (fun _ : ℕ => (spineStepLaw μ hm0 hmfin).toMeasure)).prod
      (offspringFieldLaw μ))
      {z | degree (spinalTree (stepCons p z.1) z.2) = k ∧
        (stepCons p z.1 0).1.2 = j.val + 1 ∧
        (∀ i, child (spinalTree (stepCons p z.1) z.2) (i.val + 1) ∈ E i) ∧
        (fun n => (stepCons p z.1 (n + 1)).1.2) ∈ S} =
      jointLaw μ hm0 hmfin (E j ×ˢ S) *
        ∏ i ∈ Finset.univ.erase j, bienaymeLaw μ (E i) := by
  intro p
  classical
  let X := Measure.infinitePi (fun _ : ℕ => (spineStepLaw μ hm0 hmfin).toMeasure)
  let F := offspringFieldLaw μ
  let C := ∏ i ∈ Finset.univ.erase j, bienaymeLaw μ (E i)
  let A : Set ((ℕ → SpineStep) × Offspring) :=
    {z | (spinalTree z.1 (fun v => z.2 ((j.val + 1) :: v)),
      fun n => (z.1 n).1.2) ∈ E j ×ˢ S ∧
      ∀ i, (if i = j then spinalTree z.1 (fun v => z.2 ((j.val + 1) :: v))
        else prune (fun v => z.2 ((i.val + 1) :: v))) ∈ E i}
  have hroot : {z : (ℕ → SpineStep) × Offspring |
      degree (spinalTree (stepCons p z.1) z.2) = k ∧
      (stepCons p z.1 0).1.2 = j.val + 1 ∧
      (∀ i, child (spinalTree (stepCons p z.1) z.2) (i.val + 1) ∈ E i) ∧
      (fun n => (stepCons p z.1 (n + 1)).1.2) ∈ S} = A := by
    ext z
    have hd : degree (spinalTree (stepCons p z.1) z.2) = k :=
      degree_spinalTree_stepCons p z.1 z.2
    have hj : child (spinalTree (stepCons p z.1) z.2) (j.val + 1) =
        spinalTree z.1 (fun v => z.2 ((j.val + 1) :: v)) := by
      convert child_spinalTree_stepCons p z.1 z.2 using 1
    have hc : ∀ i, i ≠ j → child (spinalTree (stepCons p z.1) z.2) (i.val + 1) =
        prune (fun v => z.2 ((i.val + 1) :: v)) := by
      intro i hi
      apply child_spinalTree_stepCons_ne p (by rfl) z.1 z.2 i
      intro h
      apply hi
      apply Fin.ext
      change j.val + 1 = i.val + 1 at h
      omega
    simp only [Set.mem_ofPred_eq, A, Set.mem_prod, hd, stepCons_zero, p,
      true_and, stepCons_succ]
    constructor
    · rintro ⟨hch, hs⟩
      refine ⟨⟨?_, hs⟩, fun i => ?_⟩
      · rw [← hj]
        exact hch j
      · by_cases hi : i = j
        · subst i
          rw [ite_eq_left rfl, ← hj]
          exact hch j
        · rw [ite_eq_right hi, ← hc i hi]
          exact hch i
    · rintro ⟨⟨he, hs⟩, hch⟩
      refine ⟨fun i => ?_, hs⟩
      by_cases hi : i = j
      · subst i
        change child (spinalTree (stepCons p z.1) z.2) (j.val + 1) ∈ E j
        rw [hj]
        exact he
      · rw [hc i hi]
        simpa [hi] using hch i
  rw [hroot]
  have hmeasA : MeasurableSet A := by
    have ht : Measurable (fun z : (ℕ → SpineStep) × Offspring =>
        spinalTree z.1 (fun v => z.2 ((j.val + 1) :: v))) := by
      simpa only [Function.comp_def] using measurable_spinalTree.comp
        (measurable_fst.prodMk (Measurable.of_eval fun v =>
          (measurable_pi_apply ((j.val + 1) :: v)).comp measurable_snd))
    have hs : Measurable (fun z : (ℕ → SpineStep) × Offspring =>
        fun n => (z.1 n).1.2) := by fun_prop
    change MeasurableSet ({z : (ℕ → SpineStep) × Offspring |
      (spinalTree z.1 (fun v => z.2 ((j.val + 1) :: v)),
        fun n => (z.1 n).1.2) ∈ E j ×ˢ S} ∩ {z | ∀ i,
      (if i = j then spinalTree z.1 (fun v => z.2 ((j.val + 1) :: v))
        else prune (fun v => z.2 ((i.val + 1) :: v))) ∈ E i})
    apply MeasurableSet.inter
    · exact ((hE j).prod hS).preimage (ht.prodMk hs)
    · rw [show {z : (ℕ → SpineStep) × Offspring | ∀ i,
          (if i = j then spinalTree z.1 (fun v => z.2 ((j.val + 1) :: v))
            else prune (fun v => z.2 ((i.val + 1) :: v))) ∈ E i} =
          ⋂ i, {z | (if i = j then spinalTree z.1 (fun v => z.2 ((j.val + 1) :: v))
            else prune (fun v => z.2 ((i.val + 1) :: v))) ∈ E i} by ext z; simp]
      apply MeasurableSet.iInter
      intro i
      by_cases hi : i = j
      · subst i
        simp only
        exact (hE j).preimage ht
      · change MeasurableSet ((fun z : (ℕ → SpineStep) × Offspring =>
          (if i = j then spinalTree z.1 (fun v => z.2 ((j.val + 1) :: v))
            else prune (fun v => z.2 ((i.val + 1) :: v)))) ⁻¹' E i)
        simp only [ite_eq_right hi]
        exact (hE i).preimage (measurable_prune.comp (Measurable.of_eval fun v =>
          (measurable_pi_apply ((i.val + 1) :: v)).comp measurable_snd))
  let R : Offspring → (Fin (k + 1) → Offspring) :=
    fun f i u => f (branchAddress k (i, u))
  let Q := Measure.pi (fun _ : Fin (k + 1) => F)
  let B : (ℕ → SpineStep) → Fin (k + 1) → Set Offspring := fun y =>
    Fin.cases Set.univ (fun i => if i = j then
      spinalTree y ⁻¹' E j else prune ⁻¹' E i)
  let D : Set ((ℕ → SpineStep) × (Fin (k + 1) → Offspring)) :=
    {z | (spinalTree z.1 (z.2 j.succ), fun n => (z.1 n).1.2) ∈ E j ×ˢ S ∧
      ∀ i, (if i = j then spinalTree z.1 (z.2 j.succ)
        else prune (z.2 i.succ)) ∈ E i}
  have hR : F.map R = Q := by
    exact iid_branch_groups μ k
  have hbase : (X.prod F).map (Prod.map id R) = X.prod Q := by
    rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop : Measurable R), hR,
      Measure.map_id]
  have hD : MeasurableSet D := by
    have ht : Measurable (fun z : (ℕ → SpineStep) × (Fin (k + 1) → Offspring) =>
        spinalTree z.1 (z.2 j.succ)) := by
      simpa only [Function.comp_def] using measurable_spinalTree.comp
        (measurable_fst.prodMk ((measurable_pi_apply j.succ).comp measurable_snd))
    have hs : Measurable (fun z : (ℕ → SpineStep) × (Fin (k + 1) → Offspring) =>
        fun n => (z.1 n).1.2) := by fun_prop
    change MeasurableSet ({z : (ℕ → SpineStep) × (Fin (k + 1) → Offspring) |
      (spinalTree z.1 (z.2 j.succ), fun n => (z.1 n).1.2) ∈ E j ×ˢ S} ∩ {z |
      ∀ i, (if i = j then spinalTree z.1 (z.2 j.succ) else prune (z.2 i.succ)) ∈ E i})
    apply MeasurableSet.inter
    · exact ((hE j).prod hS).preimage (ht.prodMk hs)
    · rw [show {z : (ℕ → SpineStep) × (Fin (k + 1) → Offspring) |
          ∀ i, (if i = j then spinalTree z.1 (z.2 j.succ) else prune (z.2 i.succ)) ∈ E i} =
          ⋂ i, {z | (if i = j then spinalTree z.1 (z.2 j.succ)
            else prune (z.2 i.succ)) ∈ E i} by ext z; simp]
      apply MeasurableSet.iInter
      intro i
      by_cases hi : i = j
      · subst i
        simp only
        exact (hE j).preimage ht
      · change MeasurableSet ((fun z : (ℕ → SpineStep) × (Fin (k + 1) → Offspring) =>
          (if i = j then spinalTree z.1 (z.2 j.succ) else prune (z.2 i.succ))) ⁻¹' E i)
        simp only [ite_eq_right hi]
        exact (hE i).preimage (measurable_prune.comp ((measurable_pi_apply i.succ).comp
          measurable_snd))
  have hpre : (Prod.map id R) ⁻¹' D = A := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, D, A, R]
    simp [branchAddress]
  have hB : ∀ y i, MeasurableSet (B y i) := by
    intro y i
    refine Fin.cases MeasurableSet.univ (fun i => ?_) i
    by_cases hi : i = j
    · subst i
      simp only [B, Fin.cases_succ]
      exact (hE j).preimage (measurable_spinalTree.comp (measurable_const.prodMk measurable_id))
    · simp only [B, Fin.cases_succ, ite_eq_right hi]
      exact (hE i).preimage measurable_prune
  have hinner (y : ℕ → SpineStep) : Q (Prod.mk y ⁻¹' D) =
      (if (fun n => (y n).1.2) ∈ S then F (spinalTree y ⁻¹' E j) else 0) * C := by
    have hset : Prod.mk y ⁻¹' D = if (fun n => (y n).1.2) ∈ S
        then Set.pi Set.univ (B y) else ∅ := by
      ext g
      by_cases hy : (fun n => (y n).1.2) ∈ S
      · simp only [Set.mem_preimage, Set.mem_prod, hy, ite_eq_left,
          Set.mem_pi, Set.mem_univ, forall_true_left, D]
        constructor
        · rintro ⟨he, hc⟩
          intro i
          refine Fin.cases ?_ (fun i => ?_) i
          · trivial
          · by_cases hi : i = j
            · subst i
              simpa [B] using he.1
            · simpa [B, hi] using hc i
        · intro hg
          have hc : ∀ i, (if i = j then spinalTree y (g j.succ) else prune (g i.succ)) ∈ E i := by
            intro i
            by_cases hi : i = j
            · subst i
              simpa [B] using hg j.succ
            · simpa [B, hi] using hg i.succ
          exact ⟨⟨by simpa [B] using hg j.succ, hy⟩, hc⟩
      · simp [D, hy]
    rw [hset]
    by_cases hy : (fun n => (y n).1.2) ∈ S
    · rw [ite_eq_left hy, ite_eq_left hy]
      change (Measure.pi (fun _ : Fin (k + 1) => F)) (Set.pi Set.univ (B y)) = _
      rw [Measure.pi_pi (fun _ : Fin (k + 1) => F) (B y), Fin.prod_univ_succ]
      simp only [B, Fin.cases_zero, measure_univ, one_mul, Fin.cases_succ]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
      exact (Measure.map_apply measurable_prune (hE i)).symm
    · rw [ite_eq_right hy, ite_eq_right hy]
      simp
  calc
    (X.prod F) A = ((X.prod F).map (Prod.map id R)) D := by
      rw [Measure.map_apply (by fun_prop) hD, hpre]
    _ = (X.prod Q) D := by rw [hbase]
    _ = ∫⁻ y, Q (Prod.mk y ⁻¹' D) ∂X := Measure.prod_apply hD
    _ = ∫⁻ y, (if (fun n => (y n).1.2) ∈ S then F (spinalTree y ⁻¹' E j) else 0) * C ∂X := by
      apply lintegral_congr
      intro y
      exact hinner y
    _ = (∫⁻ y, if (fun n => (y n).1.2) ∈ S then F (spinalTree y ⁻¹' E j) else 0 ∂X) * C := by
      apply lintegral_mul_const
      apply Measurable.ite (hS.preimage (Measurable.of_eval fun n =>
        measurable_snd.comp (measurable_subtype_coe.comp (measurable_pi_apply n))))
      · exact measurable_measure_prodMk_left ((hE j).preimage measurable_spinalTree)
      · exact measurable_const
    _ = jointLaw μ hm0 hmfin (E j ×ˢ S) * C := by
      congr 1
      rw [jointLaw, Measure.map_apply measurable_jointPair ((hE j).prod hS)]
      change _ = (X.prod F) ((fun z : (ℕ → SpineStep) × Offspring =>
        (spinalTree z.1 z.2, fun n => (z.1 n).1.2)) ⁻¹' (E j ×ˢ S))
      rw [Measure.prod_apply (((hE j).prod hS).preimage measurable_jointPair)]
      apply lintegral_congr
      intro y
      by_cases hy : (fun n => (y n).1.2) ∈ S
      · rw [ite_eq_left hy]
        apply congrArg F
        ext f
        simp [hy]
      · rw [ite_eq_right hy]
        have he : Prod.mk y ⁻¹' (fun z : (ℕ → SpineStep) × Offspring =>
            (spinalTree z.1 z.2, fun n => (z.1 n).1.2)) ⁻¹' (E j ×ˢ S) = ∅ := by
          ext f
          simp [hy]
        rw [he]
        simp


private theorem natSplit_symm_stepCons (p : SpineStep) (x : ℕ → SpineStep) :
    (natSplit SpineStep).symm (p, x) = stepCons p x := by
  funext n
  cases n <;> rfl

/-- Root branching for the constructed joint law. On root degree `k` and distinguished child `j`,
the distinguished subtree and shifted spine have law `jointLaw`; every other subtree is an
independent ordinary BGW tree. Both the finite family of child events and the spine event are
measurable. The type `j : Fin k` also enforces `k ≥ 1` and `1 ≤ j.val + 1 ≤ k`. -/
theorem jointLaw_root (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    {k : ℕ} (j : Fin k) (E : Fin k → Set Tree) (hE : ∀ i, MeasurableSet (E i))
    (S : Set (ℕ → ℕ)) (hS : MeasurableSet S) :
    jointLaw μ hm0 hmfin
      {z | degree z.1 = k ∧ z.2 0 = j.val + 1 ∧
        (∀ i, child z.1 (i.val + 1) ∈ E i) ∧ (fun n => z.2 (n + 1)) ∈ S} =
      (μ {k} / offspringMean μ) * jointLaw μ hm0 hmfin (E j ×ˢ S) *
        ∏ i ∈ Finset.univ.erase j, bienaymeLaw μ (E i) := by
  classical
  let p₀ : SpineStep := ⟨(k, j.val + 1), by omega⟩
  let H := (spineStepLaw μ hm0 hmfin).toMeasure
  let X := Measure.infinitePi (fun _ : ℕ => H)
  let F := offspringFieldLaw μ
  let A : Set (Tree × (ℕ → ℕ)) :=
    {z | degree z.1 = k ∧ z.2 0 = j.val + 1 ∧
      (∀ i, child z.1 (i.val + 1) ∈ E i) ∧ (fun n => z.2 (n + 1)) ∈ S}
  let G : (ℕ → SpineStep) × Offspring → Tree × (ℕ → ℕ) :=
    fun z => (spinalTree z.1 z.2, fun n => (z.1 n).1.2)
  let Gs : (SpineStep × (ℕ → SpineStep)) × Offspring → Tree × (ℕ → ℕ) :=
    fun z => G ((natSplit SpineStep).symm z.1, z.2)
  let Gr : SpineStep × ((ℕ → SpineStep) × Offspring) → Tree × (ℕ → ℕ) :=
    Gs ∘ MeasurableEquiv.prodAssoc.symm
  have hA : MeasurableSet A := by
    have hd : MeasurableSet {z : Tree × (ℕ → ℕ) | degree z.1 = k} :=
      (continuous_degree.measurable.comp measurable_fst) (measurableSet_singleton k)
    have hi : MeasurableSet {z : Tree × (ℕ → ℕ) | z.2 0 = j.val + 1} := by
      have hm : Measurable (fun z : Tree × (ℕ → ℕ) => z.2 0) :=
        (measurable_pi_apply 0).comp measurable_snd
      exact hm (measurableSet_singleton (j.val + 1))
    have hc : MeasurableSet {z : Tree × (ℕ → ℕ) |
        ∀ i, child z.1 (i.val + 1) ∈ E i} := by
      rw [show {z : Tree × (ℕ → ℕ) | ∀ i, child z.1 (i.val + 1) ∈ E i} =
        ⋂ i, (fun z => child z.1 (i.val + 1)) ⁻¹' E i by ext z; simp]
      exact MeasurableSet.iInter fun i => (hE i).preimage
        ((continuous_child (i.val + 1)).measurable.comp measurable_fst)
    have hs : MeasurableSet {z : Tree × (ℕ → ℕ) | (fun n => z.2 (n + 1)) ∈ S} :=
      hS.preimage (Measurable.of_eval fun n => (measurable_pi_apply (n + 1)).comp measurable_snd)
    rw [show A = {z : Tree × (ℕ → ℕ) | degree z.1 = k} ∩
      {z | z.2 0 = j.val + 1} ∩
      {z | ∀ i, child z.1 (i.val + 1) ∈ E i} ∩
      {z | (fun n => z.2 (n + 1)) ∈ S} by
        ext z
        simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq]
        tauto]
    exact ((hd.inter hi).inter hc).inter hs
  have hG : Measurable G := measurable_jointPair
  have hGs : Measurable Gs := hG.comp
    ((((natSplit SpineStep).symm.measurable.comp measurable_fst).prodMk measurable_snd))
  have hGr : Measurable Gr := hGs.comp MeasurableEquiv.prodAssoc.symm.measurable
  have hsplit : (H.prod X).prod F = (X.prod F).map
      (Prod.map (natSplit SpineStep) id) := by
    rw [← Measure.map_prod_map _ _ (natSplit SpineStep).measurable measurable_id,
      Measure.map_id, map_natSplit]
  have hsplitInv : (X.prod F) = ((H.prod X).prod F).map
      (Prod.map (natSplit SpineStep).symm id) := by
    rw [hsplit]
    exact ((MeasurableEquiv.prodCongr (natSplit SpineStep)
      (MeasurableEquiv.refl Offspring)).map_symm_map).symm
  have hright : H.prod (X.prod F) = ((H.prod X).prod F).map
      MeasurableEquiv.prodAssoc := Measure.prodAssoc_prod.symm
  have hfibreSet (p : SpineStep) : Prod.mk p ⁻¹' (Gr ⁻¹' A) =
      {z : (ℕ → SpineStep) × Offspring |
        degree (spinalTree (stepCons p z.1) z.2) = k ∧
        (stepCons p z.1 0).1.2 = j.val + 1 ∧
        (∀ i, child (spinalTree (stepCons p z.1) z.2) (i.val + 1) ∈ E i) ∧
        (fun n => (stepCons p z.1 (n + 1)).1.2) ∈ S} := by
    ext z
    change (Gs ((p, z.1), z.2) ∈ A) ↔ _
    simp only [Set.mem_ofPred_eq, Gs, G, A, natSplit_symm_stepCons]
  have hfibre (p : SpineStep) : (X.prod F) (Prod.mk p ⁻¹' (Gr ⁻¹' A)) =
      if p = p₀ then jointLaw μ hm0 hmfin (E j ×ˢ S) *
        ∏ i ∈ Finset.univ.erase j, bienaymeLaw μ (E i) else 0 := by
    rw [hfibreSet]
    by_cases hp : p = p₀
    · subst p
      rw [ite_eq_left rfl]
      exact fixedStepLaw μ hm0 hmfin j E hE S hS
    · rw [ite_eq_right hp]
      have hp' : ¬(p.1.1 = k ∧ p.1.2 = j.val + 1) := by
        intro h
        apply hp
        apply Subtype.ext
        apply Prod.ext <;> simp [p₀, h.1, h.2]
      have he : {z : (ℕ → SpineStep) × Offspring |
          degree (spinalTree (stepCons p z.1) z.2) = k ∧
          (stepCons p z.1 0).1.2 = j.val + 1 ∧
          (∀ i, child (spinalTree (stepCons p z.1) z.2) (i.val + 1) ∈ E i) ∧
          (fun n => (stepCons p z.1 (n + 1)).1.2) ∈ S} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, degree_spinalTree_stepCons, stepCons_zero,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hd hi _ _
        exact hp' ⟨hd, hi⟩
      rw [he]
      simp
  change jointLaw μ hm0 hmfin A = _
  calc
    jointLaw μ hm0 hmfin A = ((H.prod X).prod F) (Gs ⁻¹' A) := by
      rw [jointLaw]
      change (X.prod F).map G A = _
      rw [hsplitInv, Measure.map_map hG]
      · change ((H.prod X).prod F).map Gs A = _
        rw [Measure.map_apply hGs hA]
      · exact (MeasurableEquiv.prodCongr (natSplit SpineStep).symm
          (MeasurableEquiv.refl Offspring)).measurable
    _ = (H.prod (X.prod F)) (Gr ⁻¹' A) := by
      rw [hright, Measure.map_apply MeasurableEquiv.prodAssoc.measurable
        (hA.preimage hGr)]
      rfl
    _ = ∫⁻ p, (X.prod F) (Prod.mk p ⁻¹' (Gr ⁻¹' A)) ∂H :=
      Measure.prod_apply (hA.preimage hGr)
    _ = ∫⁻ p, (if p = p₀ then jointLaw μ hm0 hmfin (E j ×ˢ S) *
        ∏ i ∈ Finset.univ.erase j, bienaymeLaw μ (E i) else 0) ∂H := by
      apply lintegral_congr
      exact hfibre
    _ = _ := by
      rw [lintegral_countable']
      simp only [ite_mul, zero_mul, tsum_ite_eq]
      rw [show H {p₀} = μ {k} / offspringMean μ by
        change (spineStepLaw μ hm0 hmfin).toMeasure {p₀} = _
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p₀),
          spineStepLaw_apply]]
      ac_rfl


end BGW.Spine
