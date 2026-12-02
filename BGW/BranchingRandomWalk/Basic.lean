/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.GenerationField
public import BGW.LocallyFinite.Groups

/-!
# Finite-generation branching random walks

A reproduction assigns real potential displacements to finitely many active children. An iid
field of reproductions determines a locally finite tree, positions, and exact-length increment
vectors. Active-coordinate restriction removes irrelevant junk coordinates.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## Basic carrier and active coordinates -/

/-- A finite offspring count with potential real displacements; only coordinates below the
count are active. -/
abbrev Reproduction := ℕ × (ℕ → ℝ)

/-- An arbitrary reproduction datum at every potential address; independence is imposed by
`fieldLaw`. -/
abbrev ReproductionField := Address → Reproduction

/-- Construct a reproduction from exactly its active finite vector, with zero in every junk
coordinate. -/
def ofActive (k : ℕ) (a : Fin k → ℝ) : Reproduction :=
  (k, fun i => if h : i < k then a ⟨i, h⟩ else 0)

/-- The active displacement vector of a reproduction. -/
def active (r : Reproduction) : Fin r.1 → ℝ := fun i => r.2 i

/-- Discard all displacement coordinates at and above the offspring count. -/
def restrictActive (r : Reproduction) : Reproduction := ofActive r.1 (active r)

/-- Agreement of the count and every active coordinate; junk coordinates are unconstrained. -/
def ActiveEq (r s : Reproduction) : Prop :=
  r.1 = s.1 ∧ ∀ i, i < r.1 → r.2 i = s.2 i

/-- Reflexivity of active-coordinate agreement. -/
theorem ActiveEq.refl (r : Reproduction) : ActiveEq r r := by
  exact ⟨rfl, fun _ _ => rfl⟩

/-- Symmetry of active-coordinate agreement. -/
theorem ActiveEq.symm {r s : Reproduction} (h : ActiveEq r s) : ActiveEq s r := by
  refine ⟨h.1.symm, fun i hi => ?_⟩
  have hi' : i < r.1 := h.1.symm ▸ hi
  exact (h.2 i hi').symm

/-- Transitivity of active-coordinate agreement. -/
theorem ActiveEq.trans {r s t : Reproduction} (hrs : ActiveEq r s) (hst : ActiveEq s t) :
    ActiveEq r t := by
  refine ⟨hrs.1.trans hst.1, fun i hi => ?_⟩
  exact (hrs.2 i hi).trans (hst.2 i (hrs.1 ▸ hi))

/-- The constructor retains the offspring count. -/
@[simp]
theorem ofActive_count (k : ℕ) (a : Fin k → ℝ) : (ofActive k a).1 = k := by
  rfl

/-- The constructor reads the active vector and returns zero on junk coordinates. -/
theorem ofActive_displacement (k : ℕ) (a : Fin k → ℝ) (i : ℕ) :
    (ofActive k a).2 i = if h : i < k then a ⟨i, h⟩ else 0 := by
  rfl

/-- An active coordinate of the constructed reproduction is the corresponding vector entry. -/
theorem ofActive_displacement_of_lt (k : ℕ) (a : Fin k → ℝ) {i : ℕ} (hi : i < k) :
    (ofActive k a).2 i = a ⟨i, hi⟩ := by
  simp [ofActive, hi]

/-- A coordinate at or above the constructed count is zero. -/
theorem ofActive_displacement_of_ge (k : ℕ) (a : Fin k → ℝ) {i : ℕ} (hi : k ≤ i) :
    (ofActive k a).2 i = 0 := by
  simp [ofActive, Nat.not_lt.mpr hi]

/-- Extracting the active vector undoes the constructor. -/
theorem active_ofActive (k : ℕ) (a : Fin k → ℝ) : active (ofActive k a) = a := by
  funext i
  exact ofActive_displacement_of_lt k a i.isLt

/-- Restriction retains the offspring count. -/
theorem restrictActive_count (r : Reproduction) : (restrictActive r).1 = r.1 := by
  rfl

/-- Restriction retains active coordinates and makes every junk coordinate zero. -/
theorem restrictActive_displacement (r : Reproduction) (i : ℕ) :
    (restrictActive r).2 i = if i < r.1 then r.2 i else 0 := by
  by_cases hi : i < r.1 <;> simp [restrictActive, ofActive, active, hi]

/-- Restriction retains every active displacement. -/
theorem active_restrictActive (r : Reproduction) : active (restrictActive r) = active r := by
  exact active_ofActive r.1 (active r)

/-- Discarding junk coordinates is idempotent. -/
theorem restrictActive_idem (r : Reproduction) :
    restrictActive (restrictActive r) = restrictActive r := by
  apply Prod.ext
  · rfl
  · funext i
    rw [restrictActive_displacement, restrictActive_displacement, restrictActive_count]
    split_ifs with hi
    · rfl
    · rfl

/-- A reproduction is unchanged by restriction exactly when all its junk coordinates vanish. -/
theorem restrictActive_eq_self_iff (r : Reproduction) :
    restrictActive r = r ↔ ∀ i, r.1 ≤ i → r.2 i = 0 := by
  constructor
  · intro h i hi
    have hi' : ¬i < r.1 := Nat.not_lt.mpr hi
    have hcoord := congrArg (fun s : Reproduction => s.2 i) h
    simpa [restrictActive_displacement, hi'] using hcoord.symm
  · intro h
    apply Prod.ext (restrictActive_count r)
    funext i
    by_cases hi : i < r.1
    · simp [restrictActive_displacement, hi]
    · simp [restrictActive_displacement, hi, h i (Nat.le_of_not_gt hi)]

/-- Equality after restriction characterizes agreement on all active coordinates. -/
theorem restrictActive_eq_restrictActive_iff (r s : Reproduction) :
    restrictActive r = restrictActive s ↔ ActiveEq r s := by
  constructor
  · intro h
    have hc : r.1 = s.1 := by
      have := congrArg Prod.fst h
      simpa only [restrictActive_count] using this
    refine ⟨hc, fun i hi => ?_⟩
    have hcoord := congrArg (fun t : Reproduction => t.2 i) h
    simpa [restrictActive_displacement, hi, hc ▸ hi] using hcoord
  · intro h
    apply Prod.ext (by simpa only [restrictActive_count] using h.1)
    funext i
    by_cases hi : i < r.1
    · have his : i < s.1 := h.1 ▸ hi
      simp [restrictActive_displacement, hi, his, h.2 i hi]
    · have his : ¬i < s.1 := by simpa only [← h.1] using hi
      simp [restrictActive_displacement, hi, his]

/-- Restriction is measurable on the standard product measurable space. -/
theorem measurable_restrictActive : Measurable restrictActive := by
  apply Measurable.prodMk measurable_fst
  apply Measurable.of_eval
  intro i
  exact Measurable.ite
    ((MeasurableSet.of_discrete (s := {k : ℕ | i < k})).preimage measurable_fst)
    ((measurable_pi_apply i).comp measurable_snd) measurable_const

/-! ## Labelled fields, trees, positions, and increments -/

/-- Prune the offspring-count coordinates of a labelled field to a locally finite tree. -/
def tree (ω : ReproductionField) : Tree := prune (fun u => (ω u).1)

/-- The entire labelled field below child `j`; absent-child values remain unused. -/
def subfield (ω : ReproductionField) (j : ℕ) : ReproductionField := fun u => ω (j :: u)

/-- Positions along addresses, adding displacement `j - 1` when descending to child `j`.
The definition is totalized at absent addresses; in particular, `j = 0` reads coordinate `0`
by natural subtraction. Presence guards the junk-invariance theorems. -/
def position (x : ℝ) (ω : ReproductionField) : Address → ℝ
  | [] => x
  | j :: u => position (x + (ω []).2 (j - 1)) (subfield ω j) u

/-- Displacements along an address, indexed by its exact length. The definition is totalized at
absent addresses; in particular, `j = 0` reads coordinate `0` by natural subtraction. -/
def increments (ω : ReproductionField) : (u : Address) → Fin u.length → ℝ
  | [] => Fin.elim0
  | j :: u => Fin.cons ((ω []).2 (j - 1)) (increments (subfield ω j) u)

/-- Cast path increments to a generation length using a proof of generation membership. -/
def incrementsOfMem (ω : ReproductionField) {n : ℕ} {u : Address}
    (hu : u ∈ generation (tree ω) n) : Fin n → ℝ :=
  fun i => increments ω u (Fin.cast ((mem_generation (tree ω) n u).mp hu).2.symm i)

/-- The root degree of the pruned labelled field is its root reproduction count. -/
theorem degree_tree (ω : ReproductionField) : degree (tree ω) = (ω []).1 := by
  rfl

/-- The position at the root is its initial value. -/
@[simp]
theorem position_nil (x : ℝ) (ω : ReproductionField) : position x ω [] = x := by
  rfl

/-- Descending to child `j` prepends displacement `j - 1`. -/
@[simp]
theorem position_cons (x : ℝ) (ω : ReproductionField) (j : ℕ) (u : Address) :
    position x ω (j :: u) = position (x + (ω []).2 (j - 1)) (subfield ω j) u := by
  rfl

/-- The empty address has the empty increment vector. -/
@[simp]
theorem increments_nil (ω : ReproductionField) : increments ω [] = Fin.elim0 := by
  rfl

/-- Increments at a cons address use `Fin.cons` with the new displacement first. -/
@[simp]
theorem increments_cons (ω : ReproductionField) (j : ℕ) (u : Address) :
    increments ω (j :: u) =
      Fin.cons ((ω []).2 (j - 1)) (increments (subfield ω j) u) := by
  rfl

/-- Position is the initial point plus the sum of the path increments. -/
theorem position_eq_add_sum_increments (x : ℝ) (ω : ReproductionField) (u : Address) :
    position x ω u = x + ∑ i, increments ω u i := by
  induction u generalizing x ω with
  | nil => simp
  | cons j u ih =>
    rw [position_cons, ih, increments_cons]
    change x + (ω []).2 (j - 1) + ∑ i : Fin u.length, increments (subfield ω j) u i =
      x + ∑ i : Fin (u.length + 1),
        Fin.cons ((ω []).2 (j - 1)) (increments (subfield ω j) u) i
    rw [Fin.sum_cons]
    abel

/-- Definitional equation for the generation-membership cast. -/
@[simp]
theorem incrementsOfMem_apply (ω : ReproductionField) {n : ℕ} {u : Address}
    (hu : u ∈ generation (tree ω) n) (i : Fin n) :
    incrementsOfMem ω hu i =
      increments ω u (Fin.cast ((mem_generation (tree ω) n u).mp hu).2.symm i) := by
  rfl

/-- The tree depends only on offspring counts, hence not on any displacement junk. -/
theorem tree_congr {ω ξ : ReproductionField} (h : ∀ u, (ω u).1 = (ξ u).1) :
    tree ω = tree ξ := by
  exact congrArg prune (funext h)

/-- At a present address, active-coordinate equality of the fields gives equal increments. -/
theorem increments_congr {ω ξ : ReproductionField} (h : ∀ u, ActiveEq (ω u) (ξ u))
    {u : Address} (hu : Present (tree ω) u) : increments ω u = increments ξ u := by
  induction u generalizing ω ξ with
  | nil => rfl
  | cons j u ih =>
    rw [increments_cons, increments_cons]
    congr 1
    · have hj : j ≤ (ω []).1 := by
        simpa only [degree_tree] using hu.2.1
      have hj0 : 1 ≤ j := hu.1
      exact (h []).2 (j - 1) (by omega)
    · apply ih (fun v => h (j :: v))
      have hj : 1 ≤ j ∧ j ≤ (ω []).1 :=
        ⟨hu.1, by simpa only [degree_tree] using hu.2.1⟩
      have hc : child (tree ω) j = tree (subfield ω j) :=
        (child_prune (fun u => (ω u).1) j).trans (ite_eq_left hj)
      change Present (tree (subfield ω j)) u
      rw [← hc]
      exact hu.2.2

/-- At a present address, active-coordinate equality of the fields gives equal positions. -/
theorem position_congr {ω ξ : ReproductionField} (h : ∀ u, ActiveEq (ω u) (ξ u)) (x : ℝ)
    {u : Address} (hu : Present (tree ω) u) : position x ω u = position x ξ u := by
  rw [position_eq_add_sum_increments, position_eq_add_sum_increments,
    increments_congr h hu]

/-- At a present address, active-coordinate equality gives equal cast increment vectors. -/
theorem incrementsOfMem_congr {ω ξ : ReproductionField}
    (h : ∀ u, ActiveEq (ω u) (ξ u)) {n : ℕ} {u : Address}
    (hu : u ∈ generation (tree ω) n) :
    incrementsOfMem ω hu =
      incrementsOfMem ξ (tree_congr (fun v => (h v).1) ▸ hu) := by
  funext i
  simp only [incrementsOfMem_apply]
  exact congrArg (fun f : Fin u.length → ℝ =>
    f (Fin.cast ((mem_generation (tree ω) n u).mp hu).2.symm i))
    (increments_congr h ((mem_generation (tree ω) n u).mp hu).1)

/-- An existing child's pruned tree is the tree of the corresponding subfield. -/
theorem child_tree_eq (ω : ReproductionField) {j : ℕ} (hj : 1 ≤ j ∧ j ≤ (ω []).1) :
    child (tree ω) j = tree (subfield ω j) := by
  exact child_prune (fun u => (ω u).1) j |>.trans (ite_eq_left hj)

/-- The pruned tree is measurable in the labelled field. -/
theorem measurable_tree : Measurable tree := by
  exact measurable_prune.comp (Measurable.of_eval fun u =>
    measurable_fst.comp (measurable_pi_apply u))

/-- Each shifted subfield `subfield ω j` is measurable for every `j : ℕ`, including the
non-child index `j = 0`. -/
theorem measurable_subfield (j : ℕ) :
    Measurable (fun ω : ReproductionField => subfield ω j) := by
  exact Measurable.of_eval fun u => measurable_pi_apply (j :: u)

/-- The position at each fixed address is measurable. -/
theorem measurable_position (x : ℝ) (u : Address) :
    Measurable (fun ω : ReproductionField => position x ω u) := by
  have h : Measurable (fun p : ℝ × ReproductionField => position p.1 p.2 u) := by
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
  exact h.comp (measurable_const.prodMk measurable_id)

/-- Each coordinate of the exact-length increment vector is measurable. -/
theorem measurable_increments (u : Address) (i : Fin u.length) :
    Measurable (fun ω : ReproductionField => increments ω u i) := by
  induction u with
  | nil => exact Fin.elim0 i
  | cons j u ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · exact (measurable_pi_apply (j - 1)).comp
        (measurable_snd.comp (measurable_pi_apply []))
    · simpa only [increments_cons, Fin.cons_succ, Function.comp_def] using
        (ih k).comp (measurable_subfield j)

/-! ## ReproductionField law and root decomposition -/

/-- The iid law of the full reproduction field. The probability instance is a domain guard:
`Measure.infinitePi` has a zero junk value outside this domain. -/
@[nolint unusedArguments]
def fieldLaw (L : Measure Reproduction) [IsProbabilityMeasure L] : Measure ReproductionField :=
  Measure.infinitePi (fun _ : Address => L)

/-- The full reproduction-field law is a probability measure. -/
instance fieldLaw_probability (L : Measure Reproduction) [IsProbabilityMeasure L] :
    IsProbabilityMeasure (fieldLaw L) := by
  unfold fieldLaw
  infer_instance

/-- The root reproduction has law `L`. -/
theorem fieldLaw_map_root (L : Measure Reproduction) [IsProbabilityMeasure L] :
    (fieldLaw L).map (fun ω => ω []) = L := by
  exact Measure.infinitePi_map_eval (fun _ : Address => L) []

/-- For every `j : ℕ`, including the non-child index `0`, the shifted subfield `subfield ω j`
has the full field law. The map `u ↦ j :: u` is injective, so this does not require an existing
child. -/
theorem fieldLaw_map_subfield (L : Measure Reproduction) [IsProbabilityMeasure L] (j : ℕ) :
    (fieldLaw L).map (fun ω => subfield ω j) = fieldLaw L := by
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Address => L) (f := fun u : Address => j :: u) List.cons_injective

/-- Pruning an iid reproduction field gives the existing Bienaymé law of its count marginals.
-/
theorem fieldLaw_map_tree (L : Measure Reproduction) [IsProbabilityMeasure L] :
    (fieldLaw L).map tree = bienaymeLaw (L.map Prod.fst) := by
  unfold tree fieldLaw bienaymeLaw offspringFieldLaw
  have hc : Measurable (fun ω : ReproductionField => fun u => (ω u).1) :=
    Measurable.of_eval fun u => measurable_fst.comp (measurable_pi_apply u)
  change Measure.map (prune ∘ fun ω : ReproductionField => fun u => (ω u).1)
    (Measure.infinitePi fun _ : Address => L) = _
  rw [← Measure.map_map measurable_prune hc,
    Measure.infinitePi_map_pi (fun _ : Address => L) (fun _ => measurable_fst)]

/-- Trees obtained from laws with the same count marginal have the same Bienaymé law. -/
theorem fieldLaw_map_tree_congr {L K : Measure Reproduction}
    [IsProbabilityMeasure L] [IsProbabilityMeasure K]
    (h : L.map Prod.fst = K.map Prod.fst) :
    (fieldLaw L).map tree = (fieldLaw K).map tree := by
  rw [fieldLaw_map_tree, fieldLaw_map_tree]
  simp only [h]

/-- At each fixed `k`, the `k + 1` groups `ω ∘ branchAddress k (i, ·)`, `i : Fin (k + 1)`,
are independent with law `fieldLaw L`. Group `0` carries the root and unused addresses, and groups
`1..k` carry the child fields. This is `iid_branch_groups'` applied to `L`. -/
theorem fieldLaw_branching (L : Measure Reproduction) [IsProbabilityMeasure L] (k : ℕ) :
    (fieldLaw L).map
        (fun ω (i : Fin (k + 1)) (u : Address) => ω (branchAddress k (i, u))) =
      Measure.pi (fun _ : Fin (k + 1) => fieldLaw L) := by
  exact iid_branch_groups' L k

/-- Restriction, not conditioning (no normalization; total mass `L {r | r.1 = k}`), of the
field law to root count `k`. Its image under `ω ↦ (ω [], (subfield ω (i + 1))_{i : Fin k})` is
the product of `L` restricted to `{r | r.1 = k}` and `k` independent copies of `fieldLaw L`.
No independence inside the root reproduction is assumed. -/
theorem fieldLaw_restrict_root (L : Measure Reproduction) [IsProbabilityMeasure L] (k : ℕ) :
    ((fieldLaw L).restrict {ω | (ω []).1 = k}).map
        (fun ω => (ω [], fun i : Fin k => subfield ω (i.val + 1))) =
      (L.restrict {r | r.1 = k}).prod (Measure.pi fun _ : Fin k => fieldLaw L) := by
  let H : ReproductionField → (Fin (k + 1) → ReproductionField) :=
    fun ω i u => ω (branchAddress k (i, u))
  let e := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (k + 1) => ReproductionField) 0
  let G : ReproductionField → Reproduction × (Fin k → ReproductionField) :=
    fun ω => (ω [], fun i : Fin k => subfield ω (i.val + 1))
  have hH : Measurable H := Measurable.of_eval fun i => Measurable.of_eval fun u =>
    measurable_pi_apply (branchAddress k (i, u))
  have hG : Measurable G := (measurable_pi_apply []).prodMk
    (Measurable.of_eval fun i => measurable_subfield (i.val + 1))
  have hjoint : (fieldLaw L).map G =
      L.prod (Measure.pi fun _ : Fin k => fieldLaw L) := by
    calc
      _ = ((fieldLaw L).map H).map (fun f => ((e f).1 [], (e f).2)) := by
        rw [Measure.map_map (by fun_prop) hH]
        rfl
      _ = (Measure.pi (fun _ : Fin (k + 1) => fieldLaw L)).map
          (fun f => ((e f).1 [], (e f).2)) := by rw [fieldLaw_branching]
      _ = ((Measure.pi (fun _ : Fin (k + 1) => fieldLaw L)).map e).map
          (fun p => (p.1 [], p.2)) := by
        rw [Measure.map_map (by fun_prop) e.measurable]
        rfl
      _ = ((fieldLaw L).prod (Measure.pi fun _ : Fin k => fieldLaw L)).map
          (fun p => (p.1 [], p.2)) := by
        rw [(measurePreserving_piFinSuccAbove
          (fun _ : Fin (k + 1) => fieldLaw L) 0).map_eq]
      _ = _ := by
        change Measure.map (Prod.map (fun f : ReproductionField => f []) id)
          ((fieldLaw L).prod (Measure.pi fun _ : Fin k => fieldLaw L)) = _
        rw [← Measure.map_prod_map _ _ (measurable_pi_apply []) measurable_id,
          fieldLaw_map_root, Measure.map_id]
  have hB : MeasurableSet {r : Reproduction | r.1 = k} :=
    (MeasurableSet.of_discrete (s := {k})).preimage measurable_fst
  have hpre : G ⁻¹' ({r : Reproduction | r.1 = k} ×ˢ Set.univ) =
      {ω | (ω []).1 = k} := by ext ω; simp [G]
  rw [← hpre, ← Measure.restrict_map hG (hB.prod MeasurableSet.univ), hjoint,
    ← Measure.restrict_prod_eq_prod_univ]
