/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Independence.InfinitePi

/-!
# Adaptive sampling without replacement from an independent field

A rule sees exactly the finite vector of values already read. The recursively defined history
starts with the empty vector and appends one newly sampled value at each step. The index rule
is total; there is no exceptional or default index. Instead, `FreshChoice` excludes rules which
repeat an earlier index on a `P`-conull set of paths. At history length zero, `Fin.elim0` is the
unique empty history.

The main theorem concludes `HasLaw`, rather than only a raw map equality: `HasLaw` records both
the product-law equality and the a.e. measurability of the sampled sequence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace BGW.Probability

/-- The values read before step `n`, in their order of reading. To form the history of length
`n + 1`, apply `choose n` to the length-`n` history and append the value read at step `n`. -/
def samplingHistory {ι α Ω : Type*} (choose : (n : ℕ) → (Fin n → α) → ι)
    (X : ι → Ω → α) : (n : ℕ) → Ω → (Fin n → α)
  | 0, _ => Fin.elim0
  | n + 1, ω => Fin.snoc (samplingHistory choose X n ω)
      (X (choose n (samplingHistory choose X n ω)) ω)

/-- The index read at step `n`; it depends only on the history of earlier values. -/
def sampledIndex {ι α Ω : Type*} (choose : (n : ℕ) → (Fin n → α) → ι)
    (X : ι → Ω → α) (n : ℕ) (ω : Ω) : ι :=
  choose n (samplingHistory choose X n ω)

/-- The value read at step `n`, sampled from the original field at `sampledIndex`. -/
def sampledValue {ι α Ω : Type*} (choose : (n : ℕ) → (Fin n → α) → ι)
    (X : ι → Ω → α) (n : ℕ) (ω : Ω) : α :=
  X (sampledIndex choose X n ω) ω

/-- Every finite-history selection function is measurable. -/
def MeasurableChoice {ι α : Type*} [MeasurableSpace ι] [MeasurableSpace α]
    (choose : (n : ℕ) → (Fin n → α) → ι) : Prop :=
  ∀ n, Measurable (choose n)

/-- On a `P`-full-measure set of paths, the newly selected index at every step differs from
every earlier one. The indices used by such an infinite fresh run force `ι` to be infinite.
This is a hypothesis on the path of `X`, not on `choose` alone. Quantification over
`k : Fin n` avoids decidable equality, finite-set membership and any junk value at the empty
history. -/
def FreshChoice {ι α Ω : Type*} [MeasurableSpace Ω]
    (choose : (n : ℕ) → (Fin n → α) → ι) (X : ι → Ω → α) (P : Measure Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ n (k : Fin n), sampledIndex choose X n ω ≠ sampledIndex choose X k ω


private def indexHistory {ι α Ω : Type*} (choose : (n : ℕ) → (Fin n → α) → ι)
    (X : ι → Ω → α) (n : ℕ) (ω : Ω) : Fin n → ι :=
  fun k => sampledIndex choose X k ω

private def indexCylinder {ι α : Type*} (choose : (n : ℕ) → (Fin n → α) → ι)
    {n : ℕ} (j : Fin n → ι) : Set (Fin n → α) :=
  {x | ∀ k : Fin n, choose k (fun l : Fin k => x (Fin.castLE k.isLt.le l)) = j k}

private lemma history_eq_of_mem_indexCylinder {ι α Ω : Type*}
    (choose : (n : ℕ) → (Fin n → α) → ι) (X : ι → Ω → α) {n : ℕ}
    (j : Fin n → ι) (ω : Ω)
    (h : (fun k => X (j k) ω) ∈ indexCylinder choose j) (k : Fin n) :
    sampledIndex choose X k ω = j k ∧
      samplingHistory choose X k ω =
        (fun l : Fin k => X (j (Fin.castLE k.isLt.le l)) ω) := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    induction k using Fin.induction with
    | zero =>
        constructor
        · change choose 0 (samplingHistory choose X 0 ω) = j 0
          have he : samplingHistory choose X 0 ω =
              (fun l : Fin 0 => X (j (Fin.castLE (by omega) l)) ω) :=
            Subsingleton.elim _ _
          rw [he]
          exact h 0
        · ext l
          exact Fin.elim0 l
    | succ k ih =>
        have hprev : choose (k : ℕ) (samplingHistory choose X k ω) =
            j k.castSucc := ih.1
        have ih' : samplingHistory choose X (k : ℕ) ω =
            (fun l : Fin k => X (j (Fin.castLE (Nat.le.step k.isLt.le) l)) ω) := ih.2
        have hh : samplingHistory choose X k.succ ω =
            (fun l : Fin k.succ => X (j (Fin.castLE k.succ.isLt.le l)) ω) := by
          change samplingHistory choose X (k + 1) ω = _
          rw [samplingHistory, hprev, ih']
          ext l
          refine Fin.lastCases ?_ (fun q => ?_) l
          · simp only [Fin.snoc_last]
            apply congrArg (fun q => X q ω)
            apply congrArg j
            apply Fin.ext
            rfl
          · simp only [Fin.snoc_castSucc]
            rfl
        refine ⟨?_, hh⟩
        change choose (k.succ : ℕ) (samplingHistory choose X k.succ ω) = j k.succ
        rw [hh]
        exact h k.succ

private lemma mem_indexCylinder_of_history {ι α Ω : Type*}
    (choose : (n : ℕ) → (Fin n → α) → ι) (X : ι → Ω → α) {n : ℕ}
    (j : Fin n → ι) (ω : Ω)
    (h : ∀ k : Fin n, sampledIndex choose X k ω = j k) :
    (fun k => X (j k) ω) ∈ indexCylinder choose j := by
  intro k
  have hh : samplingHistory choose X k ω =
      (fun l : Fin k => X (j (Fin.castLE k.isLt.le l)) ω) := by
    cases n with
    | zero => exact Fin.elim0 k
    | succ n =>
      induction k using Fin.induction with
      | zero =>
          ext l
          exact Fin.elim0 l
      | succ k ih =>
          have hprev : choose (k : ℕ) (samplingHistory choose X k ω) =
              j k.castSucc := h k.castSucc
          have ih' : samplingHistory choose X (k : ℕ) ω =
              (fun l : Fin k => X (j (Fin.castLE (Nat.le.step k.isLt.le) l)) ω) := ih
          change samplingHistory choose X (k + 1) ω = _
          rw [samplingHistory, hprev, ih']
          ext l
          refine Fin.lastCases ?_ (fun q => ?_) l
          · simp only [Fin.snoc_last]
            apply congrArg (fun q => X q ω)
            apply congrArg j
            apply Fin.ext
            rfl
          · simp only [Fin.snoc_castSucc]
            rfl
  have hk := h k
  rw [sampledIndex, hh] at hk
  exact hk

private lemma indexCylinder_preimage {ι α Ω : Type*}
    (choose : (n : ℕ) → (Fin n → α) → ι) (X : ι → Ω → α) {n : ℕ}
    (j : Fin n → ι) :
    (fun ω k => X (j k) ω) ⁻¹' indexCylinder choose j =
      indexHistory choose X n ⁻¹' {j} := by
  ext ω
  change (fun k => X (j k) ω) ∈ indexCylinder choose j ↔
    indexHistory choose X n ω = j
  constructor
  · intro h
    funext k
    exact (history_eq_of_mem_indexCylinder choose X j ω h k).1
  · intro h
    exact mem_indexCylinder_of_history choose X j ω (fun k => congrFun h k)

private lemma measurable_indexCylinder {ι α : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace α]
    (choose : (n : ℕ) → (Fin n → α) → ι) (hchoose : MeasurableChoice choose)
    {n : ℕ} (j : Fin n → ι) : MeasurableSet (indexCylinder choose j) := by
  rw [show indexCylinder choose j = ⋂ (k : Fin n), {x : Fin n → α |
      choose k (fun l : Fin k => x (Fin.castLE k.isLt.le l)) = j k} by
    ext x
    simp [indexCylinder]]
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.preimage (measurableSet_singleton (j k))
  exact (hchoose k).comp (measurable_pi_iff.2 fun l =>
    measurable_pi_apply (Fin.castLE k.isLt.le l))

private lemma measurable_indexedApply {ι α Ω : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace α]
    [MeasurableSpace Ω] (f : Ω → ι) (hf : Measurable f) (X : ι → Ω → α)
    (hX : ∀ i, Measurable (X i)) : Measurable (fun ω => X (f ω) ω) := by
  intro s hs
  rw [show (fun ω => X (f ω) ω) ⁻¹' s =
      ⋃ i, (f ⁻¹' {i} ∩ X i ⁻¹' s) by
    ext ω
    simp]
  exact MeasurableSet.iUnion fun i =>
    ((measurableSet_singleton i).preimage hf).inter (hs.preimage (hX i))

private lemma measurable_samplingHistory {ι α Ω : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace α]
    [MeasurableSpace Ω] (choose : (n : ℕ) → (Fin n → α) → ι)
    (X : ι → Ω → α) (hX : ∀ i, Measurable (X i))
    (hchoose : MeasurableChoice choose) : ∀ n, Measurable (samplingHistory choose X n)
  | 0 => Measurable.of_eval fun k => Fin.elim0 k
  | n + 1 => by
      have hprev := measurable_samplingHistory choose X hX hchoose n
      have hindex : Measurable (sampledIndex choose X n) :=
        (hchoose n).comp hprev
      have hvalue : Measurable (sampledValue choose X n) :=
        measurable_indexedApply _ hindex X hX
      apply Measurable.of_eval
      intro k
      refine Fin.lastCases ?_ (fun l => ?_) k
      · simp only [samplingHistory, Fin.snoc_last]
        exact hvalue
      · simpa [samplingHistory] using hprev.eval (a := l)

private lemma measurable_sampledIndex {ι α Ω : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace α]
    [MeasurableSpace Ω] (choose : (n : ℕ) → (Fin n → α) → ι)
    (X : ι → Ω → α) (hX : ∀ i, Measurable (X i))
    (hchoose : MeasurableChoice choose) (n : ℕ) :
    Measurable (sampledIndex choose X n) :=
  (hchoose n).comp (measurable_samplingHistory choose X hX hchoose n)

private lemma measurable_sampledValue {ι α Ω : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace α]
    [MeasurableSpace Ω] (choose : (n : ℕ) → (Fin n → α) → ι)
    (X : ι → Ω → α) (hX : ∀ i, Measurable (X i))
    (hchoose : MeasurableChoice choose) (n : ℕ) :
    Measurable (sampledValue choose X n) :=
  measurable_indexedApply _ (measurable_sampledIndex choose X hX hchoose n) X hX

private lemma measurable_indexHistory {ι α Ω : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace α]
    [MeasurableSpace Ω] (choose : (n : ℕ) → (Fin n → α) → ι)
    (X : ι → Ω → α) (hX : ∀ i, Measurable (X i))
    (hchoose : MeasurableChoice choose) (n : ℕ) :
    Measurable (indexHistory choose X n) :=
  Measurable.of_eval fun k => measurable_sampledIndex choose X hX hchoose k

private lemma fresh_injective_indexHistory {ι α Ω : Type*} [MeasurableSpace Ω]
    (choose : (n : ℕ) → (Fin n → α) → ι) (X : ι → Ω → α) (P : Measure Ω)
    (hfresh : FreshChoice choose X P) {n : ℕ} :
    ∀ᵐ ω ∂P, Function.Injective (indexHistory choose X n ω) := by
  filter_upwards [hfresh] with ω hω
  intro k l hkl
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hω l ⟨k, hlt⟩ hkl.symm
  · exact hω k ⟨l, hlt⟩ hkl

private lemma indexHistory_fiber_null_of_not_injective {ι α Ω : Type*} [MeasurableSpace Ω]
    (choose : (n : ℕ) → (Fin n → α) → ι) (X : ι → Ω → α) (P : Measure Ω)
    (hfresh : FreshChoice choose X P) {n : ℕ} (j : Fin n → ι)
    (hj : ¬Function.Injective j) : P (indexHistory choose X n ⁻¹' {j}) = 0 := by
  have hf := fresh_injective_indexHistory choose X P hfresh (n := n)
  apply measure_mono_null (fun ω hω => ?_) (ae_iff.mp hf)
  have heq : indexHistory choose X n ω = j := hω
  exact fun hi => hj (heq ▸ hi)

private lemma map_fixedValues' {ι α Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {μ : Measure α} {n : ℕ} (X : ι → Ω → α)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) (j : Fin n → ι) (hj : Function.Injective j) :
    P.map (fun ω k => X (j k) ω) = Measure.pi (fun _ : Fin n => μ) := by
  rw [(hindep.precomp hj).map_fun_eq_pi_map (fun k => (hX (j k)).aemeasurable)]
  simp_rw [hlaw]

private lemma measure_inter_indexHistory_fiber {ι α Ω : Type*}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure α} (X : ι → Ω → α)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) (choose : (n : ℕ) → (Fin n → α) → ι)
    (hchoose : MeasurableChoice choose) {n : ℕ} (j : Fin n → ι)
    (hj : Function.Injective j) (R : Set (Fin n → α)) (hR : MeasurableSet R) :
    P ((fun ω (k : Fin n) => sampledValue choose X k ω) ⁻¹' R ∩
        indexHistory choose X n ⁻¹' {j}) =
      Measure.pi (fun _ : Fin n => μ) (indexCylinder choose j ∩ R) := by
  let Z : Ω → (Fin n → α) := fun ω k => X (j k) ω
  have hZ : Measurable Z := Measurable.of_eval fun k => hX (j k)
  rw [← map_fixedValues' X hX hindep hlaw j hj,
    Measure.map_apply hZ ((measurable_indexCylinder choose hchoose j).inter hR)]
  apply congrArg P
  ext ω
  change ((fun (k : Fin n) => sampledValue choose X k ω) ∈ R ∧
      indexHistory choose X n ω = j) ↔
      (Z ω ∈ indexCylinder choose j ∧ Z ω ∈ R)
  have hmem : Z ω ∈ indexCylinder choose j ↔ indexHistory choose X n ω = j := by
    change (fun (k : Fin n) => X (j k) ω) ∈ indexCylinder choose j ↔ _
    exact Set.ext_iff.mp (indexCylinder_preimage choose X j) ω
  rw [hmem]
  constructor
  · rintro ⟨hY, hindex⟩
    have hYZ : (fun (k : Fin n) => sampledValue choose X k ω) = Z ω := by
      funext k
      change X (sampledIndex choose X k ω) ω = X (j k) ω
      rw [show sampledIndex choose X k ω = j k from congrFun hindex k]
    exact ⟨hindex, hYZ ▸ hY⟩
  · rintro ⟨hindex, hZmem⟩
    have hYZ : (fun (k : Fin n) => sampledValue choose X k ω) = Z ω := by
      funext k
      change X (sampledIndex choose X k ω) ω = X (j k) ω
      rw [show sampledIndex choose X k ω = j k from congrFun hindex k]
    exact ⟨hYZ.symm ▸ hZmem, hindex⟩

private lemma disjoint_indexCylinder {ι α : Type*}
    (choose : (n : ℕ) → (Fin n → α) → ι) {n : ℕ} {j k : Fin n → ι}
    (hjk : j ≠ k) : Disjoint (indexCylinder choose j) (indexCylinder choose k) := by
  rw [Set.disjoint_left]
  intro x hxj hxk
  apply hjk
  funext l
  rw [← hxj l, ← hxk l]

private lemma finite_sampledValue_measure {ι α Ω : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} [IsProbabilityMeasure μ] (X : ι → Ω → α)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) (choose : (n : ℕ) → (Fin n → α) → ι)
    (hchoose : MeasurableChoice choose) (hfresh : FreshChoice choose X P)
    (n : ℕ) (R : Set (Fin n → α)) (hR : MeasurableSet R) :
    P ((fun ω (k : Fin n) => sampledValue choose X k ω) ⁻¹' R) =
      Measure.pi (fun _ : Fin n => μ) R := by
  let Y : Ω → (Fin n → α) := fun ω k => sampledValue choose X k ω
  let I : Ω → (Fin n → ι) := indexHistory choose X n
  let J := {j : Fin n → ι // Function.Injective j}
  let U : Set (Fin n → α) := ⋃ j : J, indexCylinder choose j.1
  let Q : Measure (Fin n → α) := Measure.pi (fun _ : Fin n => μ)
  have hY : Measurable Y := Measurable.of_eval fun k =>
    measurable_sampledValue choose X hX hchoose k
  have hI : Measurable I := measurable_indexHistory choose X hX hchoose n
  have hrepr (S : Set (Fin n → α)) (hS : MeasurableSet S) :
      P (Y ⁻¹' S) = Q (U ∩ S) := by
    have hsets (j : J) : MeasurableSet (Y ⁻¹' S ∩ I ⁻¹' {j.1}) :=
      (hS.preimage hY).inter ((measurableSet_singleton j.1).preimage hI)
    have hdisj : Pairwise (Function.onFun Disjoint
        (fun j : J => Y ⁻¹' S ∩ I ⁻¹' {j.1})) := by
      intro a b hab
      change Disjoint (Y ⁻¹' S ∩ I ⁻¹' {a.1}) (Y ⁻¹' S ∩ I ⁻¹' {b.1})
      rw [Set.disjoint_left]
      intro ω ha hb
      apply hab
      apply Subtype.ext
      exact (show I ω = a.1 from ha.2).symm.trans (show I ω = b.1 from hb.2)
    have hpart : Y ⁻¹' S =ᵐ[P] ⋃ j : J, (Y ⁻¹' S ∩ I ⁻¹' {j.1}) := by
      filter_upwards [fresh_injective_indexHistory choose X P hfresh (n := n)] with ω hω
      apply propext
      constructor
      · intro hy
        exact Set.mem_iUnion.2 ⟨⟨I ω, hω⟩, hy, rfl⟩
      · intro h
        rcases Set.mem_iUnion.1 h with ⟨j, hj⟩
        exact hj.1
    calc
      P (Y ⁻¹' S) = P (⋃ j : J, (Y ⁻¹' S ∩ I ⁻¹' {j.1})) := measure_congr hpart
      _ = ∑' j : J, P (Y ⁻¹' S ∩ I ⁻¹' {j.1}) := measure_iUnion hdisj hsets
      _ = ∑' j : J, Q (indexCylinder choose j.1 ∩ S) := by
        apply tsum_congr
        intro j
        exact measure_inter_indexHistory_fiber X hX hindep hlaw choose hchoose
          j.1 j.2 S hS
      _ = Q (⋃ j : J, (indexCylinder choose j.1 ∩ S)) := by
        symm
        apply measure_iUnion
        · intro a b hab
          change Disjoint (indexCylinder choose a.1 ∩ S) (indexCylinder choose b.1 ∩ S)
          exact (disjoint_indexCylinder choose (Subtype.coe_ne_coe.mpr hab)).mono
            Set.inter_subset_left Set.inter_subset_left
        · intro j
          exact (measurable_indexCylinder choose hchoose j.1).inter hS
      _ = Q (U ∩ S) := by
        congr 2
        ext x
        simp [U]
  have hU : Q U = 1 := by
    have h := hrepr Set.univ MeasurableSet.univ
    simpa only [Set.preimage_univ, Set.inter_univ, measure_univ] using h.symm
  calc
    P ((fun ω (k : Fin n) => sampledValue choose X k ω) ⁻¹' R) = P (Y ⁻¹' R) := rfl
    _ = Q (U ∩ R) := hrepr R hR
    _ = Q R := by
      apply measure_congr
      have hUae : ∀ᵐ x ∂Q, x ∈ U := by
        rw [ae_iff]
        have hUmeas : MeasurableSet U := MeasurableSet.iUnion fun j =>
          measurable_indexCylinder choose hchoose j.1
        change Q Uᶜ = 0
        rw [measure_compl hUmeas (by simp [hU]), measure_univ, hU]
        simp
      filter_upwards [hUae] with x hx
      simp [hx]

/-- Successive fresh choices adapted to the values already read preserve the independent,
identically distributed product law. Countability and measurable singletons on `ι` allow the
proof to partition on index histories; no standard-Borel or other regularity hypothesis on `α`
is imposed. An infinite fresh run needs infinitely many indices, and point-mass marginals are
allowed. -/
theorem adaptiveSampling {ι α Ω : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α} [IsProbabilityMeasure μ]
    (X : ι → Ω → α) (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = μ)
    (choose : (n : ℕ) → (Fin n → α) → ι)
    (hchoose : MeasurableChoice choose) (hfresh : FreshChoice choose X P) :
    HasLaw (fun ω n => sampledValue choose X n ω)
      (Measure.infinitePi (fun _ : ℕ => μ)) P := by
  classical
  let Y : Ω → (ℕ → α) := fun ω n => sampledValue choose X n ω
  have hY : Measurable Y := Measurable.of_eval fun n =>
    measurable_sampledValue choose X hX hchoose n
  refine ⟨hY.aemeasurable, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  let N : ℕ := s.sup id + 1
  let Z : Ω → (Fin N → α) := fun ω k => sampledValue choose X k ω
  let t' : Fin N → Set α := fun k => if (k : ℕ) ∈ s then t k else Set.univ
  have ht' : ∀ k : Fin N, MeasurableSet (t' k) := by
    intro k
    dsimp [t']
    split_ifs
    · exact ht k
    · exact MeasurableSet.univ
  have hset : Y ⁻¹' (Set.pi (s : Set ℕ) t) =
      Z ⁻¹' (Set.univ.pi t') := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · intro h k
      by_cases hk : (k : ℕ) ∈ s
      · simpa [t', hk] using h k hk
      · simp [t', hk]
    · intro h i hi
      have hiN : i < N := by
        dsimp [N]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      have his : i ∈ s := hi
      have hk := h ⟨i, hiN⟩
      rw [show t' ⟨i, hiN⟩ = t i by simp [t', his]] at hk
      exact hk
  rw [Measure.map_apply hY (.pi s.countable_toSet fun i _ => ht i), hset]
  change P (Z ⁻¹' (Set.univ.pi t')) = _
  rw [finite_sampledValue_measure X hX hindep hlaw choose hchoose hfresh N
    (Set.univ.pi t') (.univ_pi ht'), Measure.pi_pi]
  simp only [t', apply_ite, measure_univ]
  let f : ℕ → ENNReal := fun i => if i ∈ s then μ (t i) else 1
  change (∏ x : Fin N, f x) = ∏ i ∈ s, μ (t i)
  rw [Fin.prod_univ_eq_prod_range]
  symm
  calc
    ∏ i ∈ s, μ (t i) = ∏ i ∈ s, f i := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [f, hi]
    _ = ∏ i ∈ Finset.range N, f i := by
      apply Finset.prod_subset
      · intro i hi
        simp only [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      · intro i hi his
        simp [f, his]

end BGW.Probability
