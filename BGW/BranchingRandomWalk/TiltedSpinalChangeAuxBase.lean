/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange

/-!
# Observation and measurability helpers for tilted spinal changes

Positions and presence are read back from generation and upper-line observations, and the product
and attachment kernels are measurable in their parameters. Nothing here depends on the
reproduction law.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance tscBaseAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance tscBaseAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

/-! ### Observed positions and presence -/

private def tscObservationValue (r : Reproduction ⊕ Unit) : Reproduction :=
  Sum.elim id (fun _ => (0, fun _ => 0)) r

private theorem measurable_tscObservationValue : Measurable tscObservationValue :=
  Measurable.sumElim measurable_id measurable_const

private def tscObservedPosition (x : ℝ) (obs : Address → Reproduction ⊕ Unit) :
    Address → ℝ
  | [] => x
  | j :: u => tscObservedPosition
      (x + (tscObservationValue (obs [])).2 (j - 1)) (fun v => obs (j :: v)) u

private def tscObservedPresent (obs : Address → Reproduction ⊕ Unit) : Address → Prop
  | [] => True
  | j :: u => 1 ≤ j ∧ j ≤ (tscObservationValue (obs [])).1 ∧
      tscObservedPresent (fun v => obs (j :: v)) u

private theorem measurableSet_tscObservedPresent (u : Address) :
    MeasurableSet {obs | tscObservedPresent obs u} := by
  induction u with
  | nil => exact MeasurableSet.univ
  | cons j u ih =>
      have hshift : Measurable (fun obs : Address → Reproduction ⊕ Unit =>
          fun v => obs (j :: v)) := Measurable.of_eval fun v => measurable_pi_apply (j :: v)
      have hcount : Measurable (fun obs : Address → Reproduction ⊕ Unit =>
          (tscObservationValue (obs [])).1) :=
        measurable_fst.comp (measurable_tscObservationValue.comp (measurable_pi_apply []))
      have hchild : MeasurableSet {obs : Address → Reproduction ⊕ Unit |
          1 ≤ j ∧ j ≤ (tscObservationValue (obs [])).1} := by
        by_cases hj : 1 ≤ j
        · simpa only [hj, true_and] using measurableSet_le measurable_const hcount
        · simp [hj]
      unfold tscObservedPresent
      convert hchild.inter (ih.preimage hshift) using 1
      ext obs
      simp [and_assoc]

private theorem measurable_tscObservedPosition (u : Address) :
    Measurable (fun p : ℝ × (Address → Reproduction ⊕ Unit) =>
      tscObservedPosition p.1 p.2 u) := by
  induction u with
  | nil => exact measurable_fst
  | cons j u ih =>
      have hd : Measurable (fun p : ℝ × (Address → Reproduction ⊕ Unit) =>
          (tscObservationValue (p.2 [])).2 (j - 1)) :=
        (measurable_pi_apply (j - 1)).comp (measurable_snd.comp
          (measurable_tscObservationValue.comp ((measurable_pi_apply []).comp measurable_snd)))
      have hshift : Measurable (fun (p : ℝ × (Address → Reproduction ⊕ Unit))
          (v : Address) => p.2 (j :: v)) :=
        Measurable.of_eval fun v => (measurable_pi_apply (j :: v)).comp measurable_snd
      exact ih.comp ((measurable_fst.add hd).prodMk hshift)

/-! ### Generic measurability -/

private theorem measurable_tsc_spineAddress_of_recursion
    (a : (ℕ → ℕ) → ℕ → Address) (ha0 : ∀ s, a s 0 = [])
    (has : ∀ s n, a s (n + 1) = a s n ++ [s n]) (n : ℕ) :
    Measurable (fun s => a s n) := by
  induction n with
  | zero => simp [ha0]
  | succ n ih =>
      have happ : Measurable (fun p : Address × ℕ => p.1 ++ [p.2]) := measurable_of_countable _
      have heval : Measurable (fun s : ℕ → ℕ => s n) := measurable_pi_apply n
      simpa only [has, Function.comp_def] using happ.comp (ih.prodMk heval)

private theorem measurable_tscSpineAddress (n : ℕ) :
    Measurable (fun spine : ℕ → ℕ => criticalSpineAddress spine n) :=
  measurable_tsc_spineAddress_of_recursion criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl) n

private theorem measurable_tscSpineAddress_joint :
    Measurable (fun p : (ℕ → ℕ) × ℕ => criticalSpineAddress p.1 p.2) :=
  measurable_from_prod_countable_left measurable_tscSpineAddress

private theorem measurable_tsc_position_address (x : ℝ) :
    Measurable (fun p : ReproductionField × Address => position x p.1 p.2) :=
  measurable_from_prod_countable_left fun u => measurable_position x u

private theorem measurable_tsc_restrictActive_address :
    Measurable (fun p : ReproductionField × Address => restrictActive (p.1 p.2)) :=
  measurable_from_prod_countable_left fun u =>
    measurable_restrictActive.comp (measurable_pi_apply u)

private theorem measurable_tsc_reproduction_address :
    Measurable (fun p : ReproductionField × Address => p.1 p.2) :=
  measurable_from_prod_countable_left fun u => measurable_pi_apply u

private theorem measurable_tscMarkedPosition (x : ℝ) (n : ℕ) :
    Measurable (fun m : CriticalMarkedField => criticalMarkedPosition x m n) :=
  (measurable_tsc_position_address x).comp
    (measurable_fst.prodMk ((measurable_tscSpineAddress n).comp measurable_snd))

private theorem measurable_tscMarkedPositions (x : ℝ) :
    Measurable (fun m : CriticalMarkedField => fun n => criticalMarkedPosition x m n) :=
  Measurable.of_eval fun n => measurable_tscMarkedPosition x n

private theorem tsc_present_take {T : Tree} {u : Address} (hu : Present T u) (k : ℕ) :
    Present T (u.take k) := by
  induction u generalizing T k with
  | nil => simp
  | cons j u ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [present_cons] at hu
      exact ⟨hu.1, hu.2.1, ih hu.2.2 k⟩

private theorem measurable_tsc_comp_comap {α β γ : Type*}
    [MeasurableSpace β] [MeasurableSpace γ] (f : α → β) (g : β → γ) (hg : Measurable g) :
    Measurable[MeasurableSpace.comap f inferInstance] (g ∘ f) := by
  intro s hs
  exact ⟨g ⁻¹' s, hg hs, rfl⟩

private theorem measurableSet_tsc_preimage_comap {α β : Type*}
    [MeasurableSpace β] (f : α → β) (s : Set β) (hs : MeasurableSet s) :
    MeasurableSet[MeasurableSpace.comap f inferInstance] (f ⁻¹' s) := by
  exact ⟨s, hs, rfl⟩

private theorem measurable_tsc_tsum {α : Type*} [MeasurableSpace α]
    (f : Address → α → ℝ≥0∞) (hf : ∀ u, Measurable (f u)) :
    Measurable (fun a => ∑' u, f u a) := by
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  exact .iSup fun s => s.measurable_fun_sum fun u _ => hf u

private theorem measurable_tsc_infinitePi {Ω ι α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Ω → ι → Measure α)
    [∀ ω i, IsProbabilityMeasure (μ ω i)] (hμ : ∀ i, Measurable (fun ω => μ ω i)) :
    Measurable (fun ω => Measure.infinitePi (μ ω)) := by
  classical
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp))
  intro S hS
  rcases hS with ⟨s, t, ht, rfl⟩
  have htm (i : ι) (hi : i ∈ s) : MeasurableSet (t i) := ht i (Set.mem_univ i)
  simp only [Measure.infinitePi_pi _ htm]
  exact Finset.measurable_prod s fun i hi =>
    (Measure.measurable_coe (htm i hi)).comp (hμ i)

private theorem measurable_tsc_map_of_joint {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [SFinite μ] (f : Ω → α → β)
    (hf : Measurable (fun p : Ω × α => f p.1 p.2)) :
    Measurable (fun ω => μ.map (f ω)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hpre : MeasurableSet {p : Ω × α | f p.1 p.2 ∈ s} := hs.preimage hf
  have hm := measurable_measure_prodMk_left (ν := μ)
    (s := {p : Ω × α | f p.1 p.2 ∈ s}) hpre
  convert hm using 1
  funext ω
  exact Measure.map_apply (hf.comp (measurable_const.prodMk measurable_id)) hs

private theorem measurable_tsc_map_of_joint_kernel {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Ω → Measure α) [∀ ω, IsProbabilityMeasure (μ ω)] (hμ : Measurable μ)
    (f : Ω → α → β) (hf : Measurable (fun p : Ω × α => f p.1 p.2)) :
    Measurable (fun ω => (μ ω).map (f ω)) := by
  let κ : ProbabilityTheory.Kernel Ω α := ⟨μ, hμ⟩
  let _ : IsMarkovKernel κ := ⟨fun ω => inferInstance⟩
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hi : Measurable (fun p : Ω × α =>
      s.indicator (fun _ => (1 : ℝ≥0∞)) (f p.1 p.2)) :=
    measurable_one.indicator (hs.preimage hf)
  have hm := Measurable.lintegral_kernel_prod_right (κ := κ)
    (f := fun ω a => s.indicator (fun _ => (1 : ℝ≥0∞)) (f ω a)) hi
  convert hm using 1
  funext ω
  have hfω : Measurable (f ω) := hf.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hfω hs]
  change _ = ∫⁻ a, s.indicator (fun _ => (1 : ℝ≥0∞)) (f ω a) ∂μ ω
  simpa using (lintegral_indicator_const_comp (μ := μ ω) hfω hs (1 : ℝ≥0∞)).symm

private theorem measurable_tsc_withDensity {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure α) [SFinite μ] (f : Ω → α → ℝ≥0∞)
    (hf : Measurable (fun p : Ω × α => f p.1 p.2)) :
    Measurable (fun ω => (μ.withDensity (f ω))) := by
  let κ : ProbabilityTheory.Kernel Ω α := ProbabilityTheory.Kernel.const Ω μ
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hi : Measurable (fun p : Ω × α => s.indicator (f p.1) p.2) :=
    hf.indicator (hs.preimage measurable_snd)
  have hm := Measurable.lintegral_kernel_prod_right (κ := κ)
    (f := fun ω a => s.indicator (f ω) a) hi
  simp_rw [withDensity_apply _ hs]
  convert hm using 1
  funext ω
  exact (lintegral_indicator (f := f ω) hs).symm

/-! ### Generation observations -/

private theorem tsc_generationRestriction_cons (n j : ℕ) (ω : ReproductionField)
    (hj : 1 ≤ j ∧ j ≤ (ω []).1) :
    (fun v => criticalGenerationRestriction (n + 1) ω (j :: v)) =
      criticalGenerationRestriction n (subfield ω j) := by
  funext v
  have hp : Present (tree ω) (j :: v) ↔ Present (tree (subfield ω j)) v := by
    rw [present_cons, child_tree_eq ω hj]
    simp [hj, degree_tree]
  unfold criticalGenerationRestriction
  rw [propext hp]
  simp only [List.length_cons, subfield]
  by_cases hpv : Present (tree (subfield ω j)) v
  · simp only [hpv, true_and]
    by_cases hlen : v.length + 1 < n + 1
    · have hlen' : v.length < n := by omega
      simp [hlen, hlen']
    · have hlen' : ¬v.length < n := by omega
      simp [hlen, hlen']
  · simp [hpv]

private theorem tsc_observedPresent_generation (n : ℕ) (u : Address)
    (hu : u.length ≤ n) (ω : ReproductionField) :
    tscObservedPresent (criticalGenerationRestriction n ω) u ↔ Present (tree ω) u := by
  induction u generalizing n ω with
  | nil => simp [tscObservedPresent]
  | cons j u ih =>
      cases n with
      | zero => simp at hu
      | succ n =>
          by_cases hj : 1 ≤ j ∧ j ≤ (ω []).1
          · have hlen : u.length ≤ n := by simp only [List.length_cons] at hu; omega
            rw [present_cons, child_tree_eq ω hj, tscObservedPresent,
              tsc_generationRestriction_cons n j ω hj, ih n hlen (subfield ω j)]
            simp [criticalGenerationRestriction, hj, degree_tree, tscObservationValue,
              restrictActive_count]
          · by_cases hj1 : 1 ≤ j
            · have hjn : ¬j ≤ (ω []).1 := fun h => hj ⟨hj1, h⟩
              simp [tscObservedPresent, criticalGenerationRestriction, tscObservationValue,
                hj1, hjn, restrictActive_count, present_cons, degree_tree]
            · simp [tscObservedPresent, criticalGenerationRestriction, hj1, present_cons,
                degree_tree]

private theorem tsc_observedPosition_generation (n : ℕ) (u : Address)
    (hu : u.length ≤ n) (x : ℝ) (ω : ReproductionField) (hp : Present (tree ω) u) :
    tscObservedPosition x (criticalGenerationRestriction n ω) u = position x ω u := by
  induction u generalizing x n ω with
  | nil => rfl
  | cons j u ih =>
      cases n with
      | zero => simp at hu
      | succ n =>
          have hj : 1 ≤ j ∧ j ≤ (ω []).1 := by
            have hjfull := (present_cons (tree ω) j u).mp hp
            exact ⟨hjfull.1, by simpa only [degree_tree] using hjfull.2.1⟩
          have hchild : Present (tree (subfield ω j)) u := by
            rw [← child_tree_eq ω hj]
            exact ((present_cons (tree ω) j u).mp hp).2.2
          have hlen : u.length ≤ n := by simp only [List.length_cons] at hu; omega
          have hjlt : j - 1 < (ω []).1 := by omega
          rw [position_cons, tscObservedPosition,
            tsc_generationRestriction_cons n j ω hj, ih n hlen _ _ hchild]
          simp [criticalGenerationRestriction, tscObservationValue,
            restrictActive_displacement, hjlt]

private theorem measurable_tscGenerationRestriction (n : ℕ) :
    Measurable (criticalGenerationRestriction n) := by
  apply Measurable.of_eval
  intro u
  have hp : MeasurableSet {ω : ReproductionField | Present (tree ω) u} :=
    (measurableSet_present u).preimage measurable_tree
  have hcond : MeasurableSet {ω : ReproductionField |
      Present (tree ω) u ∧ u.length < n} := by
    by_cases hu : u.length < n <;> simp [hu, hp]
  exact Measurable.ite hcond
    (measurable_inl.comp (measurable_restrictActive.comp (measurable_pi_apply u)))
    measurable_const

/-! ### Upper-line observations -/

private theorem tscUpperLineRestriction_cons (L x : ℝ) (ω : ReproductionField)
    (j : ℕ) (hxL : x ≤ L) (hj : 1 ≤ j ∧ j ≤ (ω []).1) :
    (fun v => criticalUpperLineRestriction L x ω (j :: v)) =
      criticalUpperLineRestriction L (x + (ω []).2 (j - 1)) (subfield ω j) := by
  classical
  funext v
  have hp : Present (tree ω) (j :: v) ↔ Present (tree (subfield ω j)) v := by
    rw [present_cons, child_tree_eq ω hj]
    simp [hj, degree_tree]
  have hbal : (∀ k ≤ (j :: v).length, position x ω ((j :: v).take k) ≤ L) ↔
      (∀ k ≤ v.length, position (x + (ω []).2 (j - 1)) (subfield ω j)
        (v.take k) ≤ L) := by
    constructor
    · intro h k hk
      have h' := h (k + 1) (by simp only [List.length_cons]; omega)
      simpa only [List.take_succ_cons, position_cons] using h'
    · intro h k hk
      cases k with
      | zero => simpa using hxL
      | succ k =>
          have h' := h k (by simp only [List.length_cons] at hk; omega)
          simpa only [List.take_succ_cons, position_cons] using h'
  unfold criticalUpperLineRestriction
  exact if_congr (and_congr hp hbal) rfl rfl

private theorem tscObservedPresent_take {obs : Address → Reproduction ⊕ Unit}
    {u : Address} (hu : tscObservedPresent obs u) (k : ℕ) :
    tscObservedPresent obs (u.take k) := by
  induction u generalizing obs k with
  | nil => simp [tscObservedPresent]
  | cons j u ih =>
    cases k with
    | zero => simp [tscObservedPresent]
    | succ k => exact ⟨hu.1, hu.2.1, ih hu.2.2 k⟩

private theorem tsc_observedPresent_upper (L x : ℝ) (ω : ReproductionField) (u : Address)
    (hL : ∀ k < u.length, position x ω (u.take k) ≤ L) :
    tscObservedPresent (criticalUpperLineRestriction L x ω) u ↔ Present (tree ω) u := by
  induction u generalizing L x ω with
  | nil => simp [tscObservedPresent]
  | cons j u ih =>
      have hxL : x ≤ L := by simpa using hL 0 (by simp)
      have hroot : tscObservationValue (criticalUpperLineRestriction L x ω []) =
          restrictActive (ω []) := by
        simp [criticalUpperLineRestriction, tscObservationValue, hxL]
      rw [tscObservedPresent, hroot, restrictActive_count]
      by_cases hj : 1 ≤ j ∧ j ≤ (ω []).1
      · have hshift : ∀ k < u.length, position (x + (ω []).2 (j - 1))
            (subfield ω j) (u.take k) ≤ L := by
          intro k hk
          have h := hL (k + 1) (by simp only [List.length_cons]; omega)
          simpa only [List.take_succ_cons, position_cons] using h
        rw [tscUpperLineRestriction_cons L x ω j hxL hj, ih _ _ _ hshift,
          present_cons, child_tree_eq ω hj]
        simp [hj, degree_tree]
      · constructor
        · intro hobs
          exact (hj ⟨hobs.1, hobs.2.1⟩).elim
        · intro hp
          rw [present_cons] at hp
          exact (hj ⟨hp.1, by simpa only [degree_tree] using hp.2.1⟩).elim

private theorem tsc_observedPosition_upper (L x : ℝ) (ω : ReproductionField) (u : Address)
    (hL : ∀ k < u.length, position x ω (u.take k) ≤ L)
    (hobs : tscObservedPresent (criticalUpperLineRestriction L x ω) u) :
    tscObservedPosition x (criticalUpperLineRestriction L x ω) u = position x ω u := by
  induction u generalizing L x ω with
  | nil => rfl
  | cons j u ih =>
      have hxL : x ≤ L := by simpa using hL 0 (by simp)
      have hroot : tscObservationValue (criticalUpperLineRestriction L x ω []) =
          restrictActive (ω []) := by
        simp [criticalUpperLineRestriction, tscObservationValue, hxL]
      rw [tscObservedPresent, hroot, restrictActive_count] at hobs
      have hj : 1 ≤ j ∧ j ≤ (ω []).1 := ⟨hobs.1, hobs.2.1⟩
      have hdisp : (restrictActive (ω [])).2 (j - 1) = (ω []).2 (j - 1) := by
        rw [restrictActive_displacement, ite_eq_left (by omega)]
      have hshift : ∀ k < u.length, position (x + (ω []).2 (j - 1))
          (subfield ω j) (u.take k) ≤ L := by
        intro k hk
        have h := hL (k + 1) (by simp only [List.length_cons]; omega)
        simpa only [List.take_succ_cons, position_cons] using h
      have htail : tscObservedPresent
          (fun v => criticalUpperLineRestriction L x ω (j :: v)) u := hobs.2.2
      rw [tscUpperLineRestriction_cons L x ω j hxL hj] at htail
      rw [tscObservedPosition, hroot, hdisp, tscUpperLineRestriction_cons L x ω j hxL hj,
        position_cons]
      exact ih _ _ _ hshift htail

private def tscObservedFirstUpper (L x : ℝ) (obs : Address → Reproduction ⊕ Unit)
    (u : Address) : Prop :=
  tscObservedPresent obs u ∧
    (∀ k < u.length, tscObservedPosition x obs (u.take k) ≤ L) ∧
    L < tscObservedPosition x obs u

private theorem tsc_position_upper_prefix {L x : ℝ} {ω : ReproductionField} {u : Address}
    (hobs : tscObservedPresent (criticalUpperLineRestriction L x ω) u) {k : ℕ}
    (hmin : ∀ j < k, position x ω (u.take j) ≤ L) (hk : k ≤ u.length) :
    tscObservedPosition x (criticalUpperLineRestriction L x ω) (u.take k) =
      position x ω (u.take k) := by
  apply tsc_observedPosition_upper
  · intro j hj
    have hlen : (u.take k).length = min k u.length := List.length_take
    have hjk : j < k := by omega
    rw [List.take_take, Nat.min_eq_left hjk.le]
    exact hmin j hjk
  · exact tscObservedPresent_take hobs k

private theorem tsc_firstUpper_iff (L x : ℝ) (ω : ReproductionField) (u : Address) :
    tscObservedFirstUpper L x (criticalUpperLineRestriction L x ω) u ↔
      criticalFirstUpperExit L x ω u := by
  unfold criticalFirstUpperExit
  by_cases hmin : ∀ k < u.length, position x ω (u.take k) ≤ L
  · unfold tscObservedFirstUpper
    constructor
    · rintro ⟨hobs, hb, he⟩
      have hp := (tsc_observedPresent_upper L x ω u hmin).mp hobs
      have hend := tsc_observedPosition_upper L x ω u hmin hobs
      exact ⟨hp, hmin, by rwa [hend] at he⟩
    · rintro ⟨hp, -, he⟩
      have hobs := (tsc_observedPresent_upper L x ω u hmin).mpr hp
      refine ⟨hobs, ?_, ?_⟩
      · intro k hk
        rw [tsc_position_upper_prefix hobs (fun j hj => hmin j (hj.trans hk)) hk.le]
        exact hmin k hk
      · rw [tsc_observedPosition_upper L x ω u hmin hobs]
        exact he
  · push Not at hmin
    let k := Nat.find hmin
    have hklt : k < u.length := (Nat.find_spec hmin).1
    have hkpos : ¬position x ω (u.take k) ≤ L := by
      change ¬position x ω (u.take (Nat.find hmin)) ≤ L
      exact not_le_of_gt (Nat.find_spec hmin).2
    have hbelow : ∀ j < k, position x ω (u.take j) ≤ L := fun j hj => by
      by_contra hjL
      exact Nat.find_min hmin hj ⟨hj.trans hklt, not_le.mp hjL⟩
    unfold tscObservedFirstUpper
    constructor
    · rintro ⟨hobs, hb, -⟩
      have heq := tsc_position_upper_prefix hobs hbelow hklt.le
      exact (hkpos (heq ▸ hb k hklt)).elim
    · rintro ⟨-, hb, -⟩
      exact (hkpos (hb k hklt)).elim

private theorem measurableSet_tscObservedFirstUpper (L x : ℝ) (u : Address) :
    MeasurableSet {obs | tscObservedFirstUpper L x obs u} := by
  have hpos (v : Address) : Measurable (fun obs : Address → Reproduction ⊕ Unit =>
      tscObservedPosition x obs v) :=
    (measurable_tscObservedPosition v).comp (measurable_const.prodMk measurable_id)
  have hb : MeasurableSet {obs | ∀ k < u.length,
      tscObservedPosition x obs (u.take k) ≤ L} := by
    rw [show {obs | ∀ k < u.length, tscObservedPosition x obs (u.take k) ≤ L} =
      ⋂ k : ℕ, ⋂ (_ : k < u.length),
        {obs | tscObservedPosition x obs (u.take k) ≤ L} by ext obs; simp]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (hpos _) measurable_const
  exact (measurableSet_tscObservedPresent u).inter (hb.inter
    (measurableSet_lt measurable_const (hpos u)))

private theorem tsc_firstExit_measurableSet (L x : ℝ) (u : Address) :
    MeasurableSet {ω | criticalFirstUpperExit L x ω u} := by
  have hm := measurableSet_tscObservedFirstUpper L x u
  convert hm.preimage (measurable_criticalUpperLineRestriction L x) using 1
  ext ω
  exact (tsc_firstUpper_iff L x ω u).symm

/-! ### Stopped spine data -/

private theorem tsc_measurableSet_offSpineSibling (kj : ℕ × ℕ) :
    MeasurableSet {d : CriticalStoppedSpineData | criticalOffSpineSibling d kj} := by
  classical
  rcases kj with ⟨k, j⟩
  by_cases hj : 1 ≤ j
  · have hobs : Measurable (fun d : CriticalStoppedSpineData => d.2.2 k) :=
      (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
    have hdir : Measurable (fun d : CriticalStoppedSpineData => d.2.1 k) :=
      (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
    have hcount : Measurable (fun d : CriticalStoppedSpineData =>
        (tscObservationValue (d.2.2 k)).1) :=
      measurable_fst.comp (measurable_tscObservationValue.comp hobs)
    have heq : {d | criticalOffSpineSibling d (k, j)} = {d |
        k < d.1 ∧ j ≠ d.2.1 k ∧ j ≤ (tscObservationValue (d.2.2 k)).1} := by
      have hj0 : j ≠ 0 := by omega
      ext d
      cases h : d.2.2 k <;>
        simp [criticalOffSpineSibling, hj, hj0, h, tscObservationValue]
    rw [heq]
    exact (measurableSet_lt
      (show Measurable (fun _ : CriticalStoppedSpineData => k) from measurable_const)
      measurable_fst).inter (((measurableSet_eq_fun
      (show Measurable (fun _ : CriticalStoppedSpineData => j) from measurable_const)
      hdir).compl).inter (measurableSet_le
      (show Measurable (fun _ : CriticalStoppedSpineData => j) from measurable_const)
        hcount))
  · have heq : {d | criticalOffSpineSibling d (k, j)} = ∅ := by
      ext d
      simp [criticalOffSpineSibling, hj]
    rw [heq]
    exact MeasurableSet.empty

private theorem tsc_measurable_stoppedSpinePosition (x : ℝ) (k : ℕ) :
    Measurable (fun d : CriticalStoppedSpineData => criticalStoppedSpinePosition x d k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
      have hobs : Measurable (fun d : CriticalStoppedSpineData => d.2.2 k) :=
        (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
      have hdir : Measurable (fun d : CriticalStoppedSpineData => d.2.1 k) :=
        (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
      have hseq : Measurable (fun d : CriticalStoppedSpineData =>
          (tscObservationValue (d.2.2 k)).2) :=
        measurable_snd.comp (measurable_tscObservationValue.comp hobs)
      have heval : Measurable (fun d : CriticalStoppedSpineData =>
          (tscObservationValue (d.2.2 k)).2 (d.2.1 k - 1)) := by
        have hdyn : Measurable (fun p : (ℕ → ℝ) × ℕ => p.1 p.2) :=
          measurable_from_prod_countable_left fun j : ℕ =>
            (measurable_pi_apply j : Measurable fun f : ℕ → ℝ => f j)
        exact hdyn.comp (hseq.prodMk (hdir.sub measurable_const))
      have hd : Measurable (fun d : CriticalStoppedSpineData =>
          match d.2.2 k with
          | Sum.inl r => r.2 (d.2.1 k - 1)
          | Sum.inr () => 0) := by
        have heq : (fun d : CriticalStoppedSpineData =>
            match d.2.2 k with
            | Sum.inl r => r.2 (d.2.1 k - 1)
            | Sum.inr () => 0) = fun d =>
              (tscObservationValue (d.2.2 k)).2 (d.2.1 k - 1) := by
          funext d
          cases h : d.2.2 k <;> simp [tscObservationValue]
        rw [heq]
        exact heval
      exact ih.add hd

private theorem tsc_measurable_stoppedSiblingPosition (x : ℝ) (kj : ℕ × ℕ) :
    Measurable (fun d : CriticalStoppedSpineData => criticalStoppedSiblingPosition x d kj) := by
  rcases kj with ⟨k, j⟩
  have hobs : Measurable (fun d : CriticalStoppedSpineData => d.2.2 k) :=
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  have hseq : Measurable (fun d : CriticalStoppedSpineData =>
      (tscObservationValue (d.2.2 k)).2) :=
    measurable_snd.comp (measurable_tscObservationValue.comp hobs)
  have heval : Measurable (fun d : CriticalStoppedSpineData =>
      (tscObservationValue (d.2.2 k)).2 (j - 1)) := by
    have hdyn : Measurable (fun p : (ℕ → ℝ) × ℕ => p.1 p.2) :=
      measurable_from_prod_countable_left fun i : ℕ =>
        (measurable_pi_apply i : Measurable fun f : ℕ → ℝ => f i)
    exact hdyn.comp (hseq.prodMk measurable_const)
  have hd : Measurable (fun d : CriticalStoppedSpineData =>
      match d.2.2 k with
      | Sum.inl r => r.2 (j - 1)
      | Sum.inr () => 0) := by
    have heq : (fun d : CriticalStoppedSpineData =>
        match d.2.2 k with
        | Sum.inl r => r.2 (j - 1)
        | Sum.inr () => 0) = fun d =>
          (tscObservationValue (d.2.2 k)).2 (j - 1) := by
      funext d
      cases h : d.2.2 k <;> simp [tscObservationValue]
    rw [heq]
    exact heval
  change Measurable (fun d : CriticalStoppedSpineData =>
    criticalStoppedSpinePosition x d k + _)
  exact (tsc_measurable_stoppedSpinePosition x k).add hd

/-- Upper-line observations of a measurable family of fields at measurable relative barriers. -/
private theorem tsc_measurable_upperLine_eval {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → ℝ} (hB : Measurable B) {f : Ω → ReproductionField} (hf : Measurable f)
    (u : Address) : Measurable (fun ω => criticalUpperLineRestriction (B ω) 0 (f ω) u) := by
  unfold criticalUpperLineRestriction
  have hp : MeasurableSet {ω | Present (tree (f ω)) u} :=
    (measurableSet_present u).preimage (measurable_tree.comp hf)
  have hle : MeasurableSet {ω | ∀ k ≤ u.length, position 0 (f ω) (u.take k) ≤ B ω} := by
    rw [show {ω | ∀ k ≤ u.length, position 0 (f ω) (u.take k) ≤ B ω} =
      ⋂ k : ℕ, ⋂ (_ : k ≤ u.length), {ω | position 0 (f ω) (u.take k) ≤ B ω} by
        ext ω; simp]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_position 0 (u.take k)).comp hf) hB
  exact Measurable.ite (hp.inter hle)
    (measurable_inl.comp (measurable_restrictActive.comp
      ((measurable_pi_apply u).comp hf))) measurable_const

end BGW.BranchingRandomWalk
