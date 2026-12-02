/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Fragmentation.CodedTreeCutsAux

/-!
Finite counting cells for global Poisson random measures.
-/

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace BGW.Fragmentation.CodedTreeCuts

open BGW.ContinuumTrees.RealTree BGW.Fragmentation.FiniteCuts BGW.Probability
open BGW.MetricMeasure

abbrev CutPointG := ℝ≥0 × (ℕ × ℝ)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {Q : Measure Ω'} {η : Measure CutPointG}
variable {ξ : Ω → Measure CutPointG} {ζ : Ω' → Measure CutPointG}

private noncomputable def listCountG (A : Set CutPointG) (points : List CutPointG) : ℕ := by
  classical
  exact (points.filter (fun x => decide (x ∈ A))).length

private lemma list_dirac_massG (points : List CutPointG) {A : Set CutPointG}
    (hA : MeasurableSet A) : (points.map Measure.dirac).sum A = listCountG A points := by
  classical
  induction points with
  | nil => simp [listCountG]
  | cons a points ih =>
    by_cases ha : a ∈ A <;>
      simp [Measure.add_apply, Measure.dirac_apply' _ hA, ha, ih, listCountG,
        Nat.cast_add, add_comm]

lemma ae_natCount_castG (hξ : IsPoissonRandomMeasure P ξ η) {A : Set CutPointG}
    (hA : MeasurableSet A) (hfin : η A < ⊤) :
    ∀ᵐ ω ∂P, (natCount (ξ ω) A : ℝ≥0∞) = ξ ω A := by
  filter_upwards [hξ.counting A hA hfin] with ω hω
  obtain ⟨points, hpoints⟩ := hω
  have hmass := congrArg (fun μ : Measure CutPointG => μ A) hpoints
  rw [Measure.restrict_apply hA, Set.inter_self, list_dirac_massG _ hA] at hmass
  rw [natCount, hmass]
  simp

/-- Boolean signs with at least one positive coordinate. -/
abbrev AtomIndex (k : ℕ) := {b : Fin k → Bool // ∃ i, b i}

noncomputable def atom {k : ℕ} (A : Fin k → Set CutPointG) (b : AtomIndex k) : Set CutPointG :=
  ⋂ i, if b.1 i then A i else (A i)ᶜ

lemma measurableSet_atom {k : ℕ} {A : Fin k → Set CutPointG}
    (hA : ∀ i, MeasurableSet (A i)) (b : AtomIndex k) : MeasurableSet (atom A b) := by
  apply MeasurableSet.iInter
  intro i
  by_cases hi : b.1 i <;> simp [hi, hA i, (hA i).compl]

lemma atom_disjoint {k : ℕ} {A : Fin k → Set CutPointG} :
    Pairwise (Function.onFun Disjoint (atom A)) := by
  intro b c hbc
  change Disjoint (atom A b) (atom A c)
  rw [disjoint_left]
  intro x hb hc
  apply hbc
  apply Subtype.ext
  funext i
  have hbi := mem_iInter.mp hb i
  have hci := mem_iInter.mp hc i
  by_cases h1 : b.1 i <;> by_cases h2 : c.1 i <;> simp_all [atom]

lemma atom_lt_top {k : ℕ} {A : Fin k → Set CutPointG} (hfin : ∀ i, η (A i) < ⊤)
    (b : AtomIndex k) : η (atom A b) < ⊤ := by
  obtain ⟨i, hi⟩ := b.2
  apply (measure_mono ?_).trans_lt (hfin i)
  exact iInter_subset_of_subset i (by simp [hi])

lemma atom_union {k : ℕ} (A : Fin k → Set CutPointG) (i : Fin k) :
    A i = ⋃ b ∈ Finset.univ.filter (fun b : AtomIndex k => b.1 i), atom A b := by
  classical
  ext x
  constructor
  · intro hx
    let b : Fin k → Bool := fun j => decide (x ∈ A j)
    have hb : ∃ j, b j := ⟨i, by simp [b, hx]⟩
    let b' : AtomIndex k := ⟨b, hb⟩
    apply mem_iUnion_of_mem b'
    apply mem_iUnion_of_mem (show b' ∈ Finset.univ.filter (fun b : AtomIndex k => b.1 i) by
      simp [b', b, hx])
    simp only [atom, mem_iInter]
    intro j
    by_cases h : x ∈ A j <;> simp [b', b, h]
  · intro hx
    simp only [mem_iUnion] at hx
    obtain ⟨b, hb, hx⟩ := hx
    have hbi : b.1 i := (Finset.mem_filter.mp hb).2
    have hi := mem_iInter.mp hx i
    simpa [hbi] using hi

noncomputable def atomSum {k : ℕ} (q : AtomIndex k → ℕ) (i : Fin k) : ℕ :=
  ∑ b ∈ Finset.univ.filter (fun b : AtomIndex k => b.1 i), q b

lemma measurable_atomSum {k : ℕ} : Measurable (atomSum (k := k)) := by
  apply measurable_pi_iff.mpr
  intro i
  apply Finset.measurable_sum
  intro b _
  exact measurable_pi_apply b

lemma ae_atomSum (hξ : IsPoissonRandomMeasure P ξ η) {k : ℕ} (A : Fin k → Set CutPointG)
    (hA : ∀ i, MeasurableSet (A i)) (hfin : ∀ i, η (A i) < ⊤) :
    ∀ᵐ ω ∂P, (fun i => natCount (ξ ω) (A i)) =
      atomSum (fun b => natCount (ξ ω) (atom A b)) := by
  have hca : ∀ᵐ ω ∂P, ∀ i, (natCount (ξ ω) (A i) : ℝ≥0∞) = ξ ω (A i) :=
    ae_all_iff.2 fun i => ae_natCount_castG hξ (hA i) (hfin i)
  have hcb : ∀ᵐ ω ∂P, ∀ b : AtomIndex k,
      (natCount (ξ ω) (atom A b) : ℝ≥0∞) = ξ ω (atom A b) :=
    ae_all_iff.2 fun b => ae_natCount_castG hξ (measurableSet_atom hA b) (atom_lt_top hfin b)
  filter_upwards [hca, hcb] with ω ha hb
  funext i
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [ha i, atom_union A i]
  rw [measure_biUnion_finset]
  · simp only [atomSum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [hb b]
  · intro b _ c _ hbc
    exact atom_disjoint hbc
  · intro b _
    exact measurableSet_atom hA b

lemma map_natCount_arbitrary (hξ : IsPoissonRandomMeasure P ξ η) {k : ℕ}
    (A : Fin k → Set CutPointG) (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, η (A i) < ⊤) :
    P.map (fun ω i => natCount (ξ ω) (A i)) =
      (Measure.pi (fun b : AtomIndex k => poissonMeasure (η (atom A b)).toNNReal)).map atomSum := by
  have hvec : Measurable (fun ω b => natCount (ξ ω) (atom A b)) := by
    apply measurable_pi_iff.mpr
    intro b
    exact BGW.Probability.measurable_natCount hξ.measurable (measurableSet_atom hA b)
  let e : Fin (Fintype.card (AtomIndex k)) ≃ AtomIndex k := (Fintype.equivFin _).symm
  have hi₀ := hξ.indep (Fintype.card (AtomIndex k)) (fun j => atom A (e j))
    (fun j => measurableSet_atom hA (e j)) (fun j => atom_lt_top hfin (e j))
    (fun _ _ h => atom_disjoint (e.injective.ne h))
  have hi : iIndepFun (fun b : AtomIndex k => fun ω => natCount (ξ ω) (atom A b)) P := by
    exact hi₀.of_precomp e.surjective
  have hb : P.map (fun ω b => natCount (ξ ω) (atom A b)) =
      Measure.pi (fun b : AtomIndex k => poissonMeasure (η (atom A b)).toNNReal) := by
    unfold natCount at hi ⊢
    rw [hi.map_fun_eq_pi_map]
    · congr 1
      funext b
      exact hξ.poisson (atom A b) (measurableSet_atom hA b) (atom_lt_top hfin b)
    · intro b
      exact (BGW.Probability.measurable_natCount hξ.measurable
        (measurableSet_atom hA b)).aemeasurable
  calc
    P.map (fun ω i => natCount (ξ ω) (A i)) =
        P.map (fun ω => atomSum (fun b => natCount (ξ ω) (atom A b))) :=
      Measure.map_congr (ae_atomSum hξ A hA hfin)
    _ = (P.map (fun ω b => natCount (ξ ω) (atom A b))).map atomSum :=
      (Measure.map_map measurable_atomSum hvec).symm
    _ = _ := by rw [hb]

def evalCell {k : ℕ} (A : Fin k → Set CutPointG) (r : Fin k → ℝ≥0∞) : Set (Measure CutPointG) :=
  {μ | ∀ i, μ (A i) ≤ r i}

def evalCellFamily : Set (Set (Measure CutPointG)) :=
  {s | ∃ (k : ℕ) (A : Fin k → Set CutPointG) (r : Fin k → ℝ≥0∞),
    (∀ i, MeasurableSet (A i)) ∧ s = evalCell A r}

lemma measurableSet_evalCell {k : ℕ} {A : Fin k → Set CutPointG}
    (hA : ∀ i, MeasurableSet (A i)) (r : Fin k → ℝ≥0∞) : MeasurableSet (evalCell A r) := by
  rw [show evalCell A r = ⋂ i, (fun μ : Measure CutPointG => μ (A i)) ⁻¹' Iic (r i) by
    ext μ; simp [evalCell]]
  exact MeasurableSet.iInter fun i => (Measure.measurable_coe (hA i)) measurableSet_Iic

lemma isPiSystem_evalCellFamily : IsPiSystem evalCellFamily := by
  rintro _ ⟨k, A, r, hA, rfl⟩ _ ⟨l, B, s, hB, rfl⟩ _
  refine ⟨k + l, Fin.append A B, Fin.append r s, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases <;> simp [hA, hB]
  · ext μ
    change ((∀ i, μ (A i) ≤ r i) ∧ (∀ i, μ (B i) ≤ s i)) ↔
      ∀ i, μ (Fin.append A B i) ≤ Fin.append r s i
    constructor
    · rintro ⟨h₁, h₂⟩ i
      induction i using Fin.addCases with
      | left i => simpa using h₁ i
      | right i => simpa using h₂ i
    · intro h
      constructor
      · intro i
        simpa using h (Fin.castAdd l i)
      · intro i
        simpa using h (Fin.natAdd k i)

lemma generateFrom_evalCellFamily :
    (inferInstance : MeasurableSpace (Measure CutPointG)) = .generateFrom evalCellFamily := by
  apply le_antisymm
  · refine iSup₂_le fun A hA => ?_
    have hm : Measurable[.generateFrom evalCellFamily] (fun μ : Measure CutPointG => μ A) := by
      apply measurable_of_Iic
      intro r
      rw [show (fun μ : Measure CutPointG => μ A) ⁻¹' Iic r =
        evalCell (fun _ : Fin 1 => A) (fun _ => r) by ext μ; simp [evalCell]]
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨1, (fun _ : Fin 1 => A), (fun _ => r), fun i => hA, rfl⟩
    exact hm.comap_le
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro _ ⟨k, A, r, hA, rfl⟩
    exact measurableSet_evalCell hA r

noncomputable def natToENN {k : ℕ} (q : Fin k → ℕ) (i : Fin k) : ℝ≥0∞ := q i

lemma map_evalCell_finite (hξ : IsPoissonRandomMeasure P ξ η) {k : ℕ}
    (A : Fin k → Set CutPointG) (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, η (A i) < ⊤) (r : Fin k → ℝ≥0∞) :
    P.map ξ (evalCell A r) =
      Measure.pi (fun b : AtomIndex k => poissonMeasure (η (atom A b)).toNNReal)
        (((natToENN (k := k) ∘ (atomSum (k := k)))) ⁻¹' Set.pi univ (fun i => Iic (r i))) := by
  have horigm : Measurable (fun ω i => natCount (ξ ω) (A i)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact BGW.Probability.measurable_natCount hξ.measurable (hA i)
  have hnatm : Measurable (natToENN (k := k)) := by fun_prop
  have hce : ∀ᵐ ω ∂P, (fun i => ξ ω (A i)) =
      natToENN (fun i => natCount (ξ ω) (A i)) :=
    (ae_all_iff.2 fun i => ae_natCount_castG hξ (hA i) (hfin i)).mono
      fun _ h => funext fun i => (h i).symm
  have hev : P.map (fun ω i => ξ ω (A i)) =
      (Measure.pi (fun b : AtomIndex k => poissonMeasure (η (atom A b)).toNNReal)).map
        ((natToENN (k := k) ∘ (atomSum (k := k)))) := by
    calc
      P.map (fun ω i => ξ ω (A i)) = P.map (fun ω => natToENN (fun i => natCount (ξ ω) (A i))) :=
        Measure.map_congr hce
      _ = (P.map (fun ω i => natCount (ξ ω) (A i))).map natToENN :=
        (Measure.map_map hnatm horigm).symm
      _ = ((Measure.pi (fun b : AtomIndex k =>
          poissonMeasure (η (atom A b)).toNNReal)).map atomSum).map natToENN := by
        rw [map_natCount_arbitrary hξ A hA hfin]
      _ = _ := Measure.map_map hnatm measurable_atomSum
  have hevalm : Measurable (fun ω i => ξ ω (A i)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (Measure.measurable_coe (hA i)).comp hξ.measurable
  have hbox : MeasurableSet (Set.pi univ (fun i => Iic (r i))) :=
    MeasurableSet.pi (Set.to_countable _) fun i _ => measurableSet_Iic
  calc
    P.map ξ (evalCell A r) = P.map (fun ω i => ξ ω (A i)) (Set.pi univ (fun i => Iic (r i))) := by
      rw [Measure.map_apply hξ.measurable (measurableSet_evalCell hA r),
        Measure.map_apply hevalm hbox]
      apply congrArg P
      ext ω
      simp [evalCell, Pi.le_def]
    _ = (Measure.pi (fun b : AtomIndex k => poissonMeasure (η (atom A b)).toNNReal)).map
        ((natToENN (k := k) ∘ (atomSum (k := k)))) (Set.pi univ (fun i => Iic (r i))) :=
      congrArg (fun ν : Measure (Fin k → ℝ≥0∞) => ν (Set.pi univ (fun i => Iic (r i)))) hev
    _ = _ := Measure.map_apply ((by fun_prop : Measurable (natToENN (k := k))).comp
      measurable_atomSum) hbox

lemma evalCell_finite_eq (hξ : IsPoissonRandomMeasure P ξ η) (hζ : IsPoissonRandomMeasure Q ζ η)
    {k : ℕ} (A : Fin k → Set CutPointG) (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, η (A i) < ⊤) (r : Fin k → ℝ≥0∞) :
    P.map ξ (evalCell A r) = Q.map ζ (evalCell A r) := by
  rw [map_evalCell_finite hξ A hA hfin r, map_evalCell_finite hζ A hA hfin r]
lemma iUnion_prefix : (⋃ n, stickExhaustionPrefix n) = (univ : Set CutPointG) := by
  ext p
  simp only [mem_iUnion, mem_stickExhaustionPrefix, mem_univ, iff_true]
  exact ⟨p.2.1 + 1, Nat.lt_succ_self _⟩

lemma evalCell_eq_iInter {k : ℕ} (A : Fin k → Set CutPointG) (r : Fin k → ℝ≥0∞) :
    evalCell A r = ⋂ n, evalCell (fun i => A i ∩ stickExhaustionPrefix n) r := by
  ext μ
  simp only [evalCell, mem_iInter]
  constructor
  · intro h n i
    exact (measure_mono inter_subset_left).trans (h i)
  · intro h i
    have hu : A i = ⋃ n, A i ∩ stickExhaustionPrefix n := by
      rw [← inter_iUnion, iUnion_prefix, inter_univ]
    have hm : Monotone (fun n => A i ∩ stickExhaustionPrefix n) := by
      intro a b hab p hp
      exact ⟨hp.1, lt_of_lt_of_le hp.2 hab⟩
    rw [hu]
    exact le_of_tendsto (tendsto_measure_iUnion_atTop hm)
      (Filter.Eventually.of_forall fun n => h n i)

lemma law_evalCell_eq_limit (hξ : IsPoissonRandomMeasure P ξ η) {k : ℕ}
    (A : Fin k → Set CutPointG) (hA : ∀ i, MeasurableSet (A i)) (r : Fin k → ℝ≥0∞) :
    Tendsto (fun n => P.map ξ (evalCell (fun i => A i ∩ stickExhaustionPrefix n) r)) atTop
      (𝓝 (P.map ξ (evalCell A r))) := by
  let _ : IsProbabilityMeasure P := by
    have h := hξ.poisson ∅ MeasurableSet.empty (by simp)
    have hu := congrArg (fun μ : Measure ℕ => μ univ) h
    exact ⟨by simpa [Measure.map_const] using hu⟩
  rw [evalCell_eq_iInter A r]
  have hi := tendsto_measure_iInter_atTop (μ := P)
    (s := fun n => ξ ⁻¹' evalCell (fun i => A i ∩ stickExhaustionPrefix n) r)
    (fun n => ((measurableSet_evalCell
      (fun i => (hA i).inter (measurableSet_stickExhaustionPrefix n)) r).preimage
      hξ.measurable).nullMeasurableSet)
    (fun a b hab => preimage_mono fun μ h i => by
      change μ (A i ∩ stickExhaustionPrefix a) ≤ r i
      have hs : A i ∩ stickExhaustionPrefix a ⊆ A i ∩ stickExhaustionPrefix b := by
        intro p hp
        exact ⟨hp.1, Nat.lt_of_lt_of_le hp.2 hab⟩
      exact (measure_mono hs).trans (h i))
    ⟨0, measure_ne_top _ _⟩
  have heq (n : ℕ) : P.map ξ (evalCell (fun i => A i ∩ stickExhaustionPrefix n) r) =
      P (ξ ⁻¹' evalCell (fun i => A i ∩ stickExhaustionPrefix n) r) :=
    Measure.map_apply hξ.measurable (measurableSet_evalCell
      (fun i => (hA i).inter (measurableSet_stickExhaustionPrefix n)) r)
  simp_rw [heq]
  rw [Measure.map_apply hξ.measurable (MeasurableSet.iInter fun n =>
    measurableSet_evalCell (fun i => (hA i).inter (measurableSet_stickExhaustionPrefix n)) r)]
  simp only [preimage_iInter]
  exact hi

lemma prm_map_eq (hξ : IsPoissonRandomMeasure P ξ η) (hζ : IsPoissonRandomMeasure Q ζ η)
    (hη : ∀ n, η (stickExhaustionPrefix n) < ⊤) : P.map ξ = Q.map ζ := by
  let _ : IsProbabilityMeasure P := by
    have h := hξ.poisson ∅ MeasurableSet.empty (by simp)
    have hu := congrArg (fun μ : Measure ℕ => μ univ) h
    exact ⟨by simpa [Measure.map_const] using hu⟩
  let _ : IsProbabilityMeasure Q := by
    have h := hζ.poisson ∅ MeasurableSet.empty (by simp)
    have hu := congrArg (fun μ : Measure ℕ => μ univ) h
    exact ⟨by simpa [Measure.map_const] using hu⟩
  apply ext_of_generate_finite evalCellFamily generateFrom_evalCellFamily
    isPiSystem_evalCellFamily
  · rintro _ ⟨k, A, r, hA, rfl⟩
    have hlim₁ := law_evalCell_eq_limit hξ A hA r
    have hlim₂ := law_evalCell_eq_limit hζ A hA r
    apply tendsto_nhds_unique hlim₁
    apply hlim₂.congr'
    filter_upwards [] with n
    exact (evalCell_finite_eq hξ hζ _ (fun i => (hA i).inter
      (measurableSet_stickExhaustionPrefix n)) (fun i => by
        apply (measure_mono inter_subset_right).trans_lt
        exact hη n) r).symm
  · simp

lemma measurable_poisson_pi_apply {ι : Type*} [Fintype ι] (S : Set (ι → ℕ)) :
    Measurable (fun r : ι → ℝ≥0 => Measure.pi (fun i => poissonMeasure (r i)) S) := by
  have heq : (fun r : ι → ℝ≥0 => Measure.pi (fun i => poissonMeasure (r i)) S) =
      (fun r : ι → ℝ≥0 => ∑' q : ι → ℕ,
        S.indicator (fun q => Measure.pi (fun i => poissonMeasure (r i)) {q}) q) := by
    funext r
    exact (Measure.tsum_indicator_apply_singleton _ S MeasurableSet.of_discrete).symm
  rw [heq]
  apply Measurable.tsum
  intro q
  simp only [Measure.pi_singleton]
  have hm : Measurable (fun r : ι → ℝ≥0 => ∏ i, poissonMeasure (r i) {q i}) := by
    apply Finset.measurable_prod
    intro i _
    have hi : Measurable (fun r : ℝ≥0 => poissonMeasure r {q i}) := by
      simp only [poissonMeasure_singleton]
      fun_prop
    exact hi.comp (measurable_pi_apply i)
  by_cases hq : q ∈ S <;> simp [Set.indicator, hq, hm]

lemma measurable_map_evalCell_finite_some (T : ℝ≥0) {k : ℕ} (A : Fin k → Set CutPointG)
    (hA : ∀ i, MeasurableSet (A i)) (hfin : ∀ ℓ i, stickExhaustionIntensity T ℓ (A i) < ⊤)
    (r : Fin k → ℝ≥0∞) :
    Measurable (fun ℓ => (somePRMMeasure T ℓ).map (somePRMValue T ℓ) (evalCell A r)) := by
  have heq : (fun ℓ => (somePRMMeasure T ℓ).map (somePRMValue T ℓ) (evalCell A r)) =
      (fun ℓ => Measure.pi (fun b : AtomIndex k =>
        poissonMeasure (stickExhaustionIntensity T ℓ (atom A b)).toNNReal)
        (((natToENN (k := k) ∘ (atomSum (k := k)))) ⁻¹' Set.pi univ (fun i => Iic (r i)))) := by
    funext ℓ
    exact map_evalCell_finite (some_stickExhaustionPRM T ℓ) A hA (hfin ℓ) r
  rw [heq]
  have hr : Measurable (fun (ℓ : ℕ → ℝ) (b : AtomIndex k) =>
      (stickExhaustionIntensity T ℓ (atom A b)).toNNReal) := by
    apply measurable_pi_iff.mpr
    intro b
    exact measurable_intensity_toNNReal T (atom A b) (measurableSet_atom hA b)
  have hm := (measurable_poisson_pi_apply
    (((natToENN (k := k) ∘ (atomSum (k := k)))) ⁻¹'
      Set.pi univ (fun i => Iic (r i)))).comp hr
  simpa only [Function.comp_def] using hm

end BGW.Fragmentation.CodedTreeCuts
