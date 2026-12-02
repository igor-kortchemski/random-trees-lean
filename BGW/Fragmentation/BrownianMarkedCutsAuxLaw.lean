/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.LengthMeasure
public import BGW.Probability.PoissonRandomMeasure
public import BGW.Probability.NNRealLebesgue
import BGW.Fragmentation.BrownianMarkedCutsAuxCounts
import BGW.Fragmentation.BrownianMarkedCutsAux
import BGW.Fragmentation.BrownianMarkedCutsAuxTiling

/-!
# Uniqueness in law for Poisson random measures with σ-finite intensity

The finite-count cells from `CodedTreeCuts` apply on an arbitrary measurable space.
An increasing exhaustion by finite-intensity sets then determines the full random measure.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace BGW.Fragmentation.MarkedPoissonCuts

open BGW.Probability

variable {Ω Ω' M : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace M]
variable {P : Measure Ω} {Q : Measure Ω'} {η : Measure M}
variable {ξ : Ω → Measure M} {ζ : Ω' → Measure M}

private theorem measurable_prmCount {g : Ω → Measure M} (hg : Measurable g)
    {A : Set M} (hA : MeasurableSet A) : Measurable (fun ω => prmCount (g ω) A) :=
  ((Measure.measurable_coe hA).comp hg).ennreal_toNNReal.nat_floor

/-- Boolean signs with at least one positive coordinate. -/
private abbrev AtomIndex (k : ℕ) := {b : Fin k → Bool // ∃ i, b i}

private noncomputable def atom {k : ℕ} (A : Fin k → Set M) (b : AtomIndex k) : Set M :=
  ⋂ i, if b.1 i then A i else (A i)ᶜ

private lemma measurableSet_atom {k : ℕ} {A : Fin k → Set M}
    (hA : ∀ i, MeasurableSet (A i)) (b : AtomIndex k) : MeasurableSet (atom A b) := by
  apply MeasurableSet.iInter
  intro i
  by_cases hi : b.1 i <;> simp [hi, hA i, (hA i).compl]

omit [MeasurableSpace M] in
private lemma atom_disjoint {k : ℕ} {A : Fin k → Set M} :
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

private lemma atom_lt_top {k : ℕ} {A : Fin k → Set M} (hfin : ∀ i, η (A i) < ⊤)
    (b : AtomIndex k) : η (atom A b) < ⊤ := by
  obtain ⟨i, hi⟩ := b.2
  apply (measure_mono ?_).trans_lt (hfin i)
  exact iInter_subset_of_subset i (by simp [hi])

omit [MeasurableSpace M] in
private lemma atom_union {k : ℕ} (A : Fin k → Set M) (i : Fin k) :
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

private noncomputable def atomSum {k : ℕ} (q : AtomIndex k → ℕ) (i : Fin k) : ℕ :=
  ∑ b ∈ Finset.univ.filter (fun b : AtomIndex k => b.1 i), q b

private lemma measurable_atomSum {k : ℕ} : Measurable (atomSum (k := k)) := by
  apply measurable_pi_iff.mpr
  intro i
  apply Finset.measurable_sum
  intro b _
  exact measurable_pi_apply b

private lemma ae_atomSum (hξ : IsPoissonRandomMeasure P ξ η) {k : ℕ} (A : Fin k → Set M)
    (hA : ∀ i, MeasurableSet (A i)) (hfin : ∀ i, η (A i) < ⊤) :
    ∀ᵐ ω ∂P, (fun i => prmCount (ξ ω) (A i)) =
      atomSum (fun b => prmCount (ξ ω) (atom A b)) := by
  have hca : ∀ᵐ ω ∂P, ∀ i, (prmCount (ξ ω) (A i) : ℝ≥0∞) = ξ ω (A i) :=
    ae_all_iff.2 fun i => ae_natCount_cast hξ (hA i) (hfin i)
  have hcb : ∀ᵐ ω ∂P, ∀ b : AtomIndex k,
      (prmCount (ξ ω) (atom A b) : ℝ≥0∞) = ξ ω (atom A b) :=
    ae_all_iff.2 fun b => ae_natCount_cast hξ (measurableSet_atom hA b) (atom_lt_top hfin b)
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

private lemma map_prmCount_arbitrary (hξ : IsPoissonRandomMeasure P ξ η) {k : ℕ}
    (A : Fin k → Set M) (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, η (A i) < ⊤) :
    P.map (fun ω i => prmCount (ξ ω) (A i)) =
      (Measure.pi (fun b : AtomIndex k => poissonMeasure (η (atom A b)).toNNReal)).map
        atomSum := by
  have hvec : Measurable (fun ω b => prmCount (ξ ω) (atom A b)) := by
    apply measurable_pi_iff.mpr
    intro b
    exact measurable_prmCount hξ.measurable (measurableSet_atom hA b)
  let e : Fin (Fintype.card (AtomIndex k)) ≃ AtomIndex k := (Fintype.equivFin _).symm
  have hi₀ := hξ.indep (Fintype.card (AtomIndex k)) (fun j => atom A (e j))
    (fun j => measurableSet_atom hA (e j)) (fun j => atom_lt_top hfin (e j))
    (fun _ _ h => atom_disjoint (e.injective.ne h))
  have hi : iIndepFun (fun b : AtomIndex k => fun ω => prmCount (ξ ω) (atom A b)) P := by
    exact hi₀.of_precomp e.surjective
  have hb : P.map (fun ω b => prmCount (ξ ω) (atom A b)) =
      Measure.pi (fun b : AtomIndex k => poissonMeasure (η (atom A b)).toNNReal) := by
    unfold prmCount at hi ⊢
    rw [hi.map_fun_eq_pi_map]
    · congr 1
      funext b
      exact hξ.poisson (atom A b) (measurableSet_atom hA b) (atom_lt_top hfin b)
    · intro b
      exact (measurable_prmCount hξ.measurable
        (measurableSet_atom hA b)).aemeasurable
  calc
    P.map (fun ω i => prmCount (ξ ω) (A i)) =
        P.map (fun ω => atomSum (fun b => prmCount (ξ ω) (atom A b))) :=
      Measure.map_congr (ae_atomSum hξ A hA hfin)
    _ = (P.map (fun ω b => prmCount (ξ ω) (atom A b))).map atomSum :=
      (Measure.map_map measurable_atomSum hvec).symm
    _ = _ := by rw [hb]

private def evalCell {k : ℕ} (A : Fin k → Set M) (r : Fin k → ℝ≥0∞) : Set (Measure M) :=
  {μ | ∀ i, μ (A i) ≤ r i}

private def evalCellFamily : Set (Set (Measure M)) :=
  {s | ∃ (k : ℕ) (A : Fin k → Set M) (r : Fin k → ℝ≥0∞),
    (∀ i, MeasurableSet (A i)) ∧ s = evalCell A r}

private lemma measurableSet_evalCell {k : ℕ} {A : Fin k → Set M}
    (hA : ∀ i, MeasurableSet (A i)) (r : Fin k → ℝ≥0∞) :
    MeasurableSet (evalCell A r) := by
  rw [show evalCell A r = ⋂ i, (fun μ : Measure M => μ (A i)) ⁻¹' Iic (r i) by
    ext μ; simp [evalCell]]
  exact MeasurableSet.iInter fun i => (Measure.measurable_coe (hA i)) measurableSet_Iic

private lemma isPiSystem_evalCellFamily : IsPiSystem (evalCellFamily (M := M)) := by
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

private lemma generateFrom_evalCellFamily :
    (inferInstance : MeasurableSpace (Measure M)) = .generateFrom evalCellFamily := by
  apply le_antisymm
  · refine iSup₂_le fun A hA => ?_
    have hm : Measurable[.generateFrom evalCellFamily] (fun μ : Measure M => μ A) := by
      apply measurable_of_Iic
      intro r
      rw [show (fun μ : Measure M => μ A) ⁻¹' Iic r =
        evalCell (fun _ : Fin 1 => A) (fun _ => r) by ext μ; simp [evalCell]]
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨1, (fun _ : Fin 1 => A), (fun _ => r), fun i => hA, rfl⟩
    exact hm.comap_le
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro _ ⟨k, A, r, hA, rfl⟩
    exact measurableSet_evalCell hA r

private noncomputable def natToENN {k : ℕ} (q : Fin k → ℕ) (i : Fin k) : ℝ≥0∞ := q i

private lemma map_evalCell_finite (hξ : IsPoissonRandomMeasure P ξ η) {k : ℕ}
    (A : Fin k → Set M) (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, η (A i) < ⊤) (r : Fin k → ℝ≥0∞) :
    P.map ξ (evalCell A r) =
      Measure.pi (fun b : AtomIndex k => poissonMeasure (η (atom A b)).toNNReal)
        (((natToENN (k := k) ∘ (atomSum (k := k)))) ⁻¹' Set.pi univ (fun i => Iic (r i))) := by
  have horigm : Measurable (fun ω i => prmCount (ξ ω) (A i)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_prmCount hξ.measurable (hA i)
  have hnatm : Measurable (natToENN (k := k)) := by fun_prop
  have hce : ∀ᵐ ω ∂P, (fun i => ξ ω (A i)) =
      natToENN (fun i => prmCount (ξ ω) (A i)) :=
    (ae_all_iff.2 fun i => ae_natCount_cast hξ (hA i) (hfin i)).mono
      fun _ h => funext fun i => (h i).symm
  have hev : P.map (fun ω i => ξ ω (A i)) =
      (Measure.pi (fun b : AtomIndex k => poissonMeasure (η (atom A b)).toNNReal)).map
        ((natToENN (k := k) ∘ (atomSum (k := k)))) := by
    calc
      P.map (fun ω i => ξ ω (A i)) =
          P.map (fun ω => natToENN (fun i => prmCount (ξ ω) (A i))) :=
        Measure.map_congr hce
      _ = (P.map (fun ω i => prmCount (ξ ω) (A i))).map natToENN :=
        (Measure.map_map hnatm horigm).symm
      _ = ((Measure.pi (fun b : AtomIndex k =>
          poissonMeasure (η (atom A b)).toNNReal)).map atomSum).map natToENN := by
        rw [map_prmCount_arbitrary hξ A hA hfin]
      _ = _ := Measure.map_map hnatm measurable_atomSum
  have hevalm : Measurable (fun ω i => ξ ω (A i)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (Measure.measurable_coe (hA i)).comp hξ.measurable
  have hbox : MeasurableSet (Set.pi univ (fun i => Iic (r i))) :=
    MeasurableSet.pi (Set.to_countable _) fun i _ => measurableSet_Iic
  calc
    P.map ξ (evalCell A r) =
        P.map (fun ω i => ξ ω (A i)) (Set.pi univ (fun i => Iic (r i))) := by
      rw [Measure.map_apply hξ.measurable (measurableSet_evalCell hA r),
        Measure.map_apply hevalm hbox]
      apply congrArg P
      ext ω
      simp [evalCell, Pi.le_def]
    _ = (Measure.pi (fun b : AtomIndex k => poissonMeasure (η (atom A b)).toNNReal)).map
        ((natToENN (k := k) ∘ (atomSum (k := k)))) (Set.pi univ (fun i => Iic (r i))) :=
      congrArg (fun ν : Measure (Fin k → ℝ≥0∞) => ν (Set.pi univ (fun i => Iic (r i))))
        hev
    _ = _ := Measure.map_apply ((by fun_prop : Measurable (natToENN (k := k))).comp
      measurable_atomSum) hbox

private lemma evalCell_finite_eq (hξ : IsPoissonRandomMeasure P ξ η)
    (hζ : IsPoissonRandomMeasure Q ζ η)
    {k : ℕ} (A : Fin k → Set M) (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, η (A i) < ⊤) (r : Fin k → ℝ≥0∞) :
    P.map ξ (evalCell A r) = Q.map ζ (evalCell A r) := by
  rw [map_evalCell_finite hξ A hA hfin r, map_evalCell_finite hζ A hA hfin r]
private lemma evalCell_eq_iInter [SigmaFinite η] {k : ℕ}
    (A : Fin k → Set M) (r : Fin k → ℝ≥0∞) :
    evalCell A r = ⋂ n, evalCell (fun i => A i ∩ spanningSets η n) r := by
  ext μ
  simp only [evalCell, mem_iInter]
  constructor
  · intro h n i
    exact (measure_mono inter_subset_left).trans (h i)
  · intro h i
    have hu : A i = ⋃ n, A i ∩ spanningSets η n := by
      rw [← inter_iUnion, iUnion_spanningSets η, inter_univ]
    have hm : Monotone (fun n => A i ∩ spanningSets η n) :=
      fun _ _ hab => inter_subset_inter_right _ (spanningSets_mono hab)
    rw [hu]
    exact le_of_tendsto (tendsto_measure_iUnion_atTop hm)
      (Filter.Eventually.of_forall fun n => h n i)

private lemma law_evalCell_eq_limit [SigmaFinite η]
    (hξ : IsPoissonRandomMeasure P ξ η) {k : ℕ}
    (A : Fin k → Set M) (hA : ∀ i, MeasurableSet (A i)) (r : Fin k → ℝ≥0∞) :
    Tendsto (fun n => P.map ξ (evalCell (fun i => A i ∩ spanningSets η n) r)) atTop
      (𝓝 (P.map ξ (evalCell A r))) := by
  let _ : IsProbabilityMeasure P := by
    have h := hξ.poisson ∅ MeasurableSet.empty (by simp)
    have hu := congrArg (fun μ : Measure ℕ => μ univ) h
    exact ⟨by simpa [Measure.map_const] using hu⟩
  rw [evalCell_eq_iInter (η := η) A r]
  have hi := tendsto_measure_iInter_atTop (μ := P)
    (s := fun n => ξ ⁻¹' evalCell (fun i => A i ∩ spanningSets η n) r)
    (fun n => ((measurableSet_evalCell
      (fun i => (hA i).inter (measurableSet_spanningSets η n)) r).preimage
      hξ.measurable).nullMeasurableSet)
    (fun a b hab => preimage_mono fun μ h i => by
      change μ (A i ∩ spanningSets η a) ≤ r i
      have hs : A i ∩ spanningSets η a ⊆ A i ∩ spanningSets η b :=
        inter_subset_inter_right _ (spanningSets_mono hab)
      exact (measure_mono hs).trans (h i))
    ⟨0, measure_ne_top _ _⟩
  have heq (n : ℕ) : P.map ξ (evalCell (fun i => A i ∩ spanningSets η n) r) =
      P (ξ ⁻¹' evalCell (fun i => A i ∩ spanningSets η n) r) :=
    Measure.map_apply hξ.measurable (measurableSet_evalCell
      (fun i => (hA i).inter (measurableSet_spanningSets η n)) r)
  simp_rw [heq]
  rw [Measure.map_apply hξ.measurable (MeasurableSet.iInter fun n =>
    measurableSet_evalCell (fun i => (hA i).inter (measurableSet_spanningSets η n)) r)]
  simp only [preimage_iInter]
  exact hi

/-- The joint counts on finite-intensity sets determine the law of a σ-finite PRM. -/
private theorem prm_map_eq [SigmaFinite η]
    (hξ : IsPoissonRandomMeasure P ξ η) (hζ : IsPoissonRandomMeasure Q ζ η) :
    P.map ξ = Q.map ζ := by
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
      (measurableSet_spanningSets η n)) (fun i => by
        apply (measure_mono inter_subset_right).trans_lt
        exact measure_spanningSets_lt_top η n) r).symm
  · simp

end BGW.Fragmentation.MarkedPoissonCuts

namespace BGW.Fragmentation

open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.Probability

/-- On a fixed real tree, the intrinsic length-time intensity determines the law of the rain.
This identifies the same law for any two dense stick exhaustions. BM13:513--531. -/
theorem map_eq_of_isPoissonRandomMeasure_lengthMeasure {Ω₁ Ω₂ X : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    (ξ₁ : Ω₁ → Measure (ℝ≥0 × X)) (ξ₂ : Ω₂ → Measure (ℝ≥0 × X))
    (hξ₁ : IsPoissonRandomMeasure P₁ ξ₁ (lebNN.prod (lengthMeasure X)))
    (hξ₂ : IsPoissonRandomMeasure P₂ ξ₂ (lebNN.prod (lengthMeasure X))) :
    P₁.map ξ₁ = P₂.map ξ₂ := by
  let _ : SigmaFinite lebNN := MarkedPoissonCuts.sigmaFinite_time
  let _ : SigmaFinite (lengthMeasure X) := sigmaFinite_lengthMeasure h4 hseg
  exact MarkedPoissonCuts.prm_map_eq hξ₁ hξ₂

/-- Isometric real-tree carriers have the same intrinsic rain law: mapping each source mark by
the isometry identifies it with every rain of the target's intrinsic length-time intensity. -/
theorem map_eq_of_isPoissonRandomMeasure_lengthMeasure_isometry {Ω₁ Ω₂ X Y : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (f : X ≃ᵢ Y)
    (ξ₁ : Ω₁ → Measure (ℝ≥0 × X)) (ξ₂ : Ω₂ → Measure (ℝ≥0 × Y))
    (hξ₁ : IsPoissonRandomMeasure P₁ ξ₁ (lebNN.prod (lengthMeasure X)))
    (hξ₂ : IsPoissonRandomMeasure P₂ ξ₂ (lebNN.prod (lengthMeasure Y))) :
    P₁.map (fun ω => (ξ₁ ω).map (fun p => (p.1, f p.2))) = P₂.map ξ₂ := by
  have hf : Measurable f := f.continuous.measurable
  have h4Y := FourPoint.of_isometryEquiv f h4
  have hsegY (a b : Y) : ∃ γ, IsSegment a b γ := by
    obtain ⟨γ, hγ⟩ := hseg (f.symm a) (f.symm b)
    have hdist : dist (f.symm a) (f.symm b) = dist a b := f.symm.dist_eq _ _
    refine ⟨f ∘ γ, ?_, ?_, ?_⟩
    · simp [hγ.1]
    · simp [← hdist, hγ.2.1]
    · intro u hu v hv
      rw [← hdist] at hu hv
      simpa only [Function.comp_apply, f.dist_eq] using hγ.2.2 u hu v hv
  have hsk : f ⁻¹' skeleton Y = skeleton X := by
    ext x
    simp only [mem_preimage, mem_skeleton_iff_exists_mem_openSegment]
    constructor
    · rintro ⟨a, b, hab⟩
      refine ⟨f.symm a, f.symm b, ?_⟩
      have hh := hab
      rw [mem_openSegment_iff, mem_segment_iff] at hh ⊢
      simpa only [← f.symm.dist_eq a (f x), ← f.symm.dist_eq (f x) b,
        ← f.symm.dist_eq a b, f.symm_apply_apply, ← f.symm.injective.ne_iff] using hh
    · rintro ⟨a, b, hab⟩
      refine ⟨f a, f b, ?_⟩
      simpa only [mem_openSegment_iff, mem_segment_iff, f.dist_eq, f.injective.ne_iff] using hab
  have hlen : (lengthMeasure X).map f = lengthMeasure Y := by
    unfold lengthMeasure
    rw [← hsk, ← Measure.restrict_map hf (measurableSet_skeleton h4Y), f.map_hausdorffMeasure]
  let _ : SigmaFinite (lengthMeasure X) := sigmaFinite_lengthMeasure h4 hseg
  have hη : (lebNN.prod (lengthMeasure X)).map (fun p => (p.1, f p.2)) =
      lebNN.prod (lengthMeasure Y) := by
    change (lebNN.prod (lengthMeasure X)).map (Prod.map id f) = _
    rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id, hlen]
  have hprm := MarkedPoissonCuts.prm_map hξ₁ (fun p => (p.1, f p.2))
    (measurable_fst.prodMk (hf.comp measurable_snd))
  rw [hη] at hprm
  exact map_eq_of_isPoissonRandomMeasure_lengthMeasure h4Y hsegY P₁ P₂ _ ξ₂ hprm hξ₂

end BGW.Fragmentation
