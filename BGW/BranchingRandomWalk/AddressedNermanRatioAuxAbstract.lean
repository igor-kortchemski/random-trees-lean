/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryStoppedLine
public import BGW.BranchingRandomWalk.CriticalUndershoot

import BGW.BranchingRandomWalk.CriticalBinarySpinalChange

/-!
# Elementary addressed-reproduction support

The basic addressed definitions, totalized characteristic sums, finite-birth estimate, and
finite characteristic support are shared by the addressed Nerman-ratio development.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

namespace AddressedNermanRatio

/-! ## Abstract addressed reproduction -/

/-- A raw addressed reproduction model. Mathematical hypotheses are theorem premises. -/
structure AddressedReproduction (Ω : Type*) [MeasurableSpace Ω] where
  law : Measure Ω
  reproduction : Address → Ω → Reproduction
  intensity : Measure ℝ

/-- The sampling law of the addressed reproduction model. -/
add_decl_doc AddressedReproduction.law

/-- The reproduction at each address, including the data assigned to absent addresses. -/
add_decl_doc AddressedReproduction.reproduction

/-- The prescribed mean point measure of the reproduction ages. -/
add_decl_doc AddressedReproduction.intensity

namespace AddressedReproduction

variable {Ω : Type*} [MeasurableSpace Ω]
variable (M : AddressedReproduction Ω)

/-- The finite reproduction point measure, using active coordinates. Atoms may coincide. -/
def litterMeasure (r : Reproduction) : Measure ℝ :=
  ∑ i : Fin r.1, Measure.dirac (active r i)

/-- Public unfolding equation for concrete ordinary-import litter fixtures. -/
theorem litterMeasure_eq (r : Reproduction) :
    litterMeasure r = ∑ i : Fin r.1, Measure.dirac (active r i) := by
  rfl

/-- The locally finite tree determined by addressed litter sizes, via prefix pruning. -/
def tree (ω : Ω) : Tree :=
  _root_.BGW.BranchingRandomWalk.tree (fun u => M.reproduction u ω)

/-- Public unfolding equation for concrete ordinary-import tree fixtures. -/
theorem tree_eq (ω : Ω) :
    M.tree ω = _root_.BGW.BranchingRandomWalk.tree (fun u => M.reproduction u ω) := by
  rfl

/-- Birth time is the prefix sum of active parent ages; absent-address values are unused. -/
def birthTime (ω : Ω) (u : Address) : ℝ :=
  _root_.BGW.BranchingRandomWalk.position 0 (fun v => M.reproduction v ω) u

/-- Public unfolding equation for root and asymmetric-address birth-time fixtures. -/
theorem birthTime_eq (ω : Ω) (u : Address) :
    M.birthTime ω u =
      _root_.BGW.BranchingRandomWalk.position 0 (fun v => M.reproduction v ω) u := by
  rfl

/-- Nerman's `T_t`, including the root and all simultaneous births through real time `t`. -/
def totalBirths (t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' u : Address,
    {u : Address | Present (M.tree ω) u ∧ M.birthTime ω u ≤ t}.indicator
      (fun _ => (1 : ℝ≥0∞)) u

/-- Public unfolding equation for concrete simultaneous-birth and infinite-litter fixtures. -/
theorem totalBirths_eq (t : ℝ) (ω : Ω) :
    M.totalBirths t ω = ∑' u : Address,
      {u : Address | Present (M.tree ω) u ∧ M.birthTime ω u ≤ t}.indicator
        (fun _ => (1 : ℝ≥0∞)) u := by
  rfl

/-- Nerman survival: birth counts tend to `⊤` in its neighborhood filter as real time tends to
`atTop`. This imposes eventual finite thresholds, not an infinite count at a finite time. -/
def survival : Set Ω :=
  {ω | Tendsto (fun t : ℝ => M.totalBirths t ω) atTop (𝓝 (⊤ : ℝ≥0∞))}

/-- Membership in corrected Nerman survival unfolds to the defining total-birth limit. -/
theorem mem_survival {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω) (ω : Ω) :
    ω ∈ M.survival ↔
      Tendsto (fun t : ℝ => M.totalBirths t ω) atTop (𝓝 (⊤ : ℝ≥0∞)) := Iff.rfl

/-- A realization of a characteristic and its per-address copies. -/
abbrev Characteristic (Ω : Type*) := Ω → Address → ℝ → ℝ

end AddressedReproduction

/-- Finite one-sided limits at every real point; right continuity is not required. -/
def DPath (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, (∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l)) ∧
    ∃ r : ℝ, Tendsto f (𝓝[>] t) (𝓝 r)

/-- Path values are recovered from one countable dense separant by convergent sequences. -/
def SeparableOn (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ∃ a : ℕ → ℝ, (∀ n, a n ∈ s) ∧ Tendsto a atTop (𝓝 t) ∧
    Tendsto (fun n => f (a n)) atTop (𝓝 (f t))

namespace AddressedReproduction

variable {Ω : Type*} [MeasurableSpace Ω]
variable (M : AddressedReproduction Ω)

/-- A common countable dense graph separant outside one common null event. -/
def Separable (χ : AddressedReproduction.Characteristic Ω) : Prop :=
  ∃ s : Set ℝ, s.Countable ∧ Dense s ∧
    ∀ᵐ ω ∂M.law, ∀ u : Address, SeparableOn s (χ ω u)

/-- `I_chi`: a Bochner integral of the root expectation over positive ages, discounted by
`exp (-t)`. Both Bochner integrals use the zero default when not integrable; the renewal mean-age
denominator is removed. -/
def discountedExpectation (χ : AddressedReproduction.Characteristic Ω) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (∫ ω, χ ω [] t ∂M.law)

/-- Public unfolding equation for concrete discounted-expectation calculations. -/
theorem discountedExpectation_eq (χ : AddressedReproduction.Characteristic Ω) :
    M.discountedExpectation χ =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (∫ ω, χ ω [] t ∂M.law) := by
  rfl

open scoped Classical in
/-- The real `tsum` over present addresses. Nonsummable input has Mathlib's zero default;
regularity and finite birth support, not the definition, justify its mathematical meaning. -/
def characteristicSum (M : AddressedReproduction Ω) (χ : AddressedReproduction.Characteristic Ω)
    (t : ℝ) (ω : Ω) : ℝ :=
  ∑' u : Address, if Present (M.tree ω) u then χ ω u (t - M.birthTime ω u) else 0

open scoped Classical in
/-- Public unfolding equation for concrete characteristic-sum fixtures. -/
theorem characteristicSum_eq (χ : AddressedReproduction.Characteristic Ω) (t : ℝ) (ω : Ω) :
    M.characteristicSum χ t ω =
      ∑' u : Address, if Present (M.tree ω) u then χ ω u (t - M.birthTime ω u) else 0 := by
  rfl

/-- Joint reproduction/characteristic data have one common law across all addresses. -/
def SameJointLaw (χ : AddressedReproduction.Characteristic Ω) : Prop :=
  ∀ u : Address, M.law.map (fun ω => (M.reproduction u ω, χ ω u)) =
    M.law.map (fun ω => (M.reproduction [] ω, χ ω []))

/-- The possibly infinite pointwise supremum of the root characteristic in `ENNReal`. -/
def characteristicEnvelope (χ : AddressedReproduction.Characteristic Ω) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t : ℝ, ENNReal.ofReal (χ ω [] t)

/-- Exact independence, common-law, product-measurability, D-path, separability and beta-zero
envelope premises. The common separant also proves envelope measurability. -/
def RegularCharacteristic (χ : AddressedReproduction.Characteristic Ω) : Prop :=
  (∀ ω u t, 0 ≤ χ ω u t) ∧
  (∀ ω u t, t < 0 → χ ω u t = 0) ∧
  (∀ u, Measurable (fun p : Ω × ℝ => χ p.1 u p.2)) ∧
  (∀ u, Measurable (fun ω => (M.reproduction u ω, χ ω u))) ∧
  iIndepFun (fun u ω => (M.reproduction u ω, χ ω u)) M.law ∧
  M.SameJointLaw χ ∧
  (∀ᵐ ω ∂M.law, ∀ u, DPath (χ ω u)) ∧
  M.Separable χ ∧
  (∫⁻ ω, characteristicEnvelope χ ω ∂M.law) ≠ ⊤

/-- The expected reproduction point measure is the prescribed intensity. -/
def HasReproductionIntensity : Prop :=
  ∀ A : Set ℝ, MeasurableSet A →
    M.intensity A = ∫⁻ ω, litterMeasure (M.reproduction [] ω) A ∂M.law

/-- Almost surely, every active birth age in every realized addressed litter is strictly
positive. -/
def PositiveBirths : Prop :=
  ∀ᵐ ω ∂M.law, ∀ (u : Address) (i : ℕ), i < (M.reproduction u ω).1 →
    0 < (M.reproduction u ω).2 i

/-- No positive-step lattice carries full intensity mass. -/
def NonLattice : Prop :=
  ∀ h : ℝ, 0 < h → M.intensity ((Set.range (fun n : ℕ => (n : ℝ) * h))ᶜ) ≠ 0

/-- Malthusian normalization at parameter one. -/
def MalthusianOne : Prop :=
  (∫⁻ u, ENNReal.ofReal (Real.exp (-u)) ∂M.intensity) = 1

/-- The common discounted mean age is finite and strictly positive. -/
def PositiveFiniteDiscountedMeanAge : Prop :=
  (∫⁻ u, ENNReal.ofReal u * ENNReal.ofReal (Real.exp (-u)) ∂M.intensity) ≠ ⊤ ∧
    0 < ∫⁻ u, ENNReal.ofReal u * ENNReal.ofReal (Real.exp (-u)) ∂M.intensity

end AddressedReproduction


/-- Integer-time measurability and finite expected bounds give simultaneous almost-sure finite
births at all real times by Markov and monotonicity. `_hpos` is retained for interface
compatibility; this finite-bound proof works for arbitrary birth ages. -/
@[nolint unusedArguments]
theorem ae_totalBirths_ne_top_of_bound
    {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω) (bound : ℝ → ℝ≥0∞)
    (_hpos : M.PositiveBirths)
    (hmeas : ∀ n : ℕ, AEMeasurable (M.totalBirths (n : ℝ)) M.law)
    (hbound : ∀ t : ℝ, 0 ≤ t → (∫⁻ ω, M.totalBirths t ω ∂M.law) ≤ bound t)
    (hfinite : ∀ t : ℝ, 0 ≤ t → bound t ≠ ⊤) :
    ∀ᵐ ω ∂M.law, ∀ t : ℝ, M.totalBirths t ω ≠ ⊤ := by
  have hmono (ω : Ω) : Monotone (fun t : ℝ => M.totalBirths t ω) := by
    intro s t hst
    apply ENNReal.tsum_le_tsum
    intro u
    by_cases hu : Present (M.tree ω) u ∧ M.birthTime ω u ≤ s
    · have hu' : Present (M.tree ω) u ∧ M.birthTime ω u ≤ t :=
        ⟨hu.1, hu.2.trans hst⟩
      simp [hu, hu']
    · simp [hu]
  have hnat (n : ℕ) : ∀ᵐ ω ∂M.law, M.totalBirths (n : ℝ) ω < ⊤ := by
    apply ae_lt_top' (hmeas n)
    exact ne_top_of_le_ne_top (hfinite (n : ℝ) (Nat.cast_nonneg n))
      (hbound (n : ℝ) (Nat.cast_nonneg n))
  filter_upwards [ae_all_iff.2 hnat] with ω hω
  intro t
  obtain ⟨n : ℕ, htn : t ≤ (n : ℝ)⟩ := exists_nat_ge t
  exact ne_top_of_le_ne_top (hω n).ne (hmono ω htn)

/-- Vanishing at negative ages and finite births make a characteristic's nonzero support finite.
This justifies the real `tsum` regrouping, independently of its nonsummable zero default. -/
theorem finite_characteristic_support
    {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω) (t : ℝ) (ω : Ω)
    (hzero : ∀ u s, s < 0 → χ ω u s = 0) (hbirths : M.totalBirths t ω ≠ ⊤) :
    {u : Address | Present (M.tree ω) u ∧ χ ω u (t - M.birthTime ω u) ≠ 0}.Finite := by
  let A : Set Address := {u | Present (M.tree ω) u ∧ M.birthTime ω u ≤ t}
  have hA : A.Finite := by
    apply Set.encard_ne_top_iff.mp
    have hcount : M.totalBirths t ω = (A.encard : ℝ≥0∞) := by
      rw [AddressedReproduction.totalBirths, ← tsum_subtype]
      exact ENNReal.tsum_set_one _
    rw [hcount] at hbirths
    exact_mod_cast hbirths
  apply hA.subset
  intro u hu
  have htime : M.birthTime ω u ≤ t := by
    by_contra h
    exact hu.2 (hzero u (t - M.birthTime ω u) (sub_neg_of_lt (lt_of_not_ge h)))
  exact ⟨hu.1, htime⟩



namespace BranchingProcess

/-- Compatibility form of the addressed-survival unfolding equation. -/
theorem mem_survival {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω) (ω : Ω) :
    ω ∈ M.survival ↔
      Tendsto (fun t : ℝ => M.totalBirths t ω) atTop (𝓝 (⊤ : ℝ≥0∞)) :=
  AddressedReproduction.mem_survival M ω

/-- Arbitrarily many distinct births by finite real times give corrected survival. -/
private theorem survival_of_injective_births {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) {ω : Ω}
    (h : ∀ n : ℕ, ∃ f : Fin (n + 1) → Address, Function.Injective f ∧
      ∀ k, Present (M.tree ω) (f k)) : ω ∈ M.survival := by
  classical
  rw [mem_survival]
  apply ENNReal.tendsto_nhds_top
  intro n
  obtain ⟨f, hinj, hpresent⟩ := h n
  obtain ⟨t, ht⟩ := (Set.finite_range fun k => M.birthTime ω (f k)).bddAbove
  let A : Set Address := {u | Present (M.tree ω) u ∧ M.birthTime ω u ≤ t}
  have hfA : Set.range f ⊆ A := by
    rintro u ⟨k, rfl⟩
    exact ⟨hpresent k, ht ⟨k, rfl⟩⟩
  have hcount : M.totalBirths t ω = (A.encard : ℝ≥0∞) := by
    rw [M.totalBirths_eq, ← tsum_subtype]
    exact ENNReal.tsum_set_one _
  have hn : (n : ℝ≥0∞) < M.totalBirths t ω := by
    calc
      (n : ℝ≥0∞) < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
      _ = (Set.range f).encard := by simp [hinj.encard_range]
      _ ≤ A.encard := by exact_mod_cast Set.encard_le_encard hfA
      _ = M.totalBirths t ω := hcount.symm
  filter_upwards [eventually_ge_atTop t] with s hts
  have hmono : M.totalBirths t ω ≤ M.totalBirths s ω := by
    rw [M.totalBirths_eq, M.totalBirths_eq]
    apply ENNReal.tsum_le_tsum
    intro u
    by_cases hu : Present (M.tree ω) u ∧ M.birthTime ω u ≤ t
    · have hus : Present (M.tree ω) u ∧ M.birthTime ω u ≤ s :=
        ⟨hu.1, hu.2.trans hts⟩
      simp [Set.indicator, hu, hus]
    · by_cases hus : Present (M.tree ω) u ∧ M.birthTime ω u ≤ s
      · by_cases htime : M.birthTime ω u ≤ t
        · exact (hu ⟨hus.1, htime⟩).elim
        · simp [Set.indicator, hus.1, htime]
      · simp [Set.indicator, hu, hus]
  exact hn.trans_le hmono

/-- A strict sequence of represented vertices gives arbitrarily many distinct addressed births. -/
private theorem survival_of_strictMono_bijOn {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) {ω : Ω} {F : Address → Address} {S : Set Address}
    (hbij : Set.BijOn F {u | Present (M.tree ω) u} S)
    {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (hmem : ∀ n, List.replicate (τ n) 1 ∈ S) : ω ∈ M.survival := by
  choose u hupresent hu using fun n => hbij.surjOn (hmem n)
  apply survival_of_injective_births M
  intro n
  let v : Fin (n + 1) → Address := fun k => u k
  refine ⟨v, ?_, fun k => hupresent k⟩
  intro a b hab
  apply Fin.ext
  apply hτ.injective
  have heq : List.replicate (τ a) 1 = List.replicate (τ b) 1 := by
    rw [← hu a, ← hu b]
    exact congrArg F hab
  simpa using congrArg List.length heq

/-- On a product law, a strict record lineage on the original coordinate gives survival. -/
theorem ae_survival_of_strictMono_bijOn {Ω Φ : Type*} [MeasurableSpace Ω] [MeasurableSpace Φ]
    (M : AddressedReproduction (Ω × Φ)) {μ : Measure Ω} (g : Ω → Φ)
    (hmap : M.law.map Prod.fst = μ)
    (hfiller : ∀ x f g, (x, f) ∈ M.survival ↔ (x, g) ∈ M.survival)
    {F : Ω → Address → Address} {S : Ω → Set Address}
    (h : ∀ᵐ x ∂μ, Set.BijOn (F x) {u | Present (M.tree (x, g x)) u} (S x) ∧
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ n, List.replicate (τ n) 1 ∈ S x) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival := by
  have hbase : ∀ᵐ x ∂M.law.map Prod.fst, ∀ f : Φ, (x, f) ∈ M.survival := by
    rw [hmap]
    filter_upwards [h] with x hx
    intro f
    rw [hfiller x f (g x)]
    obtain ⟨hbij, τ, hτ, hmem⟩ := hx
    exact survival_of_strictMono_bijOn M hbij hτ hmem
  exact (ae_of_ae_map measurable_fst.aemeasurable hbase).mono fun _ hp => hp _

/-- Unfold the existence of the two one-sided path limits. -/
theorem dPath_iff (f : ℝ → ℝ) :
    DPath f ↔ ∀ t : ℝ, (∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l)) ∧
      ∃ r : ℝ, Tendsto f (𝓝[>] t) (𝓝 r) := Iff.rfl

/-- Unfold recovery of the path graph by sequences from a separant. -/
theorem separableOn_iff (s : Set ℝ) (f : ℝ → ℝ) :
    SeparableOn s f ↔ ∀ t : ℝ, ∃ a : ℕ → ℝ,
      (∀ n, a n ∈ s) ∧ Tendsto a atTop (𝓝 t) ∧
      Tendsto (fun n => f (a n)) atTop (𝓝 (f t)) := Iff.rfl

/-- Unfold the existence of a common countable separant. -/
theorem separable_iff {Ω : Type*} [MeasurableSpace Ω] {M : AddressedReproduction Ω}
    (χ : AddressedReproduction.Characteristic Ω) :
    M.Separable χ ↔ ∃ s : Set ℝ, s.Countable ∧ Dense s ∧
      ∀ᵐ ω ∂M.law, ∀ u : Address, SeparableOn s (χ ω u) := Iff.rfl

/-- Unfold the common joint law of reproduction and the characteristic. -/
theorem sameJointLaw_iff {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω) :
    M.SameJointLaw χ ↔ ∀ u : Address, M.law.map (fun ω => (M.reproduction u ω, χ ω u)) =
      M.law.map (fun ω => (M.reproduction [] ω, χ ω [])) := Iff.rfl

/-- The envelope is the supremum over local ages at the root. -/
theorem characteristicEnvelope_eq {Ω : Type*}
    (χ : AddressedReproduction.Characteristic Ω) (ω : Ω) :
    AddressedReproduction.characteristicEnvelope χ ω = ⨆ t : ℝ, ENNReal.ofReal (χ ω [] t) := by
  rfl

/-- Unfold the regular characteristic assumptions for assembly from local data. -/
theorem regularCharacteristic_iff {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω) :
    M.RegularCharacteristic χ ↔
      (∀ ω u t, 0 ≤ χ ω u t) ∧
      (∀ ω u t, t < 0 → χ ω u t = 0) ∧
      (∀ u, Measurable (fun p : Ω × ℝ => χ p.1 u p.2)) ∧
      (∀ u, Measurable (fun ω => (M.reproduction u ω, χ ω u))) ∧
      iIndepFun (fun u ω => (M.reproduction u ω, χ ω u)) M.law ∧
      M.SameJointLaw χ ∧
      (∀ᵐ ω ∂M.law, ∀ u, DPath (χ ω u)) ∧
      M.Separable χ ∧
      (∫⁻ ω, AddressedReproduction.characteristicEnvelope χ ω ∂M.law) ≠ ⊤ := Iff.rfl

/-- Unfold the prescribed expected reproduction point measure. -/
theorem hasReproductionIntensity_iff {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) :
    M.HasReproductionIntensity ↔ ∀ A : Set ℝ, MeasurableSet A →
      M.intensity A = ∫⁻ ω, AddressedReproduction.litterMeasure (M.reproduction [] ω) A ∂M.law :=
  Iff.rfl

/-- Unfold strictly positive active birth ages. -/
theorem positiveBirths_iff {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω) :
    M.PositiveBirths ↔ ∀ᵐ ω ∂M.law, ∀ (u : Address) (i : ℕ),
      i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i :=
  Iff.rfl

/-- Unfold absence of a full-mass lattice. -/
theorem nonLattice_iff {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω) :
    M.NonLattice ↔
      ∀ h : ℝ, 0 < h → M.intensity ((Set.range (fun n : ℕ => (n : ℝ) * h))ᶜ) ≠ 0 :=
  Iff.rfl

/-- Unfold the Malthusian normalization in tilt-one age. -/
theorem malthusianOne_iff {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω) :
    M.MalthusianOne ↔ (∫⁻ u, ENNReal.ofReal (Real.exp (-u)) ∂M.intensity) = 1 :=
  Iff.rfl

/-- Unfold the positive finite discounted mean. -/
theorem positiveFiniteDiscountedMeanAge_iff {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) :
    M.PositiveFiniteDiscountedMeanAge ↔
      (∫⁻ u, ENNReal.ofReal u * ENNReal.ofReal (Real.exp (-u)) ∂M.intensity) ≠ ⊤ ∧
        0 < ∫⁻ u, ENNReal.ofReal u * ENNReal.ofReal (Real.exp (-u)) ∂M.intensity :=
  Iff.rfl

/-- Nonnegativity projection of a regular characteristic. -/
theorem regularCharacteristic_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) (χ : AddressedReproduction.Characteristic Ω)
    (h : M.RegularCharacteristic χ) : ∀ ω u t, 0 ≤ χ ω u t := h.1

/-- Joint independence projection of a regular characteristic. -/
theorem regularCharacteristic_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) (χ : AddressedReproduction.Characteristic Ω)
    (h : M.RegularCharacteristic χ) :
    iIndepFun (fun u ω => (M.reproduction u ω, χ ω u)) M.law := h.2.2.2.2.1

/-- Duplicating a characteristic preserves independence of the joint reproduction data. -/
theorem iIndepFun_pair_pair {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω)
    (h : iIndepFun (fun u ω => (M.reproduction u ω, χ ω u)) M.law) :
    iIndepFun (fun u ω => (M.reproduction u ω, χ ω u, χ ω u)) M.law := by
  simpa only [Function.comp_def] using h.comp (fun _ p => (p.1, p.2, p.2))
    (fun _ => measurable_fst.prodMk (measurable_snd.prodMk measurable_snd))

/-- A ratio tending to one has an eventually positive denominator on survival. -/
theorem eventually_characteristicSum_pos_of_ratio {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) (ψ : AddressedReproduction.Characteristic Ω)
    (hnonneg : ∀ ω u t, 0 ≤ ψ ω u t) (hI : 0 < M.discountedExpectation ψ)
    (hratio : ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun t : ℝ => M.characteristicSum ψ t ω / M.characteristicSum ψ t ω)
        atTop (𝓝 (M.discountedExpectation ψ / M.discountedExpectation ψ))) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      ∀ᶠ t : ℝ in atTop, 0 < M.characteristicSum ψ t ω := by
  filter_upwards [hratio] with ω hω
  intro hsurv
  have ht := hω hsurv
  have ht1 : Tendsto (fun t : ℝ => M.characteristicSum ψ t ω /
      M.characteristicSum ψ t ω) atTop (𝓝 1) := by
    simpa only [div_self hI.ne'] using ht
  have hev : ∀ᶠ t : ℝ in atTop, 0 < M.characteristicSum ψ t ω /
      M.characteristicSum ψ t ω := ht1.eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hev] with t ht
  have hz : 0 ≤ M.characteristicSum ψ t ω := by
    rw [M.characteristicSum_eq]
    apply tsum_nonneg
    intro u
    by_cases hu : Present (M.tree ω) u
    · simp only [hu, ite_eq_left]
      exact hnonneg ω u _
    · simp [hu]
  have hzne : M.characteristicSum ψ t ω ≠ 0 := by
    intro hzero
    simp [hzero] at ht
  exact lt_of_le_of_ne hz (Ne.symm hzne)

end BranchingProcess

end AddressedNermanRatio

end BGW.BranchingRandomWalk
