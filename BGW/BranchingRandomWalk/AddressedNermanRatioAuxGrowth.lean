/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxFrontier
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxTree

/-!
# Counting the near part of the coming generation

Nerman's inequality (3.20) counts children born within a fixed age of their mother.
Distinct children counted this way have either been born already or belong to the near
part of the coming generation.
-/

@[expose] public section

noncomputable section

open BGW.LocallyFinite Filter MeasureTheory
open scoped Classical ENNReal Topology

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

/-- Children in a litter with birth ages at most the fixed horizon. -/
def youngLitter (r : Reproduction) (b : ℝ) : Finset ℕ :=
  (Finset.range r.1).filter fun j => r.2 j ≤ b

variable {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)

/-- Individuals already born by the cut, including births at the cut. -/
def bornBy (t : ℝ) (ω : Ω) : Set Address :=
  {u | Present (M.tree ω) u ∧ M.birthTime ω u ≤ t}

/-- Children crossing the cut and born by the end of the window. -/
def nearGeneration (t b : ℝ) (ω : Ω) : Set Address :=
  {u | u ∈ comingGeneration M t ω ∧ M.birthTime ω u ≤ t + b}

private theorem totalBirths_eq_encard (t : ℝ) (ω : Ω) :
    M.totalBirths t ω = ((bornBy M t ω).encard : ℝ≥0∞) := by
  rw [M.totalBirths_eq, ← tsum_subtype]
  exact ENNReal.tsum_set_one _

/-- Finite total births give a finite set of addresses at the cut. -/
theorem finite_bornBy (t : ℝ) (ω : Ω) (hfin : M.totalBirths t ω ≠ ⊤) :
    (bornBy M t ω).Finite := by
  apply Set.encard_ne_top_iff.mp
  rw [totalBirths_eq_encard] at hfin
  exact_mod_cast hfin

/-- Nerman (3.20). Short-age children of all mothers born by the cut inject into
the disjoint union of the past and the near coming generation. -/
theorem sum_youngLitter_le_births_add_near (t b : ℝ) (ω : Ω) (hfin : M.totalBirths t ω ≠ ⊤) :
    ∑' u : bornBy M t ω, ((youngLitter (M.reproduction u ω) b).card : ℝ) ≤
      ((bornBy M t ω).ncard : ℝ) + (nearGeneration M t b ω).ncard := by
  let P := bornBy M t ω
  let D := nearGeneration M t b ω
  have hP : P.Finite := finite_bornBy M t ω hfin
  have hD : D.Finite := (finite_comingGeneration M t ω hfin).subset fun _ h => h.1
  let J (u : Address) := youngLitter (M.reproduction u ω) b
  let f (p : Σ _ : Address, ℕ) := p.1 ++ [p.2 + 1]
  have hinj : Function.Injective f := by
    rintro ⟨u, i⟩ ⟨v, j⟩ h
    obtain ⟨rfl, hij⟩ := List.append_inj' h (by simp)
    have : i = j := by simpa using hij
    cases this
    rfl
  have hmaps : Set.MapsTo f (hP.toFinset.sigma J) (hP.toFinset ∪ hD.toFinset : Finset _) := by
    rintro ⟨u, i⟩ hu
    obtain ⟨hu, hi⟩ := Finset.mem_sigma.mp hu
    have hp := hP.mem_toFinset.mp hu
    obtain ⟨hi, hb⟩ := Finset.mem_filter.mp hi
    have hi' : i < (M.reproduction u ω).1 := Finset.mem_range.mp hi
    have hpres : Present (M.tree ω) (u ++ [i + 1]) := by
      apply (present_snoc _ _ _).mpr
      refine ⟨hp.1, by omega, ?_⟩
      rw [M.tree_eq, count_eq_degree _ ((M.tree_eq ω) ▸ hp.1)]
      omega
    apply Finset.mem_union.mpr
    by_cases ht : M.birthTime ω (u ++ [i + 1]) ≤ t
    · exact Or.inl (hP.mem_toFinset.mpr ⟨hpres, ht⟩)
    · apply Or.inr (hD.mem_toFinset.mpr ⟨⟨u, i + 1, rfl, hpres, hp.2, lt_of_not_ge ht⟩, ?_⟩)
      have he : M.birthTime ω (u ++ [i + 1]) = M.birthTime ω u + (M.reproduction u ω).2 i := by
        simp only [M.birthTime_eq, position_snoc, Nat.add_sub_cancel]
      exact he ▸ add_le_add hp.2 hb
  have hc := (Finset.card_le_card_of_injOn f hmaps hinj.injOn).trans
    (Finset.card_union_le _ _)
  rw [Finset.card_sigma] at hc
  let _ := hP.fintype
  rw [tsum_fintype, Set.ncard_eq_toFinset_card _ hP, Set.ncard_eq_toFinset_card _ hD]
  have he : (∑ u : P, (J u).card) = ∑ u ∈ hP.toFinset, (J u).card := by
    rw [hP.toFinset_eq_toFinset]
    exact Finset.sum_set_coe (f := fun u => (J u).card) P
  exact_mod_cast he ▸ hc

/-- A window-count lower bound on the frontier mass, valid on every finite realization. -/
theorem near_count_mul_discount_le_weight (t b : ℝ) (ω : Ω) (hfin : M.totalBirths t ω ≠ ⊤) :
    (nearGeneration M t b ω).ncard * Real.exp (-(t + b)) ≤ comingGenerationWeight M t ω := by
  let D := nearGeneration M t b ω
  let I := comingGeneration M t ω
  have hI := finite_comingGeneration M t ω hfin
  have hD : D.Finite := hI.subset fun _ h => h.1
  let f := I.indicator fun u => Real.exp (-M.birthTime ω u)
  have hs : Summable f := summable_of_hasFiniteSupport
    (hI.subset (Set.support_indicator_subset ..))
  calc
    _ = ∑ _u ∈ hD.toFinset, Real.exp (-(t + b)) := by
      simp [Set.ncard_eq_toFinset_card D hD, D]
    _ ≤ ∑ u ∈ hD.toFinset, f u := by
      apply Finset.sum_le_sum
      intro u hu
      have h := hD.mem_toFinset.mp hu
      change Real.exp _ ≤ I.indicator _ u
      rw [Set.indicator_of_mem h.1]
      exact Real.exp_le_exp.mpr (neg_le_neg h.2)
    _ ≤ _ := hs.sum_le_tsum _ fun u _ => Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) u

private theorem near_count_add_past_le (t b : ℝ) (hb : 0 ≤ b) (ω : Ω)
    (hfin : M.totalBirths (t + b) ω ≠ ⊤) :
    (bornBy M t ω).ncard + (nearGeneration M t b ω).ncard ≤ (bornBy M (t + b) ω).ncard := by
  let P := bornBy M t ω
  let D := nearGeneration M t b ω
  have h : P ∪ D ⊆ bornBy M (t + b) ω := by
    rintro u (hp | hd)
    · exact ⟨hp.1, hp.2.trans (le_add_of_nonneg_right hb)⟩
    · obtain ⟨⟨_, _, _, hp, _, _⟩, htime⟩ := hd
      exact ⟨hp, htime⟩
  have hf := finite_bornBy M _ ω hfin
  have hPD : Disjoint P D := by
    rw [Set.disjoint_left]
    rintro u hp ⟨⟨_, _, _, _, _, ht⟩, _⟩
    exact ht.not_ge hp.2
  rw [← Set.ncard_union_eq hPD (hf.subset (Set.subset_union_left.trans h))
    (hf.subset (Set.subset_union_right.trans h))]
  exact Set.ncard_le_ncard h hf

/-- Nerman (5.39) from the empirical mean of short-age litters in birth order.
The near children in earlier grid intervals are distinct and already born by the cut. -/
private theorem near_row_growth_of_average_on_grid (b : ℝ) (hb : 0 < b)
    (grid : ℕ → ℝ) (hgrid : ∀ k, 0 ≤ grid k) (hstep : ∀ k, grid (k + 1) = grid k + b)
    (ω : Ω) (hfin : ∀ t, M.totalBirths t ω ≠ ⊤) {m : ℝ} (hm : 1 < m)
    (havg : Tendsto (fun k : ℕ =>
      (∑' u : bornBy M (grid k) ω, ((youngLitter (M.reproduction u ω) b).card : ℝ)) /
        (bornBy M (grid k) ω).ncard) atTop (𝓝 m)) :
    let N := fun k : ℕ => (nearGeneration M (grid k) b ω).ncard
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, 0 < N k ∧
      ∑ j ∈ Finset.range (k + 1), (N j : ℝ) ≤ C * N k := by
  intro N
  let T (k : ℕ) := (bornBy M (grid k) ω).ncard
  let A (k : ℕ) := ∑' u : bornBy M (grid k) ω, ((youngLitter (M.reproduction u ω) b).card : ℝ)
  have hacc (k : ℕ) : ∑ j ∈ Finset.range k, N j ≤ T k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h := near_count_add_past_le M (grid k) b hb.le ω (hfin _)
      change (∑ j ∈ Finset.range k, N j) + N k ≤ (bornBy M (grid (k + 1)) ω).ncard
      rw [hstep]
      exact (Nat.add_le_add_right ih _).trans h
  have hT (k : ℕ) : 0 < (T k : ℝ) := by
    have hp : ([] : Address) ∈ bornBy M (grid k) ω :=
      ⟨by simp, by simpa [M.birthTime_eq] using hgrid k⟩
    exact_mod_cast (Set.ncard_pos (finite_bornBy M _ ω (hfin _))).mpr ⟨_, hp⟩
  let δ := (m - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlim : ∀ᶠ k : ℕ in atTop, 1 + δ < A k / T k :=
    havg.eventually (Ioi_mem_nhds (by dsimp [δ]; linarith))
  refine ⟨1 + δ⁻¹, by positivity, ?_⟩
  filter_upwards [hlim] with k hk
  have hlow := (lt_div_iff₀ (hT k)).mp hk
  have hcount : A k ≤ T k + (N k : ℝ) := sum_youngLitter_le_births_add_near M _ _ ω (hfin _)
  have hN : δ * (T k : ℝ) < N k := by linarith
  have hpos : (0 : ℝ) < N k := (mul_pos hδ (hT k)).trans hN
  refine ⟨by exact_mod_cast hpos, ?_⟩
  have hK : (T k : ℝ) ≤ (N k : ℝ) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  rw [Finset.sum_range_succ]
  calc
    _ ≤ T k + (N k : ℝ) := by exact_mod_cast Nat.add_le_add_right (hacc k) (N k)
    _ ≤ _ := by rw [div_eq_mul_inv] at hK; linarith

/-- Nerman (5.39) from the empirical mean of short-age litters in birth order.
The near children in earlier grid intervals are distinct and already born by the cut. -/
theorem near_row_growth_of_youngLitter_average_shifted (b : ℝ) (hb : 0 < b)
    (a : ℝ) (ha : 0 ≤ a)
    (ω : Ω) (hfin : ∀ t, M.totalBirths t ω ≠ ⊤) {m : ℝ} (hm : 1 < m)
    (havg : Tendsto (fun k : ℕ =>
      (∑' u : bornBy M (a + k * b) ω, ((youngLitter (M.reproduction u ω) b).card : ℝ)) /
        (bornBy M (a + k * b) ω).ncard) atTop (𝓝 m)) :
    let N := fun k : ℕ => (nearGeneration M (a + k * b) b ω).ncard
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, 0 < N k ∧
      ∑ j ∈ Finset.range (k + 1), (N j : ℝ) ≤ C * N k :=
  near_row_growth_of_average_on_grid M b hb (fun k => a + (k : ℝ) * b)
    (fun _ => by positivity) (fun k => by push_cast; ring) ω hfin hm havg

/-- Nerman (5.39) from the empirical mean of short-age litters in birth order.
The near children in earlier grid intervals are distinct and already born by the cut. -/
theorem near_row_growth_of_youngLitter_average (b : ℝ) (hb : 0 < b)
    (ω : Ω) (hfin : ∀ t, M.totalBirths t ω ≠ ⊤) {m : ℝ} (hm : 1 < m)
    (havg : Tendsto (fun k : ℕ =>
      (∑' u : bornBy M (k * b) ω, ((youngLitter (M.reproduction u ω) b).card : ℝ)) /
        (bornBy M (k * b) ω).ncard) atTop (𝓝 m)) :
    let N := fun k : ℕ => (nearGeneration M (k * b) b ω).ncard
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, 0 < N k ∧
      ∑ j ∈ Finset.range (k + 1), (N j : ℝ) ≤ C * N k :=
  near_row_growth_of_average_on_grid M b hb (fun k => (k : ℝ) * b)
    (fun _ => by positivity) (fun k => by push_cast; ring) ω hfin hm havg

/-- The frontier mass of children born more than `a` time units after the cut. The real
`tsum` defaults to zero for a nonsummable family. -/
def farGenerationWeight (t a : ℝ) (ω : Ω) : ℝ :=
  ∑' u : comingGeneration M t ω,
    if t + a < M.birthTime ω u then Real.exp (-M.birthTime ω u) else 0

/-- The frontier contains at most one address per child of a past parent. -/
theorem frontier_count_le_litter_sum (t : ℝ) (ω : Ω) (hfin : M.totalBirths t ω ≠ ⊤) :
    ((comingGeneration M t ω).ncard : ℝ) ≤
      ∑' u : bornBy M t ω, ((M.reproduction u ω).1 : ℝ) := by
  let P := bornBy M t ω
  let D := comingGeneration M t ω
  have hP := finite_bornBy M t ω hfin
  have hD := finite_comingGeneration M t ω hfin
  let children := hP.toFinset.sigma (fun u => Finset.range (M.reproduction u ω).1)
  let addr (p : Σ _ : Address, ℕ) := p.1 ++ [p.2 + 1]
  have hsub : hD.toFinset ⊆ children.image addr := by
    intro u hu
    obtain ⟨v, j, rfl, hp, ht, _⟩ := hD.mem_toFinset.mp hu
    obtain ⟨hv, hj, hj'⟩ := (present_snoc _ _ _).mp hp
    rw [M.tree_eq, count_eq_degree _ ((M.tree_eq ω) ▸ hv)] at hj'
    have hi : j - 1 < (M.reproduction v ω).1 := by omega
    refine Finset.mem_image.mpr ⟨⟨v, j - 1⟩, ?_, ?_⟩
    · exact Finset.mem_sigma.mpr ⟨hP.mem_toFinset.mpr ⟨hv, ht⟩, Finset.mem_range.mpr hi⟩
    · simp only [addr, Nat.sub_add_cancel hj]
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [show children.card = ∑ u ∈ hP.toFinset, (M.reproduction u ω).1 by
    simp [children, Finset.card_sigma]] at hc
  let _ := hP.fintype
  rw [Set.ncard_eq_toFinset_card _ hD, tsum_fintype]
  have he : (∑ u : P, (M.reproduction u ω).1) =
      ∑ u ∈ hP.toFinset, (M.reproduction u ω).1 := by
    rw [hP.toFinset_eq_toFinset]
    exact Finset.sum_set_coe (f := fun u => (M.reproduction u ω).1) P
  exact_mod_cast he ▸ hc

/-- The far frontier has at most one contribution per child of a past parent,
and each has discount at most `exp (-(t + a))`. -/
theorem farGenerationWeight_le (t a : ℝ) (ω : Ω) (hfin : M.totalBirths t ω ≠ ⊤) :
    farGenerationWeight M t a ω ≤
      Real.exp (-(t + a)) * ∑' u : bornBy M t ω, ((M.reproduction u ω).1 : ℝ) := by
  let D := comingGeneration M t ω
  have hd := finite_comingGeneration M t ω hfin
  let _ := hd.fintype
  calc
    farGenerationWeight M t a ω ≤ ∑' _ : D, Real.exp (-(t + a)) := by
      unfold farGenerationWeight
      rw [tsum_fintype, tsum_fintype]
      apply Finset.sum_le_sum
      intro u _
      split_ifs with h
      · exact Real.exp_le_exp.mpr (neg_le_neg h.le)
      · exact Real.exp_nonneg _
    _ = Real.exp (-(t + a)) * D.ncard := by simp [tsum_fintype, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (frontier_count_le_litter_sum M t ω hfin) (Real.exp_nonneg _)

/-- On survival, the finite birth counts tend to infinity. -/
theorem tendsto_ncard_bornBy (ω : Ω) (hsurv : ω ∈ M.survival)
    (hfin : ∀ t, M.totalBirths t ω ≠ ⊤) :
    Tendsto (fun t : ℝ => (bornBy M t ω).ncard) atTop atTop := by
  have h := ENNReal.tendsto_nhds_top_iff_nat.mp ((mem_survival M ω).mp hsurv)
  refine tendsto_atTop.2 fun n => (h n).mono fun t ht => ?_
  have hf := finite_bornBy M t ω (hfin t)
  have he : M.totalBirths t ω = ((bornBy M t ω).ncard : ℝ≥0∞) := by
    rw [M.totalBirths_eq, ← tsum_subtype, ENNReal.tsum_set_one]
    exact_mod_cast hf.cast_ncard_eq.symm
  change (n : ℝ≥0∞) < M.totalBirths t ω at ht
  rw [he, Nat.cast_lt] at ht
  exact ht.le

/-- The short-age litter average controls the number of births relative to the frontier. -/
theorem ae_discounted_birth_count_le_weight_of_average
    (b : ℝ) (hm : 1 < (M.intensity (Set.Iic b)).toReal)
    (hfin : ∀ᵐ ω ∂M.law, ∀ t, M.totalBirths t ω ≠ ⊤)
    (havg : ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun t : ℝ =>
        (∑' u : bornBy M t ω, ((youngLitter (M.reproduction u ω) b).card : ℝ)) /
          (bornBy M t ω).ncard) atTop (𝓝 ((M.intensity (Set.Iic b)).toReal))) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      ∀ᶠ t : ℝ in atTop, Real.exp (-t) * (bornBy M t ω).ncard ≤
        (Real.exp b / (((M.intensity (Set.Iic b)).toReal - 1) / 2)) *
          comingGenerationWeight M t ω := by
  let δ := ((M.intensity (Set.Iic b)).toReal - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  filter_upwards [havg, hfin] with ω hω hf hsurv
  have havg := (hω hsurv).eventually
    (Ioi_mem_nhds (show 1 + δ < (M.intensity (Set.Iic b)).toReal by dsimp [δ]; linarith))
  filter_upwards [havg, eventually_ge_atTop (0 : ℝ)] with t htavg ht
  let T : ℝ := (bornBy M t ω).ncard
  let N : ℝ := (nearGeneration M t b ω).ncard
  have hT : 0 < T := by
    have hp : ([] : Address) ∈ bornBy M t ω := ⟨by simp, by simpa [M.birthTime_eq] using ht⟩
    dsimp [T]
    exact_mod_cast (Set.ncard_pos (finite_bornBy M t ω (hf t))).mpr ⟨_, hp⟩
  have hlow := (lt_div_iff₀ hT).mp htavg
  have hcount : ∑' u : bornBy M t ω, ((youngLitter (M.reproduction u ω) b).card : ℝ) ≤ T + N :=
    sum_youngLitter_le_births_add_near M t b ω (hf t)
  have hN : δ * T ≤ N := by linarith
  have hw : N * Real.exp (-(t + b)) ≤ comingGenerationWeight M t ω :=
    near_count_mul_discount_le_weight M t b ω (hf t)
  have he : Real.exp b * Real.exp (-(t + b)) = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    Real.exp (-t) * T = (Real.exp b / δ) * ((δ * T) * Real.exp (-(t + b))) := by
      rw [← he]
      field_simp
    _ ≤ (Real.exp b / δ) * comingGenerationWeight M t ω := by
      gcongr
      exact (mul_le_mul_of_nonneg_right hN (Real.exp_nonneg _)).trans hw

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
