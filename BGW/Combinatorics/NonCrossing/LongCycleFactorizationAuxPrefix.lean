/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.GeodesicKreweras
public import BGW.Probability.WeightedFinite
import all BGW.Combinatorics.NonCrossing.GeodesicKrewerasAux2

/-!
# Counting a fixed prefix-partition fibre

Splitting a minimal factorization after a prescribed prefix identifies its fibre with a product
of prefix and suffix factorizations. A uniform finite pushforward is then evaluated by the
cardinality of that fibre.
-/

@[expose] public section

namespace BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxPrefix

open BGW BGW.Combinatorics BGW.Combinatorics.NonCrossing
open BGW.Combinatorics.NonCrossingPartition
open scoped BigOperators ENNReal NNReal

noncomputable section

/-- Splitting a minimal long-cycle word identifies the fibre over a prescribed block count. -/
theorem card_prefixFactorizationFiber {n K : ℕ} (hn : 1 ≤ n)
    (P : NonCrossingPartition n) (hK : K = n - blockCount P) :
    Fintype.card {f : MinimalFactorization (finRotate n) // prefixPartition n K f = P} =
      Fintype.card (MinimalFactorization (increasingCyclePerm P.1)) *
        Fintype.card (MinimalFactorization
          (finRotate n * (increasingCyclePerm P.1).symm)) := by
  classical
  let σ := increasingCyclePerm P.1
  let τ := finRotate n * σ.symm
  have hσparts : (cyclePartition σ).parts.card = blockCount P := by
    exact congrArg (fun R => R.parts.card) (cyclePartition_increasingCyclePerm P.1)
  have hτparts : (cyclePartition τ).parts.card = blockCount (krewerasComplement P) := by
    change (cyclePartition τ).parts.card = (krewerasComplement P).1.parts.card
    have heq : finRotate n * krewerasPerm σ * (finRotate n)⁻¹ = τ := by
      dsimp only [τ, krewerasPerm]
      group
    rw [← heq, card_parts_cyclePartition_conj, krewerasComplement_eq_cyclePartition]
  have hlen : (n - (cyclePartition σ).parts.card) +
      (n - (cyclePartition τ).parts.card) =
        n - (cyclePartition (finRotate n)).parts.card := by
    rw [hσparts, hτparts, card_parts_finRotate]
    simp only [show n ≠ 0 by omega, ↓reduceIte]
    have hb := blockCount_krewerasComplement hn P
    change P.1.parts.card + (krewerasComplement P).1.parts.card = n + 1 at hb
    have hPle : P.1.parts.card ≤ n := by simpa using P.1.card_parts_le_card
    have hKle : (krewerasComplement P).1.parts.card ≤ n := by
      simpa using (krewerasComplement P).1.card_parts_le_card
    change (n - P.1.parts.card) + (n - (krewerasComplement P).1.parts.card) = n - 1
    omega
  have hprod : τ * σ = finRotate n := by
    change finRotate n * σ⁻¹ * σ = finRotate n
    group
  let join (x : MinimalFactorization σ × MinimalFactorization τ) :
      MinimalFactorization (finRotate n) :=
    ⟨⟨x.1.1.1 ++ x.2.1.1, by
      simpa only [List.length_append, x.1.1.2, x.2.1.2] using hlen⟩, by
      constructor
      · intro ρ hρ
        rcases List.mem_append.mp hρ with hρ | hρ
        · exact x.1.2.1 ρ hρ
        · exact x.2.2.1 ρ hρ
      · simpa only [List.reverse_append, List.prod_append, x.1.2.2, x.2.2.2] using hprod⟩
  have hxlen (x : MinimalFactorization σ × MinimalFactorization τ) : x.1.1.1.length = K := by
    rw [x.1.1.2, hσparts, hK]
  have hprefix (x : MinimalFactorization σ × MinimalFactorization τ) :
      prefixPartition n K (join x) = P := by
    apply Subtype.ext
    rw [prefixPartition_eq_cyclePartition]
    change cyclePartition ((x.1.1.1 ++ x.2.1.1).take K).reverse.prod = P.1
    rw [← hxlen x, List.take_append_length, x.1.2.2, cyclePartition_increasingCyclePerm]
  let forward (x : MinimalFactorization σ × MinimalFactorization τ) :
      {f : MinimalFactorization (finRotate n) // prefixPartition n K f = P} :=
    ⟨join x, hprefix x⟩
  have hinj : Function.Injective forward := by
    intro x y hxy
    have hw := congrArg (fun z => z.1.1.1) hxy
    change x.1.1.1 ++ x.2.1.1 = y.1.1.1 ++ y.2.1.1 at hw
    have hx : x.1.1.1 = y.1.1.1 := by
      have h := congrArg (List.take K) hw
      have hx' : (x.1.1.1 ++ x.2.1.1).take K = x.1.1.1 := by
        rw [← hxlen x, List.take_append_length]
      have hy' : (y.1.1.1 ++ y.2.1.1).take K = y.1.1.1 := by
        rw [← hxlen y, List.take_append_length]
      rwa [hx', hy'] at h
    have hy : x.2.1.1 = y.2.1.1 := by
      have h := congrArg (List.drop K) hw
      have hx' : (x.1.1.1 ++ x.2.1.1).drop K = x.2.1.1 := by
        rw [← hxlen x, List.drop_append_length]
      have hy' : (y.1.1.1 ++ y.2.1.1).drop K = y.2.1.1 := by
        rw [← hxlen y, List.drop_append_length]
      rwa [hx', hy'] at h
    apply Prod.ext
    · apply Subtype.ext
      exact List.Vector.toList_injective hx
    · apply Subtype.ext
      exact List.Vector.toList_injective hy
  have hsurj : Function.Surjective forward := by
    intro z
    let p := z.1.1.1.take K
    let s := z.1.1.1.drop K
    have hpP : cyclePartition p.reverse.prod = P.1 := by
      have h := congrArg Subtype.val z.2
      rw [prefixPartition_eq_cyclePartition] at h
      exact h
    have hpσ : p.reverse.prod = σ := by
      calc
        p.reverse.prod = increasingCyclePerm (cyclePartition p.reverse.prod) :=
          (increasingCyclePerm_cyclePartition (isGeodesic_prefixProduct n K z.1)).symm
        _ = σ := by rw [hpP]
    have hsτ : s.reverse.prod = τ := by
      have hsprod : s.reverse.prod * p.reverse.prod = finRotate n := by
        rw [← List.prod_append, ← List.reverse_append, List.take_append_drop, z.1.2.2]
      rw [hpσ] at hsprod
      calc
        s.reverse.prod = (s.reverse.prod * σ) * σ⁻¹ := by group
        _ = finRotate n * σ⁻¹ := by rw [hsprod]
        _ = τ := rfl
    have hplen : p.length = n - (cyclePartition σ).parts.card := by
      calc
        p.length = n - (cyclePartition p.reverse.prod).parts.card :=
          (lengths_take_drop_minimalFactorization (K := K) z.1).1
        _ = n - P.1.parts.card := by rw [hpP]
        _ = n - (cyclePartition σ).parts.card := by rw [hσparts]; rfl
    have hslen : s.length = n - (cyclePartition τ).parts.card := by
      rw [← hsτ]
      exact (lengths_take_drop_minimalFactorization (K := K) z.1).2
    let g : MinimalFactorization σ :=
      ⟨⟨p, hplen⟩, (fun ρ hρ => z.1.2.1 ρ (List.mem_of_mem_take hρ)), hpσ⟩
    let t : MinimalFactorization τ :=
      ⟨⟨s, hslen⟩, (fun ρ hρ => z.1.2.1 ρ (List.mem_of_mem_drop hρ)), hsτ⟩
    refine ⟨(g, t), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply List.Vector.toList_injective
    exact List.take_append_drop K z.1.1.1
  have hequiv := Equiv.ofBijective forward ⟨hinj, hsurj⟩
  change Fintype.card {f : MinimalFactorization (finRotate n) // prefixPartition n K f = P} =
    Fintype.card (MinimalFactorization σ) * Fintype.card (MinimalFactorization τ)
  rw [← Fintype.card_prod]
  exact (Fintype.card_congr hequiv).symm

/-- A proper prefix of a minimal long-cycle word has the prescribed block count. -/
theorem blockCount_prefixPartition_of_lt {n K : ℕ} (hKn : K < n)
    (f : MinimalFactorization (finRotate n)) :
    blockCount (prefixPartition n K f) = n - K := by
  classical
  have hfull : f.1.1.length = n - 1 := by
    rw [f.1.2, card_parts_finRotate]
    split_ifs with hn
    · subst n
      rfl
    · rfl
  have ht : (f.1.1.take K).length = K := by
    rw [List.length_take, min_eq_left]
    rw [hfull]
    omega
  have hlen := (lengths_take_drop_minimalFactorization (K := K) f).1
  rw [ht] at hlen
  change (prefixPartition n K f).1.parts.card = n - K
  rw [prefixPartition_eq_cyclePartition]
  have hle : (cyclePartition (f.1.1.take K).reverse.prod).parts.card ≤ n := by
    simpa using (cyclePartition (f.1.1.take K).reverse.prod).card_parts_le_card
  omega

/-- A uniform finite pushforward has atoms given by the cardinality of the fibre.
The `[Fintype Y]` hypothesis is retained by the source-facing interface. -/
@[nolint unusedArguments]
theorem uniformMap_apply {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (hX : 0 < ∑ _ : X, (1 : ℝ≥0)) (y : Y) :
    (BGW.Probability.weightedFinitePMFNNReal (fun _ : X => 1) hX).map f y =
      (Fintype.card {x : X // f x = y} : ℝ≥0∞) / (Fintype.card X : ℝ≥0∞) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp only [BGW.Probability.weightedFinitePMFNNReal,
    BGW.Probability.weightedFinitePMF_apply, ENNReal.coe_one]
  have htotal : (∑ _ : X, (1 : ℝ≥0∞)) = (Fintype.card X : ℝ≥0∞) := by simp
  simp only [htotal]
  calc
    (∑ x : X, if y = f x then (1 : ℝ≥0∞) / (Fintype.card X : ℝ≥0∞) else 0) =
        (∑ x : X, if y = f x then (1 : ℝ≥0∞) else 0) /
          (Fintype.card X : ℝ≥0∞) := by
      simp only [div_eq_mul_inv]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ = (Fintype.card {x : X // f x = y} : ℝ≥0∞) /
          (Fintype.card X : ℝ≥0∞) := by
      simp only [Finset.sum_boole, ← Fintype.card_subtype, eq_comm]

end

end BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxPrefix
