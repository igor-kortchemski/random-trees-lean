/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.LongCycleFactorization
public import BGW.Laminations.Finite
import BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxPerm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import all BGW.Combinatorics.MinimalTranspositionFactorization

/-!
# Kreweras complement: law symmetry and uniform closeness

The Kreweras complement applied twice is the rotation of the cycle blocks, so it is injective and
preserves block weights; with the exact prefix law this gives the source's `lem:symmetry`. Each
vertex-augmented chord of the complement shares an endpoint with a chord of the partition, the
other two endpoints being consecutive labels, which gives uniform Hausdorff closeness. The private
proof import is used only for `cyclePartition_conj_parts`.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
open BGW BGW.Combinatorics BGW.Combinatorics.NonCrossingPartition
open scoped BigOperators ENNReal NNReal

namespace BGW.Laminations.LongCycleFactorization.AuxComplement

open BGW.Laminations BGW.Combinatorics.NonCrossing
open scoped BGW.Combinatorics.NonCrossing

noncomputable section

/-- The cyclic block successor is the increasing cycle permutation. -/
private theorem cyclicSuccessor_eq_increasingCyclePerm {n : ℕ} (P : NonCrossingPartition n)
    (i : Fin n) : cyclicSuccessor (P.1.part i) i = increasingCyclePerm P.1 i := by
  classical
  have h := LongCycleFactorizationAuxPerm.partition_product_ordered_step P.1 i
  set y := increasingCyclePerm P.1 i with hy
  change y ∈ P.1.part i ∧ ((i < y ∧ ∀ z ∈ P.1.part i, ¬(i < z ∧ z < y)) ∨
    ((∀ z ∈ P.1.part i, z ≤ i) ∧ ∀ z ∈ P.1.part i, y ≤ z)) at h
  obtain ⟨hyB, h | h⟩ := h
  · have hne : ((P.1.part i).filter fun j => i < j).Nonempty :=
      ⟨y, Finset.mem_filter.mpr ⟨hyB, h.1⟩⟩
    rw [cyclicSuccessor_of_exists_gt hne]
    apply le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hyB, h.1⟩))
    apply Finset.le_min'
    intro z hz
    obtain ⟨hzB, hiz⟩ := Finset.mem_filter.mp hz
    exact not_lt.mp fun hzy => h.2 z hzB ⟨hiz, hzy⟩
  · have hB : (P.1.part i).Nonempty := ⟨i, P.1.mem_part (Finset.mem_univ i)⟩
    have hne : ¬((P.1.part i).filter fun j => i < j).Nonempty := by
      rintro ⟨z, hz⟩
      obtain ⟨hzB, hiz⟩ := Finset.mem_filter.mp hz
      exact absurd (h.1 z hzB) (not_le.mpr hiz)
    rw [cyclicSuccessor_of_not_exists_gt hB hne]
    exact le_antisymm (Finset.min'_le _ _ hyB) (Finset.le_min' _ _ _ h.2)

/-- The Kreweras complement applied twice relabels the blocks by the inverse rotation. -/
private theorem parts_krewerasComplement_krewerasComplement {n : ℕ} (P : NonCrossingPartition n) :
    (krewerasComplement (krewerasComplement P)).1.parts =
      P.1.parts.map (Finset.mapEmbedding (finRotate n).symm.toEmbedding).toEmbedding := by
  classical
  rw [krewerasComplement_eq_cyclePartition, increasingCyclePerm_krewerasComplement,
    krewerasPerm_krewerasPerm]
  have h := cyclePartition_conj_parts (increasingCyclePerm P.1) (finRotate n).symm
  have hinv : ((finRotate n).symm)⁻¹ = finRotate n := rfl
  rw [hinv, cyclePartition_increasingCyclePerm] at h
  exact h

/-- The Kreweras complement is injective. -/
private theorem krewerasComplement_injective {n : ℕ} :
    Function.Injective (krewerasComplement (n := n)) := by
  intro P Q hPQ
  have h := congrArg (fun R => (krewerasComplement R).1.parts) hPQ
  simp only [parts_krewerasComplement_krewerasComplement] at h
  have hparts := Finset.map_injective _ h
  apply Subtype.ext
  exact Finpartition.ext hparts

/-- Block weights are invariant under applying the Kreweras complement twice. -/
private theorem blockWeight_krewerasComplement_krewerasComplement (w : ℕ → ℝ≥0) {n : ℕ}
    (P : NonCrossingPartition n) :
    blockWeight w (krewerasComplement (krewerasComplement P)) = blockWeight w P := by
  unfold blockWeight
  rw [parts_krewerasComplement_krewerasComplement, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro B _
  simp

/-- A prefix law that is a point mass. -/
private theorem prefixPartitionLaw_eq_pure {n K : ℕ}
    (h : Nonempty (MinimalFactorization (finRotate n))) (P₀ : NonCrossingPartition n)
    (hP : ∀ g, prefixPartition n K g = P₀) : prefixPartitionLaw n K h = PMF.pure P₀ := by
  have hfun : prefixPartition n K = fun _ => P₀ := funext hP
  rw [prefixPartitionLaw, hfun]
  exact PMF.map_const _ _

/-- The complement of a prefix partition is the cycle partition of the Kreweras permutation of
the prefix product. -/
private theorem krewerasComplement_prefixPartition (n K : ℕ)
    (g : MinimalFactorization (finRotate n)) :
    (krewerasComplement (prefixPartition n K g)).1 =
      cyclePartition (krewerasPerm (g.1.1.take K).reverse.prod) := by
  rw [krewerasComplement_eq_cyclePartition, prefixPartition_eq_cyclePartition,
    increasingCyclePerm_cyclePartition (isGeodesic_prefixProduct n K g)]

/-- The full prefix of a minimal factorization multiplies to the long cycle. -/
private theorem prefix_full {n : ℕ} (hn : 1 ≤ n) (g : MinimalFactorization (finRotate n)) :
    (g.1.1.take (n - 1)).reverse.prod = finRotate n := by
  have hcard : 1 ≤ (cyclePartition (finRotate n)).parts.card := by
    apply Finset.card_pos.mpr
    exact ⟨_, (cyclePartition (finRotate n)).part_mem.mpr
      (Finset.mem_univ (⟨0, hn⟩ : Fin n))⟩
  have hlen : g.1.1.length ≤ n - 1 := by
    rw [g.1.2]
    omega
  rw [List.take_of_length_le hlen]
  exact g.2.2

/-- [FerayKortchemski2018, `lem:symmetry`], all `K < n`. -/
theorem prefixPartitionLaw_map_krewerasComplement_aux {n K : ℕ} (hKn : K < n)
    (h : Nonempty (MinimalFactorization (finRotate n))) :
    (prefixPartitionLaw n K h).map krewerasComplement = prefixPartitionLaw n (n - K - 1) h := by
  classical
  obtain ⟨g₀⟩ := h
  have hinj := krewerasComplement_injective (n := n)
  rcases Nat.eq_zero_or_pos K with rfl | hK1
  · rw [prefixPartitionLaw_eq_pure ⟨g₀⟩ (prefixPartition n 0 g₀) (fun g => by
        apply Subtype.ext
        simp [prefixPartition_eq_cyclePartition]),
      prefixPartitionLaw_eq_pure ⟨g₀⟩ (prefixPartition n (n - 0 - 1) g₀) (fun g => by
        apply Subtype.ext
        rw [prefixPartition_eq_cyclePartition, prefixPartition_eq_cyclePartition,
          Nat.sub_zero, prefix_full (by omega), prefix_full (by omega)]),
      PMF.pure_map]
    congr 1
    apply Subtype.ext
    rw [krewerasComplement_prefixPartition, prefixPartition_eq_cyclePartition, Nat.sub_zero,
      prefix_full (by omega)]
    change cyclePartition ((1 : Equiv.Perm (Fin n))⁻¹ * finRotate n) = _
    rw [inv_one, one_mul]
  rcases (show K + 1 < n ∨ K + 1 = n by omega) with hK2 | hK2
  · ext Q
    obtain ⟨P, rfl⟩ := hinj.bijective_of_finite.2 Q
    rw [PMF.map_apply, tsum_eq_single P]
    swap
    · intro b hb
      split_ifs with hPb
      · exact absurd (hinj hPb).symm hb
      · rfl
    split_ifs with hc
    swap
    · exact absurd rfl hc
    rw [prefixPartitionLaw_apply hK1 hKn, prefixPartitionLaw_apply (by omega) (by omega),
      blockWeight_krewerasComplement_krewerasComplement]
    have hbc := blockCount_krewerasComplement (by omega : 1 ≤ n) P
    have hfac : n - (n - K - 1) - 1 = K := by omega
    rw [hfac]
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega) | (congr 1; ring)
  · have hK : K = n - 1 := by omega
    subst hK
    rw [prefixPartitionLaw_eq_pure ⟨g₀⟩ (prefixPartition n (n - 1) g₀) (fun g => by
        apply Subtype.ext
        rw [prefixPartition_eq_cyclePartition, prefixPartition_eq_cyclePartition,
          prefix_full (by omega), prefix_full (by omega)]),
      prefixPartitionLaw_eq_pure ⟨g₀⟩ (prefixPartition n (n - (n - 1) - 1) g₀) (fun g => by
        apply Subtype.ext
        rw [prefixPartition_eq_cyclePartition, prefixPartition_eq_cyclePartition,
          show n - (n - 1) - 1 = 0 by omega]
        simp),
      PMF.pure_map]
    congr 1
    apply Subtype.ext
    rw [krewerasComplement_prefixPartition, prefixPartition_eq_cyclePartition,
      prefix_full (by omega), show n - (n - 1) - 1 = 0 by omega]
    change cyclePartition ((finRotate n)⁻¹ * finRotate n) = _
    rw [inv_mul_cancel]
    simp

/-! ### Uniform closeness of the vertex-augmented compacts -/

/-- Boundary points are `2π`-Lipschitz in time. -/
theorem dist_boundaryPoint_le (s t : unitInterval) :
    dist (boundaryPoint s) (boundaryPoint t) ≤ 2 * Real.pi * |(s : ℝ) - t| := by
  rw [Subtype.dist_eq, dist_eq_norm]
  have hexp : (boundaryPoint s : ℂ) = (boundaryPoint t : ℂ) *
      Complex.exp (Complex.I * ((-2 * Real.pi * ((s : ℝ) - t) : ℝ) : ℂ)) := by
    simp only [boundaryPoint, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, ← mul_sub_one, norm_mul]
  have hnorm : ‖(boundaryPoint t : ℂ)‖ = 1 := by
    simp [boundaryPoint, Complex.norm_exp]
  rw [hnorm, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
  norm_num

/-- Consecutive labels give boundary points at distance at most `2π / n`. -/
private theorem dist_boundaryPoint_labelTime_finRotate {n : ℕ} (i : Fin n) :
    dist (boundaryPoint (labelTime i)) (boundaryPoint (labelTime (finRotate n i))) ≤
      2 * Real.pi / n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  by_cases hi : i = Fin.last m
  · subst hi
    have h1 : labelTime (Fin.last m) = 1 := by
      have hm0 : ((m : ℝ) + 1) ≠ 0 := by positivity
      apply Subtype.ext
      simp [labelTime, hm0]
    rw [h1, ← boundaryPoint_zero_eq_one, finRotate_last]
    refine (dist_boundaryPoint_le _ _).trans (le_of_eq ?_)
    simp [labelTime]
    rw [abs_of_pos (by positivity)]
    ring
  · have hval : ((finRotate (m + 1) i : Fin (m + 1)) : ℕ) = (i : ℕ) + 1 :=
      coe_finRotate_of_ne_last hi
    refine (dist_boundaryPoint_le _ _).trans (le_of_eq ?_)
    simp only [labelTime, hval]
    push_cast
    have hm' : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [show ((i : ℝ) + 1) / ((m : ℝ) + 1) - ((i : ℝ) + 1 + 1) / ((m : ℝ) + 1) =
      -(1 / ((m : ℝ) + 1)) by field_simp; ring, abs_neg, abs_of_pos (by positivity)]
    ring

/-- Moving one endpoint of a chord moves its points by at most the endpoint distance. -/
private theorem exists_mem_chord_dist_le {s₁ s₂ t : unitInterval} {x : ClosedDisk}
    (hx : x ∈ chord s₁ t) :
    ∃ y ∈ chord s₂ t, dist x y ≤ dist (boundaryPoint s₁) (boundaryPoint s₂) := by
  obtain ⟨a, b, ha, hb, hab, hxab⟩ := hx
  let y' : ℂ := a • (boundaryPoint s₂ : ℂ) + b • (boundaryPoint t : ℂ)
  have hy'seg : y' ∈ segment ℝ (boundaryPoint s₂ : ℂ) (boundaryPoint t : ℂ) :=
    ⟨a, b, ha, hb, hab, rfl⟩
  have hy'ball : y' ∈ Metric.closedBall (0 : ℂ) 1 :=
    (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint s₂).2 (boundaryPoint t).2
      hy'seg
  refine ⟨⟨y', hy'ball⟩, hy'seg, ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← hxab]
  have hsub : a • (boundaryPoint s₁ : ℂ) + b • (boundaryPoint t : ℂ) - y' =
      a • ((boundaryPoint s₁ : ℂ) - (boundaryPoint s₂ : ℂ)) := by
    simp only [y', smul_sub]
    abel
  rw [hsub, norm_smul, Real.norm_of_nonneg ha]
  have hab' : a ≤ 1 := by linarith
  exact mul_le_of_le_one_left (norm_nonneg _) hab'

/-- Chords are unoriented. -/
theorem chord_comm (s t : unitInterval) : chord s t = chord t s := by
  ext z
  change (z : ℂ) ∈ segment ℝ _ _ ↔ (z : ℂ) ∈ segment ℝ _ _
  rw [segment_symm]

/-- If each chord of `R` shares an endpoint with a chord of `T`, the other endpoints being
`r`-close, then every point of the compact of `R` is `r`-close to the compact of `T`. -/
private theorem exists_close_of_match {n : ℕ} (R T : NonCrossingPartition n) {r : ℝ}
    (hr : 0 ≤ r)
    (hmatch : ∀ k : Fin n, ∃ m : Fin n,
      (cyclicSuccessor (R.1.part k) k = m ∧
        dist (boundaryPoint (labelTime k))
          (boundaryPoint (labelTime (cyclicSuccessor (T.1.part m) m))) ≤ r) ∨
      (cyclicSuccessor (T.1.part m) m = k ∧
        dist (boundaryPoint (labelTime (cyclicSuccessor (R.1.part k) k)))
          (boundaryPoint (labelTime m)) ≤ r)) :
    ∀ x ∈ (finiteCompacts R : Set ClosedDisk), ∃ y ∈ (finiteCompacts T : Set ClosedDisk),
      dist x y ≤ r := by
  intro x hx
  rw [coe_finiteCompacts] at hx
  rw [coe_finiteCompacts]
  rcases hx with hx | hx
  · exact ⟨x, Or.inl hx, by rw [dist_self]; exact hr⟩
  obtain ⟨p, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨⟨k, rfl⟩, hx⟩ := Set.mem_iUnion.mp hx
  change x ∈ chord (labelTime k) (labelTime (cyclicSuccessor (R.1.part k) k)) at hx
  obtain ⟨m, ⟨hkm, hd⟩ | ⟨hmk, hd⟩⟩ := hmatch k
  · rw [hkm] at hx
    obtain ⟨y, hy, hxy⟩ := exists_mem_chord_dist_le
      (s₂ := labelTime (cyclicSuccessor (T.1.part m) m)) hx
    refine ⟨y, Or.inr (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨⟨m, rfl⟩, ?_⟩⟩),
      hxy.trans hd⟩
    change y ∈ chord (labelTime m) (labelTime (cyclicSuccessor (T.1.part m) m))
    rw [chord_comm]
    exact hy
  · rw [chord_comm] at hx
    obtain ⟨y, hy, hxy⟩ := exists_mem_chord_dist_le (s₂ := labelTime m) hx
    refine ⟨y, Or.inr (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨⟨m, rfl⟩, ?_⟩⟩),
      hxy.trans hd⟩
    change y ∈ chord (labelTime m) (labelTime (cyclicSuccessor (T.1.part m) m))
    rw [hmk]
    exact hy

/-- The block successor in the Kreweras complement. -/
private theorem cyclicSuccessor_krewerasComplement {n : ℕ} (P : NonCrossingPartition n)
    (i : Fin n) :
    cyclicSuccessor ((krewerasComplement P).1.part i) i =
      (increasingCyclePerm P.1).symm (finRotate n i) := by
  rw [cyclicSuccessor_eq_increasingCyclePerm, increasingCyclePerm_krewerasComplement]
  rfl

/-- Vertex-augmented compacts of a partition and of its Kreweras complement are within `2π / n`.
-/
theorem dist_finiteCompacts_krewerasComplement_le_aux {n : ℕ} (P : NonCrossingPartition n) :
    dist (finiteCompacts P) (finiteCompacts (krewerasComplement P)) ≤ 2 * Real.pi / n := by
  have hr : 0 ≤ 2 * Real.pi / n := by positivity
  set σ := increasingCyclePerm P.1 with hσ
  have hP (a : Fin n) : cyclicSuccessor (P.1.part a) a = σ a :=
    cyclicSuccessor_eq_increasingCyclePerm P a
  have hK (i : Fin n) : cyclicSuccessor ((krewerasComplement P).1.part i) i =
      σ.symm (finRotate n i) := cyclicSuccessor_krewerasComplement P i
  rw [NonemptyCompacts.dist_eq]
  apply Metric.hausdorffDist_le_of_mem_dist hr
  · apply exists_close_of_match P (krewerasComplement P) hr
    intro a
    refine ⟨(finRotate n).symm (σ a), Or.inr ⟨?_, ?_⟩⟩
    · rw [hK, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    · rw [hP, dist_comm]
      have h := dist_boundaryPoint_labelTime_finRotate ((finRotate n).symm (σ a))
      rwa [Equiv.apply_symm_apply] at h
  · apply exists_close_of_match (krewerasComplement P) P hr
    intro i
    refine ⟨σ.symm (finRotate n i), Or.inl ⟨hK i, ?_⟩⟩
    rw [hP, Equiv.apply_symm_apply]
    exact dist_boundaryPoint_labelTime_finRotate i

end

end BGW.Laminations.LongCycleFactorization.AuxComplement
