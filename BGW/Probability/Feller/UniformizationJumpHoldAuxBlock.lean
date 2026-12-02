/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.UniformizationJumpHoldAuxLatent

/-!
# A block of rejected ticks followed by an accepted tick

The block law allows an arbitrary measurable weight of the marked history before the block.
-/

open MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal Classical

namespace BGW.Probability.Feller.UniformizationJumpHoldAux

open BGW.Probability.JumpHold (lastStateKernel)

private abbrev MarkedPrefix (i : ℕ) := Finset.Iic i → Bool × ℝ

private def prefixState {i : ℕ} (u : MarkedPrefix i) : ℝ := (u ⟨i, by simp⟩).2

private theorem measurable_prefixState (i : ℕ) : Measurable (prefixState (i := i)) :=
  measurable_snd.comp (measurable_pi_apply _)

private theorem lintegral_markedStep (J : Kernel ℝ ℝ) (C : ℝ≥0∞) (x : ℝ)
    [IsMarkovKernel (markedKernel J C)] (i : ℕ)
    (f : MarkedPrefix i → (Bool × ℝ) → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) :
    ∫⁻ z, f (frestrictLe i z) (z (i + 1)) ∂markedChainLaw J C x =
      ∫⁻ z, ∫⁻ a, f (frestrictLe i z) a ∂markedKernel J C (z i).2
        ∂markedChainLaw J C x := by
  let κ := lastStateKernel (markedStateKernel J C)
  let : ∀ n, IsMarkovKernel (κ n) := fun n => by dsimp [κ, lastStateKernel]; infer_instance
  let Q := markedChainLaw J C x
  let _ : IsProbabilityMeasure Q := by unfold Q markedChainLaw; infer_instance
  have hm : Measurable (fun z : ℕ → Bool × ℝ => (frestrictLe i z, z (i + 1))) :=
    (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
  have hQ : Q.map (fun z => (frestrictLe i z, z (i + 1))) =
      Q.map (frestrictLe i) ⊗ₘ κ i :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  have hl : Measurable (fun u => ∫⁻ a, f u a ∂κ i u) :=
    hf.lintegral_kernel_prod_right' (κ := κ i)
  change (∫⁻ z, (Function.uncurry f) (frestrictLe i z, z (i + 1)) ∂Q) = _
  rw [← lintegral_map hf hm, hQ, Measure.lintegral_compProd hf]
  change (∫⁻ u, (∫⁻ a, f u a ∂κ i u) ∂Q.map (frestrictLe i)) = _
  rw [lintegral_map hl (measurable_frestrictLe _)]
  rfl

private theorem lintegral_markedKernel (J : Kernel ℝ ℝ) (C : ℝ≥0∞) (y : ℝ)
    (g : Bool × ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ a, g a ∂markedKernel J C y = C⁻¹ * (∫⁻ r, g (true, r) ∂J y) +
      (1 - C⁻¹ * J y univ) * g (false, y) := by
  change (∫⁻ a, g a ∂((C⁻¹ • J y).map (fun r => (true, r)) +
    ((1 - C⁻¹ * J y univ) • Measure.dirac y).map (fun r => (false, r)))) = _
  have ht : Measurable (fun r : ℝ => (true, r)) := measurable_const.prodMk measurable_id
  have hf : Measurable (fun r : ℝ => (false, r)) := measurable_const.prodMk measurable_id
  rw [lintegral_add_measure, lintegral_map hg ht, lintegral_map hg hf]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private def paddingRun {i j : ℕ} (hij : i ≤ j) (u : MarkedPrefix j) : Prop :=
  ∀ l : Finset.Ioc i j, u ⟨l, by simp [(Finset.mem_Ioc.mp l.2).2]⟩ =
    (false, (u ⟨i, by simp [hij]⟩).2)

private theorem measurableSet_paddingRun {i j : ℕ} (hij : i ≤ j) :
    MeasurableSet {u : MarkedPrefix j | paddingRun hij u} := by
  simp only [paddingRun, Set.ofPred_forall]
  refine MeasurableSet.iInter fun l => measurableSet_eq_fun (measurable_pi_apply _) ?_
  exact measurable_const.prodMk (measurable_snd.comp (measurable_pi_apply _))

private theorem paddingRun_state {i j : ℕ} (hij : i ≤ j) {z : ℕ → Bool × ℝ}
    (hu : paddingRun hij (frestrictLe j z)) : (z j).2 = (z i).2 := by
  rcases hij.eq_or_lt with h | h
  · subst j
    rfl
  · have he := hu ⟨j, Finset.mem_Ioc.mpr ⟨h, le_rfl⟩⟩
    have hs := congrArg Prod.snd he
    exact hs

private theorem paddingRun_succ {i j : ℕ} (hij : i ≤ j) (z : ℕ → Bool × ℝ) :
    paddingRun (hij.trans j.le_succ) (frestrictLe (j + 1) z) ↔
      paddingRun hij (frestrictLe j z) ∧ z (j + 1) = (false, (z i).2) := by
  constructor
  · intro h
    exact ⟨fun l => h ⟨l, Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp l.2).1,
      (Finset.mem_Ioc.mp l.2).2.trans j.le_succ⟩⟩,
      h ⟨j + 1, Finset.mem_Ioc.mpr ⟨Nat.lt_succ_of_le hij, le_rfl⟩⟩⟩
  · rintro ⟨h, hlast⟩ l
    have hl := Finset.mem_Ioc.mp l.2
    change z l = (false, (z i).2)
    by_cases hle : (l : ℕ) ≤ j
    · exact h ⟨l, Finset.mem_Ioc.mpr ⟨hl.1, hle⟩⟩
    · rwa [show (l : ℕ) = j + 1 by omega]

private theorem lintegral_paddingRun (J : Kernel ℝ ℝ) (C : ℝ≥0∞) (x : ℝ)
    [IsMarkovKernel (markedKernel J C)] (i k : ℕ) (f : MarkedPrefix i → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ z, (if paddingRun (Nat.le_add_right i k) (frestrictLe (i + k) z)
      then f (frestrictLe i z) else 0) ∂markedChainLaw J C x =
    ∫⁻ z, f (frestrictLe i z) * (1 - C⁻¹ * J (z i).2 univ) ^ k ∂markedChainLaw J C x := by
  classical
  let q (y : ℝ) := 1 - C⁻¹ * J y univ
  have hq : Measurable q := measurable_const.sub
    (measurable_const.mul (Kernel.measurable_coe J MeasurableSet.univ))
  induction k generalizing f with
  | zero => simp [paddingRun]
  | succ k ih =>
    let j := i + k
    have hij : i ≤ j := Nat.le_add_right i k
    let e := frestrictLe₂ (π := fun _ : ℕ => Bool × ℝ) hij
    let g (u : MarkedPrefix j) (a : Bool × ℝ) :=
      if paddingRun hij u ∧ a = (false, prefixState (e u)) then f (e u) else 0
    have he : Measurable e := measurable_frestrictLe₂ hij
    have hg : Measurable (Function.uncurry g) := by
      exact Measurable.ite (((measurableSet_paddingRun hij).preimage measurable_fst).inter
        (measurableSet_eq_fun measurable_snd (measurable_const.prodMk
          ((measurable_prefixState _).comp (he.comp measurable_fst)))))
        (hf.comp (he.comp measurable_fst)) measurable_const
    calc
      _ = ∫⁻ z, g (frestrictLe j z) (z (j + 1)) ∂markedChainLaw J C x := by
        apply lintegral_congr
        intro z
        change (if paddingRun (hij.trans j.le_succ) (frestrictLe (j + 1) z)
          then f (frestrictLe i z) else 0) = if paddingRun hij (frestrictLe j z) ∧
            z (j + 1) = (false, (z i).2) then f (frestrictLe i z) else 0
        let h := paddingRun_succ hij z
        by_cases hp : paddingRun hij (frestrictLe j z) ∧ z (j + 1) = (false, (z i).2)
        · rw [ite_eq_left (h.mpr hp), ite_eq_left hp]
        · rw [ite_eq_right (mt h.mp hp), ite_eq_right hp]
      _ = ∫⁻ z, ∫⁻ a, g (frestrictLe j z) a ∂markedKernel J C (z j).2
          ∂markedChainLaw J C x := lintegral_markedStep J C x j g hg
      _ = ∫⁻ z, (if paddingRun hij (frestrictLe j z) then
          f (frestrictLe i z) * q (z i).2 else 0) ∂markedChainLaw J C x := by
        apply lintegral_congr
        intro z
        have hm : Measurable (g (frestrictLe j z)) := hg.comp measurable_prodMk_left
        rw [lintegral_markedKernel J C _ _ hm]
        by_cases h : paddingRun hij (frestrictLe j z)
        · have hz : (z j).2 = (z i).2 := paddingRun_state hij h
          simp [g, e, h, hz, prefixState, q, mul_comm]
          rfl
        · simp [g, h]
      _ = ∫⁻ z, (f (frestrictLe i z) * q (z i).2) * q (z i).2 ^ k
          ∂markedChainLaw J C x :=
        ih (fun u => f u * q (prefixState u)) (hf.mul (hq.comp (measurable_prefixState _)))
      _ = _ := by
        apply lintegral_congr
        intro z
        exact (mul_assoc _ _ _).trans (by rw [pow_succ'])

private theorem lintegral_acceptedBlock (J : Kernel ℝ ℝ) (C : ℝ≥0∞) (x : ℝ)
    [IsMarkovKernel (markedKernel J C)] (i k : ℕ) (f : MarkedPrefix i → ℝ≥0∞)
    (hf : Measurable f) (B : Set ℝ) (hB : MeasurableSet B) :
    ∫⁻ z, (if paddingRun (Nat.le_add_right i k) (frestrictLe (i + k) z) ∧
      (z (i + k + 1)).1 = true ∧ (z (i + k + 1)).2 ∈ B
      then f (frestrictLe i z) else 0) ∂markedChainLaw J C x =
    ∫⁻ z, f (frestrictLe i z) * ((1 - C⁻¹ * J (z i).2 univ) ^ k *
      (C⁻¹ * J (z i).2 B)) ∂markedChainLaw J C x := by
  classical
  let j := i + k
  have hij : i ≤ j := Nat.le_add_right i k
  let e := frestrictLe₂ (π := fun _ : ℕ => Bool × ℝ) hij
  let g (u : MarkedPrefix j) (a : Bool × ℝ) :=
    if paddingRun hij u ∧ a.1 = true ∧ a.2 ∈ B then f (e u) else 0
  have he : Measurable e := measurable_frestrictLe₂ hij
  have hg : Measurable (Function.uncurry g) := by
    exact Measurable.ite (((measurableSet_paddingRun hij).preimage measurable_fst).inter
      (((measurableSet_singleton true).preimage (measurable_fst.comp measurable_snd)).inter
        (hB.preimage (measurable_snd.comp measurable_snd))))
      (hf.comp (he.comp measurable_fst)) measurable_const
  change ∫⁻ z, g (frestrictLe j z) (z (j + 1)) ∂markedChainLaw J C x = _
  rw [lintegral_markedStep J C x j g hg]
  calc
    _ = ∫⁻ z, (if paddingRun hij (frestrictLe j z) then
        f (frestrictLe i z) * (C⁻¹ * J (z i).2 B) else 0) ∂markedChainLaw J C x := by
      apply lintegral_congr
      intro z
      have hm : Measurable (g (frestrictLe j z)) := hg.comp measurable_prodMk_left
      rw [lintegral_markedKernel J C _ _ hm]
      by_cases h : paddingRun hij (frestrictLe j z)
      · have hz : (z j).2 = (z i).2 := paddingRun_state hij h
        have hfun : (fun r => g (frestrictLe j z) (true, r)) =
            B.indicator (fun _ => f (frestrictLe i z)) := by
          funext r
          simp [g, e, h, Set.indicator]
          rfl
        rw [hfun, lintegral_indicator hB, setLIntegral_const]
        simp [g, h, hz, mul_comm, mul_left_comm]
      · simp [g, h]
    _ = ∫⁻ z, (f (frestrictLe i z) * (C⁻¹ * J (z i).2 B)) *
        (1 - C⁻¹ * J (z i).2 univ) ^ k ∂markedChainLaw J C x :=
      lintegral_paddingRun J C x i k (fun u => f u * (C⁻¹ * J (prefixState u) B))
        (hf.mul (measurable_const.mul ((Kernel.measurable_coe J hB).comp
          (measurable_prefixState _))))
    _ = _ := by
      apply lintegral_congr
      intro z
      simp [mul_assoc, mul_comm, mul_left_comm]

end BGW.Probability.Feller.UniformizationJumpHoldAux
