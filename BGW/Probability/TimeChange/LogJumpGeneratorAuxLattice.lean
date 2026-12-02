/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TimeChange.LogJumpGeneratorAuxStopped
import BGW.Probability.CompetingClocksAuxLaw
import all BGW.Probability.TimeChange.AbsorbedConvergence
import all BGW.Probability.TimeChange.LampertiAssemblyAuxConstructor
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Logarithmic trajectory law of the stopped lattice chain

The first low state visible in a finite history determines the stopped history. The resulting
history/next-state pair law identifies the whole stopped logarithmic trajectory with the canonical
chain of the normalized stopped kernel. No finite-hitting hypothesis is required.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace BGW.Probability.TimeChange

open Preorder Lamperti

private theorem lattice_map_compProd_with_base {H I R X : Type*}
    [MeasurableSpace H] [MeasurableSpace I] [MeasurableSpace R] [MeasurableSpace X]
    (ν : Measure H) [SFinite ν] (κ : Kernel H R) [IsSFiniteKernel κ]
    (Q : Kernel I X) [IsSFiniteKernel Q] (f : H → I) (g : H → R → X)
    (hf : Measurable f) (hg : Measurable (fun z : H × R => g z.1 z.2))
    (hFG : ∀ s, MeasurableSet s → ∀ᵐ h ∂ν,
      (κ h).map (fun r => (f h, g h r)) s = Q (f h) (Prod.mk (f h) ⁻¹' s)) :
    (ν ⊗ₘ κ).map (fun z => (f z.1, g z.1 z.2)) = (ν.map f) ⊗ₘ Q := by
  let T : H × R → I × X := fun z => (f z.1, g z.1 z.2)
  have hT : Measurable T := hf.comp measurable_fst |>.prodMk hg
  ext s hs
  rw [Measure.map_apply hT hs, Measure.compProd_apply (hT hs), Measure.compProd_apply hs]
  rw [lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := Q) hs) hf]
  apply lintegral_congr_ae
  filter_upwards [hFG s hs] with h hh
  calc
    κ h (Prod.mk h ⁻¹' (T ⁻¹' s)) = (κ h).map (fun r => T (h, r)) s :=
      (Measure.map_apply (hT.comp measurable_prodMk_left) hs).symm
    _ = _ := hh

private noncomputable def latticeLog (M n k : ℕ) : ℝ := logState M n k

private theorem measurable_latticeLog (M n : ℕ) : Measurable (latticeLog M n) :=
  Real.measurable_log.comp (measurable_of_countable _)

private noncomputable def latticeInv (n : ℕ) (x : ℝ) : ℕ := ⌊(n : ℝ) * Real.exp x⌋₊

private theorem measurable_latticeInv (n : ℕ) : Measurable (latticeInv n) :=
  Nat.measurable_floor.comp (measurable_const.mul Real.measurable_exp)

private noncomputable def stoppedLatticeNatKernel (P : Kernel ℕ ℕ) (M : ℕ) : Kernel ℕ ℕ :=
  Kernel.piecewise (MeasurableSet.of_discrete (s := {i : ℕ | i ≤ M}))
    (Kernel.deterministic id measurable_id) P

private noncomputable def stoppedLatticeKernel (P : Kernel ℕ ℕ) (M n : ℕ) : Kernel ℝ ℝ :=
  ((stoppedLatticeNatKernel P M).comap (latticeInv n) (measurable_latticeInv n)).map
    (latticeLog M n)

private theorem stoppedLatticeNatKernel_absorbed {P : Kernel ℕ ℕ}
    {M k : ℕ} (hk : k ≤ M) : stoppedLatticeNatKernel P M k = Measure.dirac k := by
  simp [stoppedLatticeNatKernel, Kernel.piecewise_apply, hk,
    Kernel.deterministic_apply]

private theorem stoppedLatticeNatKernel_live {P : Kernel ℕ ℕ}
    {M k : ℕ} (hk : ¬k ≤ M) : stoppedLatticeNatKernel P M k = P k := by
  simp [stoppedLatticeNatKernel, Kernel.piecewise_apply, hk]

private theorem stoppedLatticeKernel_apply_of_pos (P : Kernel ℕ ℕ)
    {M n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k) :
    stoppedLatticeKernel P M n (latticeLog M n k) =
      (stoppedLatticeNatKernel P M k).map (latticeLog M n) := by
  change (((stoppedLatticeNatKernel P M).comap (latticeInv n)
    (measurable_latticeInv n)).map (latticeLog M n)) (latticeLog M n k) = _
  rw [Kernel.map_apply _ (measurable_latticeLog M n), Kernel.comap_apply]
  rw [latticeInv, latticeLog, exp_logState M hn]
  have hne : ¬(M = 0 ∧ k = 0) := by omega
  rw [ite_eq_right hne, max_eq_right (by exact_mod_cast hk)]
  simp

private theorem stoppedLatticeKernel_apply_absorbed (P : Kernel ℕ ℕ)
    {M n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ M) :
    stoppedLatticeKernel P M n (latticeLog M n k) = Measure.dirac (latticeLog M n k) := by
  change (((stoppedLatticeNatKernel P M).comap (latticeInv n)
    (measurable_latticeInv n)).map (latticeLog M n)) (latticeLog M n k) = _
  rw [Kernel.map_apply _ (measurable_latticeLog M n), Kernel.comap_apply]
  rw [latticeInv, latticeLog, exp_logState M hn]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hfloor : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    rw [hfloor, stoppedLatticeNatKernel_absorbed le_rfl,
      Measure.map_dirac' (measurable_latticeLog 0 n)]
    rfl
  · by_cases hk0 : k = 0
    · subst k
      have hM0 : M ≠ 0 := fun hM => h ⟨hM, rfl⟩
      have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
      simp only [Nat.cast_zero]
      rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1), Nat.floor_one,
        stoppedLatticeNatKernel_absorbed hM, Measure.map_dirac' (measurable_latticeLog M n)]
      simp [latticeLog, logState, hM0]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      rw [max_eq_right (by exact_mod_cast hkpos)]
      simp only [Nat.floor_natCast]
      rw [stoppedLatticeNatKernel_absorbed hk,
        Measure.map_dirac' (measurable_latticeLog M n)]
      rfl

private noncomputable def latticeHistoryKernel {X : Type*} [MeasurableSpace X]
    (Q : Kernel X X) (n : ℕ) : Kernel (Π _i : Finset.Iic n, X) X :=
  Q.comap (fun u : Π _i : Finset.Iic n, X => u ⟨n, by simp⟩)
    (measurable_pi_apply _)

private instance stoppedLatticeKernel_isMarkov (P : Kernel ℕ ℕ)
    [IsMarkovKernel P] (M n : ℕ) : IsMarkovKernel (stoppedLatticeKernel P M n) := by
  let _ : IsMarkovKernel (stoppedLatticeNatKernel P M) := by
    unfold stoppedLatticeNatKernel
    infer_instance
  unfold stoppedLatticeKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_latticeLog M n)

private instance latticeHistoryKernel_isMarkov {X : Type*} [MeasurableSpace X]
    (Q : Kernel X X) [IsMarkovKernel Q] (n : ℕ) :
    IsMarkovKernel (latticeHistoryKernel Q n) := by
  unfold latticeHistoryKernel
  infer_instance

private noncomputable def stoppedLatticeTrajLaw (P : Kernel ℕ ℕ)
    [IsMarkovKernel P] (M n j : ℕ) : Measure (ℕ → ℝ) :=
  Kernel.trajMeasure (Measure.dirac (latticeLog M n j))
    (latticeHistoryKernel (stoppedLatticeKernel P M n))

private abbrev LatticePrefixLowAt {n : ℕ} (M : ℕ) (u : Π _i : Finset.Iic n, ℕ)
    (i : Finset.Iic n) (k : ℕ) : Prop :=
  ∃ hk : k ≤ i.val,
    u ⟨k, Finset.mem_Iic.mpr (hk.trans (Finset.mem_Iic.mp i.property))⟩ ≤ M

private abbrev HasLatticePrefixLow {n : ℕ} (M : ℕ) (u : Π _i : Finset.Iic n, ℕ)
    (i : Finset.Iic n) : Prop := ∃ k : ℕ, LatticePrefixLowAt M u i k

private noncomputable def latticePrefixValue {n : ℕ} (M : ℕ)
    (u : Π _i : Finset.Iic n, ℕ) (i : Finset.Iic n) : ℕ := by
  classical
  exact if h : HasLatticePrefixLow M u i then
    u ⟨Nat.find h, Finset.mem_Iic.mpr
      ((Nat.find_spec h).1.trans (Finset.mem_Iic.mp i.property))⟩ else u i

private noncomputable def latticePrefixNext {n : ℕ} (M : ℕ)
    (u : Π _i : Finset.Iic n, ℕ) (y : ℕ) : ℕ := by
  classical
  exact if HasLatticePrefixLow M u ⟨n, by simp⟩ then
    latticePrefixValue M u ⟨n, by simp⟩ else y

private noncomputable def latticePrefixHistory {n : ℕ} (M : ℕ)
    (u : Π _i : Finset.Iic n, ℕ) : Π _i : Finset.Iic n, ℕ :=
  latticePrefixValue M u

private theorem latticeHit_le_of_mem {M k : ℕ} {x : ℕ → ℕ} (h : x k ≤ M) :
    hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic M) 0 x ≤ (k : WithTop ℕ) :=
  hittingAfter_le_of_mem (u := fun k (w : ℕ → ℕ) => w k) (s := Iic M)
    (n := 0) (ω := x) (i := k) (Nat.zero_le k) h

private theorem latticePrefixLow_iff_hit {n : ℕ} (M : ℕ) (x : ℕ → ℕ)
    (i : Finset.Iic n) :
    HasLatticePrefixLow M (Preorder.frestrictLe n x) i ↔
      hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic M) 0 x ≤ (i.val : WithTop ℕ) := by
  constructor
  · rintro ⟨k, hk, hlow⟩
    exact (latticeHit_le_of_mem (k := k) hlow).trans (WithTop.coe_le_coe.mpr hk)
  · intro hhit
    obtain ⟨k, ⟨hk0, hki⟩, hlow⟩ :=
      (hittingAfter_le_iff (u := fun k (w : ℕ → ℕ) => w k) (s := Iic M)
        (n := 0) (ω := x) (i := i.val)).mp hhit
    exact ⟨k, hki, hlow⟩

private theorem latticeHit_eq_find {M i : ℕ} {x : ℕ → ℕ}
    (h : ∃ k : ℕ, k ≤ i ∧ x k ≤ M) :
    hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic M) 0 x = (Nat.find h : WithTop ℕ) := by
  let τ := hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic M) 0 x
  change τ = _
  have hτk : τ ≤ (Nat.find h : WithTop ℕ) :=
    latticeHit_le_of_mem (k := Nat.find h) (Nat.find_spec h).2
  have hne : τ ≠ ⊤ := by
    intro htop
    rw [htop] at hτk
    simp at hτk
  have hτi : τ ≤ (i : WithTop ℕ) := hτk.trans
    (WithTop.coe_le_coe.mpr (Nat.find_spec h).1)
  have hlow : x τ.untopA ≤ M := hittingAfter_mem_set_of_ne_top hne
  lift τ to ℕ using hne with k
  change x k ≤ M at hlow
  have hki : k ≤ i := WithTop.coe_le_coe.mp hτi
  have hfind : Nat.find h ≤ k := Nat.find_min' h ⟨hki, hlow⟩
  apply le_antisymm hτk
  exact WithTop.coe_le_coe.mpr hfind

private theorem latticeStopped_eq_absorbed {M k : ℕ} {x : ℕ → ℕ}
    (h : hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic M) 0 x ≤ (k : WithTop ℕ)) :
    stoppedState M k x = x (hittingAfter (fun k (w : ℕ → ℕ) => w k)
      (Iic M) 0 x).untopA :=
  stoppedProcess_eq_of_ge h

private theorem latticeStopped_eq_live {M k : ℕ} {x : ℕ → ℕ}
    (h : (k : WithTop ℕ) ≤ hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic M) 0 x) :
    stoppedState M k x = x k :=
  stoppedProcess_eq_of_le h

private theorem latticePrefixValue_eq {n : ℕ} (M : ℕ) (x : ℕ → ℕ)
    (i : Finset.Iic n) :
    latticePrefixValue M (Preorder.frestrictLe n x) i = stoppedState M i.val x := by
  classical
  by_cases h : HasLatticePrefixLow M (Preorder.frestrictLe n x) i
  · have hex : ∃ k : ℕ, k ≤ i.val ∧ x k ≤ M := by
      obtain ⟨k, hk, hlow⟩ := h
      exact ⟨k, hk, hlow⟩
    have hhit := latticeHit_eq_find (M := M) hex
    have hle : hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic M) 0 x ≤
        (i.val : WithTop ℕ) := (latticePrefixLow_iff_hit M x i).mp h
    simp only [latticePrefixValue, h, dite_true]
    change x (Nat.find h) = _
    have hfind : Nat.find h = Nat.find hex := Nat.find_congr' (by
      intro k
      constructor
      · rintro ⟨hk, hlow⟩
        exact ⟨hk, hlow⟩
      · rintro ⟨hk, hlow⟩
        exact ⟨hk, hlow⟩)
    rw [hfind]
    rw [latticeStopped_eq_absorbed hle, hhit]
    rfl
  · have hgt : (i.val : WithTop ℕ) <
        hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic M) 0 x := by
      exact lt_of_not_ge (fun hle => h ((latticePrefixLow_iff_hit M x i).mpr hle))
    simp only [latticePrefixValue, h, dite_false]
    rw [latticeStopped_eq_live hgt.le]
    rfl

private theorem latticePrefixNext_eq {n : ℕ} (M : ℕ) (x : ℕ → ℕ) :
    latticePrefixNext M (Preorder.frestrictLe n x) (x (n + 1)) =
      stoppedState M (n + 1) x := by
  classical
  by_cases h : HasLatticePrefixLow M (Preorder.frestrictLe n x) ⟨n, by simp⟩
  · have hcopy := h
    obtain ⟨k, hk, hlow⟩ := hcopy
    have hle : hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic M) 0 x ≤
        (n : WithTop ℕ) := (latticeHit_le_of_mem (k := k) hlow).trans
      (WithTop.coe_le_coe.mpr hk)
    rw [latticePrefixNext, ite_eq_left h, latticePrefixValue_eq]
    rw [latticeStopped_eq_absorbed hle,
      latticeStopped_eq_absorbed (hle.trans (WithTop.coe_le_coe.mpr (Nat.le_succ n)))]
  · have hno : ∀ k ≤ n, ¬x k ≤ M := by
      intro k hk hlow
      exact h ⟨k, hk, hlow⟩
    rw [latticePrefixNext, ite_eq_right h]
    by_cases hnext : x (n + 1) ≤ M
    · have hle : hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic M) 0 x ≤
          ((n + 1 : ℕ) : WithTop ℕ) :=
        latticeHit_le_of_mem (k := n + 1) hnext
      have heq : hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic M) 0 x =
          ((n + 1 : ℕ) : WithTop ℕ) := by
        apply le_antisymm hle
        cases hh : hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic M) 0 x with
        | top => exact le_top
        | coe k =>
          have hki : k ≤ n + 1 := WithTop.coe_le_coe.mp (hh ▸ hle)
          have hkm : x k ≤ M := by
            have hne : hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic M) 0 x ≠ ⊤ := by
              simp [hh]
            have hlow := hittingAfter_mem_set_of_ne_top hne
            rw [hh] at hlow
            exact hlow
          have hnk : ¬k ≤ n := fun hk => hno k hk hkm
          have : k = n + 1 := by omega
          simp [this]
      rw [latticeStopped_eq_absorbed hle, heq]
      rfl
    · have hnoNext : ∀ k ≤ n + 1, ¬x k ≤ M := by
        intro k hk hlow
        by_cases hkn : k ≤ n
        · exact hno k hkn hlow
        · have heq : k = n + 1 := by omega
          exact hnext (heq ▸ hlow)
      have hgt : ((n + 1 : ℕ) : WithTop ℕ) <
          hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic M) 0 x := by
        exact lt_of_not_ge (fun hle => by
          obtain ⟨j, ⟨hj0, hjk⟩, hjM⟩ :=
            (hittingAfter_le_iff (u := fun k (w : ℕ → ℕ) => w k) (s := Iic M)
              (n := 0) (ω := x) (i := n + 1)).mp hle
          exact hnoNext j hjk hjM)
      rw [latticeStopped_eq_live hgt.le]

private theorem measurable_latticePrefixHistory {n : ℕ} (M : ℕ) :
    Measurable (latticePrefixHistory (n := n) M) := by
  apply Measurable.of_eval
  intro i
  exact measurable_of_countable _

private theorem measurable_latticePrefixNext {n : ℕ} (M : ℕ) :
    Measurable (fun z : (Π _i : Finset.Iic n, ℕ) × ℕ =>
      latticePrefixNext M z.1 z.2) :=
  measurable_of_countable _

private theorem canonicalChainMeasure_lattice (P : Kernel ℕ ℕ)
    [IsMarkovKernel P] (M n j : ℕ) (hn : 0 < n) :
    (canonicalChainMeasure P j).map (fun x k => latticeLog M n (stoppedState M k x)) =
      stoppedLatticeTrajLaw P M n j := by
  let μ : Measure (ℕ → ℕ) := canonicalChainMeasure P j
  let Y : (ℕ → ℕ) → ℕ → ℝ := fun x k => latticeLog M n (stoppedState M k x)
  let Q : (k : ℕ) → Kernel (Π _i : Finset.Iic k, ℝ) ℝ :=
    latticeHistoryKernel (stoppedLatticeKernel P M n)
  have hY : Measurable Y := Measurable.of_eval fun k =>
    (measurable_latticeLog M n).comp
      (measurable_stoppedState M measurable_id measurable_const)
  have hzero : ∀ᵐ x ∂μ, Y x 0 = latticeLog M n j := by
    filter_upwards [ae_apply_zero_canonicalChainMeasure P j] with x hx
    calc
      Y x 0 = latticeLog M n (x 0) := congrArg (latticeLog M n)
        (latticeStopped_eq_live (k := (0 : ℕ)) (show (0 : WithTop ℕ) ≤
          hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic M) 0 x from bot_le))
      _ = latticeLog M n j := by rw [hx]
  have hpair (k : ℕ) : μ.map (fun x => (frestrictLe k (Y x), Y x (k + 1))) =
      (μ.map (fun x => frestrictLe k (Y x))) ⊗ₘ Q k := by
    let f : (Π _i : Finset.Iic k, ℕ) → (Π _i : Finset.Iic k, ℝ) :=
      fun u i => latticeLog M n (latticePrefixValue M u i)
    let g : (Π _i : Finset.Iic k, ℕ) → ℕ → ℝ :=
      fun u y => latticeLog M n (latticePrefixNext M u y)
    have hf : Measurable f := Measurable.of_eval fun _ => measurable_of_countable _
    have hg : Measurable (fun z : (Π _i : Finset.Iic k, ℕ) × ℕ => g z.1 z.2) :=
      measurable_of_countable _
    have hsource : μ.map (fun x => (frestrictLe k x, x (k + 1))) =
        (μ.map (frestrictLe k)) ⊗ₘ latticeHistoryKernel P k := by
      change (Kernel.trajMeasure (X := fun _ : ℕ => ℕ) (Measure.dirac j)
        (canonicalChainKernel P)).map (fun x => (frestrictLe k x, x (k + 1))) =
        ((Kernel.trajMeasure (X := fun _ : ℕ => ℕ) (Measure.dirac j)
          (canonicalChainKernel P)).map (frestrictLe k)) ⊗ₘ canonicalChainKernel P k
      exact (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ => ℕ) (μ₀ := Measure.dirac j)
        (κ := canonicalChainKernel P) (a := k)).symm
    have hpoint (x : ℕ → ℕ) : (frestrictLe k (Y x), Y x (k + 1)) =
        (f (frestrictLe k x), g (frestrictLe k x) (x (k + 1))) := by
      apply Prod.ext
      · funext i
        exact congrArg (latticeLog M n) (latticePrefixValue_eq M x i).symm
      · exact congrArg (latticeLog M n) (latticePrefixNext_eq M x).symm
    calc
      μ.map (fun x => (frestrictLe k (Y x), Y x (k + 1))) =
          μ.map (fun x => (f (frestrictLe k x), g (frestrictLe k x) (x (k + 1)))) := by
        apply Measure.map_congr
        filter_upwards [] with x
        exact hpoint x
      _ = (μ.map (fun x => (frestrictLe k x, x (k + 1)))).map
          (fun z => (f z.1, g z.1 z.2)) :=
        by
          have hT : Measurable (fun z : (Π _i : Finset.Iic k, ℕ) × ℕ =>
              (f z.1, g z.1 z.2)) := hf.comp measurable_fst |>.prodMk hg
          rw [Measure.map_map hT
            ((measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1)))]
          rfl
      _ = (((μ.map (frestrictLe k)) ⊗ₘ latticeHistoryKernel P k).map
          (fun z => (f z.1, g z.1 z.2))) := by
        rw [hsource]
      _ = ((μ.map (frestrictLe k)).map f) ⊗ₘ Q k := by
        refine lattice_map_compProd_with_base
          (ν := μ.map (frestrictLe k)) (κ := latticeHistoryKernel P k)
          (Q := Q k) f g hf hg ?_
        intro s hs
        filter_upwards [] with u
        have hRaw : latticeHistoryKernel P k u = P (u ⟨k, by simp⟩) := rfl
        rw [hRaw]
        have hQ : Q k (f u) = stoppedLatticeKernel P M n
            (latticeLog M n (latticePrefixValue M u ⟨k, by simp⟩)) := rfl
        rw [hQ]
        by_cases h : HasLatticePrefixLow M u ⟨k, by simp⟩
        · have hlast : latticePrefixValue M u ⟨k, by simp⟩ ≤ M := by
            simp only [latticePrefixValue, h, dite_true]
            exact (Nat.find_spec h).2
          have hnext : g u = fun _ => latticeLog M n
              (latticePrefixValue M u ⟨k, by simp⟩) := by
            funext y
            simp [g, latticePrefixNext, h]
          rw [hnext]
          rw [stoppedLatticeKernel_apply_absorbed P (by omega : 1 ≤ n) hlast]
          change (P (u ⟨k, by simp⟩)).map (fun _ =>
            (f u, latticeLog M n (latticePrefixValue M u ⟨k, by simp⟩))) s = _
          rw [Measure.map_const, measure_univ, one_smul,
            Measure.dirac_apply' _ hs,
            Measure.dirac_apply' _ (measurable_prodMk_left hs)]
          classical
          change (if (f u, latticeLog M n (latticePrefixValue M u ⟨k, by simp⟩)) ∈ s
            then 1 else 0) = (if (f u, latticeLog M n
              (latticePrefixValue M u ⟨k, by simp⟩)) ∈ s then 1 else 0)
          rfl
        · have hlast : ¬u ⟨k, by simp⟩ ≤ M := by
            intro hlow
            exact h ⟨k, le_rfl, hlow⟩
          have hnext : g u = latticeLog M n := by
            funext y
            simp [g, latticePrefixNext, h]
          rw [hnext]
          have hkpos : 0 < u ⟨k, by simp⟩ := by omega
          have hval : latticePrefixValue M u ⟨k, by simp⟩ = u ⟨k, by simp⟩ := by
            simp [latticePrefixValue, h]
          rw [hval, stoppedLatticeKernel_apply_of_pos P (by omega : 1 ≤ n) hkpos]
          simp only [stoppedLatticeNatKernel,
            Kernel.piecewise_apply, Set.mem_ofPred_eq, hlast, ↓reduceIte]
          rw [Measure.map_apply
              (measurable_const.prodMk (measurable_latticeLog M n)) hs,
            Measure.map_apply (measurable_latticeLog M n) (measurable_prodMk_left hs)]
          rfl
      _ = (μ.map (fun x => f (frestrictLe k x))) ⊗ₘ Q k := by
        rw [Measure.map_map hf (measurable_frestrictLe k)]
        rfl
      _ = (μ.map (fun x => frestrictLe k (Y x))) ⊗ₘ Q k := by
        congr 2
        funext x i
        exact congrArg (latticeLog M n) (latticePrefixValue_eq M x i)
  have hlaw := BGW.Probability.CompetingClocksAux.map_eq_trajMeasure_of_pair_law
    μ Y hY (latticeLog M n j) hzero Q hpair
  exact hlaw

end BGW.Probability.TimeChange
