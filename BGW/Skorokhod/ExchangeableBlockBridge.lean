/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.MeasurableLaws
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import BGW.MetricMeasure.WeakPerturbation
import BGW.Skorokhod.ExchangeableBlockBridgeAuxEnergy
import BGW.Skorokhod.ExchangeableBlockBridgeAuxQuarters
import BGW.Skorokhod.ExchangeableBlockBridgeAuxResidual
import BGW.Skorokhod.ExchangeableBlockBridgeAuxAssembly
import all BGW.Skorokhod.ExchangeableBlockBridgeAuxWindow

/-!
# Weak convergence of exchangeable-block bridges

This module isolates Lemma `lem:dur` of [CurienKortchemski2014], arXiv:1304.1044. Paths live in the
Skorokhod space `D 1 ℝ`; blocks keep their physical local time in `[0,1/n]` and are recentered
at the left gridpoint. The limiting jump time is uniform Lebesgue measure on `unitInterval`.
The implemented proof combines Fourier control of the residual squared mass, a finite maximal
bound, marked coupling, and J₁ grid approximation.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators Topology

namespace BGW.Skorokhod

/-- The left endpoint of block `i` in the regular `n`-grid. -/
def blockStart (n : ℕ) (i : Fin n) : unitInterval :=
  ⟨(i : ℝ) / n, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
    apply (div_le_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt))).mpr
    exact_mod_cast i.isLt.le⟩

/-- The client-facing coordinate equation for a block's left endpoint. -/
@[simp] theorem blockStart_coe (n : ℕ) (i : Fin n) :
    (blockStart n i : ℝ) = (i : ℝ) / n := rfl

/-- Global time at physical local time `t` inside block `i`, with `t ≤ 1/n`. -/
def blockTime (n : ℕ) (i : Fin n) (t : Set.Icc (0 : ℝ) (1 / n)) : unitInterval :=
  ⟨(i : ℝ) / n + (t : ℝ),
    add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) t.2.1, by
      have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
      have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
      have ht : (t : ℝ) * n ≤ 1 := (le_div_iff₀ hn).mp t.2.2
      calc
        (i : ℝ) / n + (t : ℝ) = ((i : ℝ) + (t : ℝ) * n) / n := by field_simp
        _ ≤ 1 := (div_le_one hn).mpr (by linarith)⟩

/-- The physical global-time equation; there is no second division by `n` or clamp. -/
@[simp] theorem blockTime_coe (n : ℕ) (i : Fin n) (t : Set.Icc (0 : ℝ) (1 / n)) :
    (blockTime n i t : ℝ) = (i : ℝ) / n + (t : ℝ) := rfl

/-- The whole increment of block `i`, recentered to vanish at local time zero. In normalized
local time `r∈[0,1]`, substitute `t=r/n`; this matches `108.tex:694`. -/
def recenteredBlocks (b : D 1 ℝ) (n : ℕ) :
    Fin n → Set.Icc (0 : ℝ) (1 / n) → ℝ := fun i t =>
  b (blockTime n i t) - b (blockStart n i)

/-- Explicit physical formula for clients of the block convention. -/
@[simp] theorem recenteredBlocks_apply (b : D 1 ℝ) (n : ℕ) (i : Fin n)
    (t : Set.Icc (0 : ℝ) (1 / n)) :
    recenteredBlocks b n i t =
      b ⟨(i : ℝ) / n + (t : ℝ),
        add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) t.2.1,
        (blockTime n i t).2.2⟩ - b (blockStart n i) := rfl

/-- Precomposition permutes the displayed whole blocks; it does not permute local times. -/
def permuteBlocks {n : ℕ} (π : Equiv.Perm (Fin n))
    (x : Fin n → Set.Icc (0 : ℝ) (1 / n) → ℝ) :
    Fin n → Set.Icc (0 : ℝ) (1 / n) → ℝ := fun i => x (π i)

/-- Whole-block extraction is Borel measurable for the product-of-Pi measurable structure. -/
theorem measurable_recenteredBlocks (n : ℕ) :
    Measurable (fun b : D 1 ℝ => recenteredBlocks b n) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro t
  exact (measurable_eval (blockTime n i t)).sub (measurable_eval (blockStart n i))

/-- Every finite permutation acts measurably on vectors of whole blocks. -/
theorem measurable_permuteBlocks {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Measurable (permuteBlocks π :
      (Fin n → Set.Icc (0 : ℝ) (1 / n) → ℝ) →
        (Fin n → Set.Icc (0 : ℝ) (1 / n) → ℝ)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro t
  exact (measurable_pi_apply t).comp (measurable_pi_apply (π i))

/-- The source bridge endpoints. -/
def bridgeEndpoints : Set (D 1 ℝ) := {b | b 0 = 0 ∧ b 1 = 0}

/-- One window certificate, with both intervals understood inside `unitInterval`. -/
def HasBridgeWindowAt (b : D 1 ℝ) (ε : ℝ) (u : unitInterval) : Prop :=
  (∀ t : unitInterval, (t : ℝ) ≤ (u : ℝ) → |b t + (t : ℝ)| ≤ ε) ∧
    ∀ t : unitInterval, (u : ℝ) + ε ≤ (t : ℝ) →
      |b t - (1 - (t : ℝ))| ≤ ε

/-- Private physical right endpoint used by the residual-mass argument. -/
private def blockEnd (n : ℕ) : Set.Icc (0 : ℝ) (1 / n) :=
  ⟨1 / n, div_nonneg zero_le_one (Nat.cast_nonneg n), le_rfl⟩

/-- The source event `J(b, ε)` at `108.tex:685–688`. -/
def bridgeWindowEvent (ε : ℝ) : Set (D 1 ℝ) :=
  {b | ∃ u : unitInterval, HasBridgeWindowAt b ε u}

/-- Borel measurability of the full real-witness window event, with no tolerance slack. -/
theorem measurableSet_bridgeWindowEvent (ε : ℝ) :
    MeasurableSet (bridgeWindowEvent ε) := by
  exact ExchangeableBlockBridgeAuxWindow.measurableSet_window ε

/-- The recentered bridge with one unit jump at `s`. At `s=0` this is `t ↦ 1-t`, which is
not a zero-endpoint bridge; at `s=1` its jump is terminal and both endpoints vanish. The generic
step construction underlying `Probability.OneLargeJump.oneJumpPath` is private there, so this
definition supplies its own càdlàg construction. -/
def singleJumpBridge (s : unitInterval) : D 1 ℝ where
  toFun t := (if s ≤ t then 1 else 0) - (t : ℝ)
  isCadlag' := by
    constructor
    · intro t
      have hval : ∀ᶠ v in 𝓝[>] t, (if s ≤ v then (1 : ℝ) else 0) =
          (if s ≤ t then 1 else 0) := by
        by_cases hs : s ≤ t
        · filter_upwards [self_mem_nhdsWithin] with v hv
          simp [hs, hs.trans (show t < v from hv).le]
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge hs))]
            with v hv
          simp [hs, not_le.mpr (show v < s from hv)]
      exact (tendsto_const_nhds.congr' (hval.mono fun _ h => h.symm)).sub
        (continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    · intro t
      refine ⟨(if s < t then 1 else 0) - (t : ℝ), ?_⟩
      have hval : ∀ᶠ v in 𝓝[<] t, (if s ≤ v then (1 : ℝ) else 0) =
          (if s < t then 1 else 0) := by
        by_cases hs : s < t
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)] with v hv
          simp [hs, (show s < v from hv).le]
        · filter_upwards [self_mem_nhdsWithin] with v hv
          simp [hs, not_le.mpr ((show v < t from hv).trans_le (le_of_not_gt hs))]
      exact ((tendsto_const_nhds.congr' (hval.mono fun _ h => h.symm)).sub
        (continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))

/-- Evaluation of the one-jump limiting path. -/
@[simp] theorem singleJumpBridge_apply (s t : unitInterval) :
    singleJumpBridge s t = (if s ≤ t then 1 else 0) - (t : ℝ) := by
  rfl

/-- The jump-time-to-path map is Borel measurable. -/
theorem measurable_singleJumpBridge : Measurable singleJumpBridge := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap singleJumpBridge (inferInstance : MeasurableSpace (D 1 ℝ)) ≤ _
  conv_lhs =>
    rw [measurableSpace_eq_iSup_comap_eval (T := 1) (E := ℝ) (S := Set.univ)
      dense_univ zero_le_one (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  apply Measurable.comap_le
  simp only [singleJumpBridge_apply]
  exact Measurable.sub (Measurable.ite
    (measurableSet_le measurable_id measurable_const)
    measurable_const measurable_const) measurable_const

/-- Law of `t ↦ 1_{U≤t}-t` for uniform `U`, denoted by `Q`.
The probability measure is restricted Lebesgue volume on `unitInterval`. -/
def uniformSingleJumpLaw : ProbabilityMeasure (D 1 ℝ) :=
  ProbabilityMeasure.map (⟨volume, inferInstance⟩ : ProbabilityMeasure unitInterval)
    singleJumpBridge

/-- Underlying-measure formula for the uniform one-jump law. -/
theorem uniformSingleJumpLaw_toMeasure :
    (uniformSingleJumpLaw : Measure (D 1 ℝ)) =
      Measure.map singleJumpBridge volume := by
  rfl

/-- **Exchangeable-block bridge theorem** [CurienKortchemski2014], Lemma `lem:dur`.
Laws supported on zero-endpoint bridges, with invariant joint law of all whole recentered
`n`-blocks and asymptotically certain source windows, converge weakly in J₁ to the uniform
one-jump bridge. (F; `108.tex:690–697`) -/
theorem tendsto_uniformSingleJumpLaw_of_exchangeableBlocks
    (μ : ℕ → ProbabilityMeasure (D 1 ℝ))
    (hendpoints : ∀ k, ∀ᵐ b ∂(μ k : Measure (D 1 ℝ)), b ∈ bridgeEndpoints)
    (hexchangeable : ∀ (k n : ℕ) (π : Equiv.Perm (Fin n)),
      (((μ k).map (fun b => recenteredBlocks b n)).map (permuteBlocks π)) =
        (μ k).map (fun b => recenteredBlocks b n))
    (hwindow : ∀ ε > 0, Tendsto
      (fun k => (μ k : Measure (D 1 ℝ)).real (bridgeWindowEvent ε)) atTop (𝓝 1)) :
    Tendsto μ atTop (𝓝 uniformSingleJumpLaw) := by
  have hperm (k n : ℕ) (π : Equiv.Perm (Fin n)) :
      Measure.map (fun (b : D 1 ℝ) i => recenteredBlocks b n (π i)) (μ k : Measure (D 1 ℝ)) =
        Measure.map (fun b => recenteredBlocks b n) (μ k : Measure (D 1 ℝ)) := by
    have h := congrArg ProbabilityMeasure.toMeasure (hexchangeable k n π)
    have heq : permuteBlocks π ∘ (fun b : D 1 ℝ => recenteredBlocks b n) =
        (fun (b : D 1 ℝ) i => recenteredBlocks b n (π i)) := rfl
    simpa only [ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_permuteBlocks π) (measurable_recenteredBlocks n), heq] using h
  have henergy (k n : ℕ) (hn : 0 < n) (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) :
      (1 - Real.exp (-c / 8)) * (μ k : Measure (D 1 ℝ)).real
          {b | c ≤ ∑ i : Fin n,
            ‖ExchangeableBlockBridge.phase (recenteredBlocks b n i (blockEnd n) + 1 / n) - 1‖ ^ 2} ≤
        4 * Real.pi * ε + 4 * ε + 4 / (n : ℝ) +
          4 * (1 - (μ k : Measure (D 1 ℝ)).real (bridgeWindowEvent ε)) := by
    let : NeZero n := ⟨hn.ne'⟩
    let B := (μ k : Measure (D 1 ℝ))
    let F (b : D 1 ℝ) := recenteredBlocks b n
    let X (b : D 1 ℝ) (i : Fin n) := b (blockStart n i) + (blockStart n i : ℝ)
    let Z (b : D 1 ℝ) (i : Fin n) := ExchangeableBlockBridge.phase (X b (i + 1)) / ExchangeableBlockBridge.phase (X b i)
    let f (g : Set.Icc (0 : ℝ) (1 / n) → ℝ) := ExchangeableBlockBridge.phase (g (blockEnd n) + 1 / n)
    have hX : Measurable X := Measurable.of_eval fun i =>
      (measurable_eval (blockStart n i)).add_const _
    have hf : Measurable f := ExchangeableBlockBridge.continuous_phase.measurable.comp
      ((measurable_pi_apply (blockEnd n)).add_const _)
    have hZ : ∀ᵐ b ∂B, ∀ i, Z b i = f (F b i) := by
      filter_upwards [hendpoints k] with b hb
      intro i
      exact ExchangeableBlockBridge.phase_centeredEdge_eq b (hb.2.trans hb.1.symm)
        (blockStart n) (fun j => blockTime n j (blockEnd n))
        (blockStart_coe n) (fun _ => rfl) i
    have hZperm (π : Equiv.Perm (Fin n)) :
        Measure.map (fun b i => Z b (π i)) B = Measure.map Z B :=
      ExchangeableBlockBridge.map_exchangeable_of_ae_coord B F (measurable_recenteredBlocks n) f hf Z hZ
        (hperm k n) π
    have hw (b : D 1 ℝ) (hb : b ∈ bridgeWindowEvent ε) : ∃ u : ℝ,
        (∀ i : Fin n, (i : ℝ) / n ≤ u → |X b i| ≤ ε) ∧
        (∀ i : Fin n, u + ε ≤ (i : ℝ) / n → |X b i - 1| ≤ ε) := by
      obtain ⟨u, hp, hs⟩ := hb
      refine ⟨u, fun i hi => hp (blockStart n i) hi, fun i hi => ?_⟩
      have h := hs (blockStart n i) hi
      convert h using 1
      congr 1
      unfold X
      ring
    have he := ExchangeableBlockBridge.measure_edgeEnergy_le_of_window B X hX hZperm
      (bridgeWindowEvent ε) (measurableSet_bridgeWindowEvent ε) hε hw hc
    have hmass : B.real {b | c ≤ ∑ i, ‖Z b i - 1‖ ^ 2} =
        B.real {b | c ≤ ∑ i, ‖f (F b i) - 1‖ ^ 2} := by
      apply measureReal_congr
      filter_upwards [hZ] with b hb
      simp only [hb]
    rw [← hmass]
    exact he
  have htwo (k q : ℕ) (hq : 0 < q) (ε : ℝ) (hε : ε < 1 / 4) :
      let n := 4 * q
      (μ k : Measure (D 1 ℝ)).real {b | ∃ i j : Fin n, i ≠ j ∧
          1 / 2 < |recenteredBlocks b n i (blockEnd n) + 1 / n| ∧
          1 / 2 < |recenteredBlocks b n j (blockEnd n) + 1 / n|} ≤
        16 * (1 - (μ k : Measure (D 1 ℝ)).real (bridgeWindowEvent ε)) := by
    let n := 4 * q
    let B := (μ k : Measure (D 1 ℝ))
    let f (g : Set.Icc (0 : ℝ) (1 / n) → ℝ) := g (blockEnd n) + 1 / n
    let G (b : D 1 ℝ) (i : Fin n) := f (recenteredBlocks b n i)
    let E : Set ℝ := {x | 1 / 2 < |x|}
    have hf : Measurable f := (measurable_pi_apply (blockEnd n)).add_const _
    have hG : Measurable G := Measurable.of_eval fun i =>
      hf.comp ((measurable_pi_apply i).comp (measurable_recenteredBlocks n))
    have hGperm (π : Equiv.Perm (Fin n)) :
        Measure.map (fun b i => G b (π i)) B = Measure.map G B :=
      ExchangeableBlockBridge.map_exchangeable_of_ae_coord B _ (measurable_recenteredBlocks n) f hf G
        (Filter.Eventually.of_forall fun _ _ => rfl) (hperm k n) π
    have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_abs.measurable
    refine (ExchangeableBlockBridge.measure_two_marked_le_of_quarters B hq G hG hGperm E hE).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ B.real (bridgeWindowEvent ε)ᶜ := by
        refine measureReal_mono ?_ (measure_ne_top B _)
        rintro b ⟨i, j, ⟨hi, hj⟩, hbi, hbj⟩
        rintro ⟨u, hp, hs⟩
        let L := blockStart n
        let R (i : Fin n) := blockTime n i (blockEnd n)
        have hn : (0 : ℝ) < n := by dsimp [n]; positivity
        have hle (i : Fin n) : (L i : ℝ) ≤ R i := by
          change (i : ℝ) / n ≤ (i : ℝ) / n + 1 / n
          exact le_add_of_nonneg_right (div_nonneg zero_le_one hn.le)
        have hiR : (R i : ℝ) ≤ 1 / 4 := by
          have hi' : (i : ℝ) + 1 ≤ q := by exact_mod_cast hi
          change (i : ℝ) / n + 1 / n ≤ 1 / 4
          rw [← add_div, div_le_iff₀ hn]
          dsimp [n]
          push_cast
          linarith only [hi']
        have hjL : 3 / 4 ≤ (L j : ℝ) := by
          have hj' : 3 * (q : ℝ) ≤ j := by exact_mod_cast hj
          change (3 / 4 : ℝ) ≤ (j : ℝ) / n
          rw [le_div_iff₀ hn]
          dsimp [n]
          push_cast
          linarith only [hj']
        have hG_eq (i : Fin n) : G b i = b (R i) - b (L i) + ((R i : ℝ) - L i) := by
          have hd : (R i : ℝ) - (L i : ℝ) = 1 / n := by
            change (i : ℝ) / n + 1 / n - (i : ℝ) / n = 1 / n
            ring
          rw [hd]
          rfl
        rcases ExchangeableBlockBridge.small_centered_edges_of_window b u (by linarith) hp hs
            (L i) (R i) (L j) (R j) (hle i) (hle j) hiR hjL with hi' | hj'
        · rw [← hG_eq] at hi'
          exact (not_lt_of_ge (hi'.trans (by linarith))) hbi
        · rw [← hG_eq] at hj'
          exact (not_lt_of_ge (hj'.trans (by linarith))) hbj
      _ = _ := by rw [measureReal_compl (measurableSet_bridgeWindowEvent ε), probReal_univ]
  have hresidual (k q : ℕ) (hq : 0 < q) (ε c : ℝ) (hε : 0 < ε)
      (hε' : ε < 1 / 4) (hc : 0 < c) :
      let n := 4 * q
      let x (b : D 1 ℝ) (i : Fin n) := recenteredBlocks b n i (blockEnd n) + 1 / n
      let p := 1 - (μ k : Measure (D 1 ℝ)).real (bridgeWindowEvent ε)
      (μ k : Measure (D 1 ℝ)).real {b | ∃ I : Fin n, (∀ i, |x b i| ≤ |x b I|) ∧
          c ≤ ∑ i ∈ Finset.univ.erase I, x b i ^ 2} ≤
        16 * p + (4 * Real.pi * ε + 4 * ε + 4 / (n : ℝ) + 4 * p) /
          (1 - Real.exp (-(2 * c))) := by
    dsimp only
    refine (ExchangeableBlockBridge.measure_residual_le _ _ _).trans ?_
    refine add_le_add (htwo k q hq ε hε') ((le_div_iff₀ ?_).mpr ?_)
    · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    · have h := henergy k (4 * q) (by omega) ε (16 * c) hε (by positivity)
      rw [show -(16 * c) / 8 = -(2 * c) by ring, mul_comm] at h
      exact h
  have hresidual_limit (q : ℕ → ℕ) (hq : ∀ k, 0 < q k)
      (hqt : Tendsto q atTop atTop) (c : ℝ) (hc : 0 < c) :
      Tendsto (fun k =>
        let n := 4 * q k
        let x (b : D 1 ℝ) (i : Fin n) := recenteredBlocks b n i (blockEnd n) + 1 / n
        (μ k : Measure (D 1 ℝ)).real {b | ∃ I : Fin n, (∀ i, |x b i| ≤ |x b I|) ∧
          c ≤ ∑ i ∈ Finset.univ.erase I, x b i ^ 2}) atTop (𝓝 0) := by
    let scale := 1 - Real.exp (-(2 * c))
    let C := 4 * Real.pi + 4
    have hD : 0 < scale := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hC : 0 < C := by dsimp [C]; positivity
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ =>
      ha.trans_le measureReal_nonneg, ?_⟩
    intro η hη
    let ε := min (1 / 8 : ℝ) (η * scale / (2 * C))
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε' : ε < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
    have hlt : C * ε / scale < η := by
      apply (div_lt_iff₀ hD).mpr
      have hle : C * ε ≤ C * (η * scale / (2 * C)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      have heq : C * (η * scale / (2 * C)) = η * scale / 2 := by field_simp
      rw [heq] at hle
      exact hle.trans_lt (half_lt_self (mul_pos hη hD))
    let p (k : ℕ) := 1 - (μ k : Measure (D 1 ℝ)).real (bridgeWindowEvent ε)
    have hp : Tendsto p atTop (𝓝 0) := by
      simpa only [sub_self] using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hwindow ε hε))
    have hmesh : Tendsto (fun k => (4 : ℝ) / (↑(4 * q k : ℕ) : ℝ)) atTop (𝓝 0) := by
      refine ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hqt).congr ?_
      intro k
      have hqk : (q k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hq k).ne'
      change (1 : ℝ) / (q k : ℝ) = 4 / (↑(4 * q k : ℕ) : ℝ)
      push_cast
      field_simp
    have hupper : Tendsto (fun k => 16 * p k +
        (C * ε + 4 / (↑(4 * q k : ℕ) : ℝ) + 4 * p k) / scale) atTop (𝓝 (C * ε / scale)) := by
      simpa only [mul_zero, add_zero, zero_add] using
        (hp.const_mul 16).add (((hmesh.const_add (C * ε)).add (hp.const_mul 4)).div_const scale)
    filter_upwards [hupper.eventually_lt_const hlt] with k hk
    refine (hresidual k (q k) (hq k) ε c hε hε' hc).trans_lt ?_
    simpa only [C, scale, p, add_mul] using hk
  suffices hcoupling :
      ∃ ν : ℕ → ProbabilityMeasure (D 1 ℝ × unitInterval),
        (∀ k, (ν k).map Prod.fst = μ k) ∧
        (∀ k, (ν k).map Prod.snd = (⟨volume, inferInstance⟩ : ProbabilityMeasure unitInterval)) ∧
        ∀ ε > 0, Tendsto
          (fun k => (ν k : Measure (D 1 ℝ × unitInterval)).real
            {z | ε < dist z.1 (singleJumpBridge z.2)}) atTop (𝓝 0) by
    obtain ⟨ν, hF, hU, hclose⟩ := hcoupling
    let G (z : D 1 ℝ × unitInterval) := singleJumpBridge z.2
    have hG : Measurable G := measurable_singleJumpBridge.comp measurable_snd
    have htarget (k : ℕ) : (ν k).map G = uniformSingleJumpLaw := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, uniformSingleJumpLaw_toMeasure]
      change Measure.map (singleJumpBridge ∘ Prod.snd)
        (ν k : Measure (D 1 ℝ × unitInterval)) = _
      rw [← Measure.map_map measurable_singleJumpBridge measurable_snd]
      simpa only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk] using
        congrArg (Measure.map singleJumpBridge)
          (congrArg ProbabilityMeasure.toMeasure (hU k))
    have hlim : Tendsto (fun k => (ν k).map G) atTop (𝓝 uniformSingleJumpLaw) := by
      simpa only [htarget] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => uniformSingleJumpLaw) atTop (𝓝 uniformSingleJumpLaw))
    have ht := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability ν
      (F := fun _ => Prod.fst) (G := fun _ => G) (fun _ => measurable_fst) (fun _ => hG)
      hclose hlim
    simpa only [hF] using ht
  obtain ⟨q, hq, hqt, hproj⟩ := ExchangeableBlockBridge.exists_projection_mesh μ
  let n (k : ℕ) := 4 * q k
  let x (k : ℕ) (b : D 1 ℝ) (i : Fin (n k)) :=
    recenteredBlocks b (n k) i (blockEnd (n k)) + 1 / n k
  have hx (k : ℕ) : Measurable (x k) := Measurable.of_eval fun i =>
    (((measurable_pi_apply (blockEnd (n k))).comp (measurable_pi_apply i)).comp
      (measurable_recenteredBlocks (n k))).add_const _
  have hrow (k : ℕ) (π : Equiv.Perm (Fin (n k))) :
      (μ k).toMeasure.map (fun b i => x k b (π i)) = (μ k).toMeasure.map (x k) := by
    exact ExchangeableBlockBridge.map_exchangeable_of_ae_coord _ _ (measurable_recenteredBlocks _)
      (fun v => v (blockEnd (n k)) + 1 / n k)
      ((measurable_pi_apply _).add_const _) _ (ae_of_all _ fun _ _ => rfl) (hperm k _) π
  have hinc (k : ℕ) (b : D 1 ℝ) (i : Fin (n k)) : x k b i =
      b (ExchangeableBlockBridge.gridPoint (n k) (i.val + 1)) - b (ExchangeableBlockBridge.gridPoint (n k) i.val) +
        1 / (n k : ℝ) := by
    have hl : ExchangeableBlockBridge.gridPoint (n k) i.val = blockStart (n k) i :=
      Subtype.ext (ExchangeableBlockBridge.coe_gridPoint i.isLt.le)
    have hr : ExchangeableBlockBridge.gridPoint (n k) (i.val + 1) = blockTime (n k) i (blockEnd (n k)) := by
      apply Subtype.ext
      rw [ExchangeableBlockBridge.coe_gridPoint i.isLt, Nat.cast_succ, add_div]
      rfl
    rw [hl, hr]
    rfl
  choose ν hF hU hbound using fun k =>
    ExchangeableBlockBridge.exists_grid_coupling (hq k) (μ k) (x k) (hx k) (hrow k) (hendpoints k)
      (hinc k) bridgeWindowEvent measurableSet_bridgeWindowEvent (fun _ _ h => h)
      singleJumpBridge measurable_singleJumpBridge singleJumpBridge_apply
  refine ⟨ν, hF, hU, fun ε hε => ?_⟩
  let r := min (ε / 40) (1 / 8)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hr' : r ≤ 1 / 4 := (min_le_right _ _).trans (by norm_num)
  have hgap : r + (r + 8 * (r + r)) < ε := by
    have h : r ≤ ε / 40 := min_le_left _ _
    linarith
  have hnt : Tendsto n atTop atTop := tendsto_atTop_mono
    (fun k => by dsimp only [n]; omega) hqt
  have hmesh (v : ℝ) : Tendsto (fun k => v / (n k : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat v).comp hnt
  have hg := ((hmesh 2).eventually_lt_const (sub_pos.mpr hgap))
  have hw : Tendsto (fun k => 1 - (μ k).toMeasure.real (bridgeWindowEvent r)) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hwindow r hr)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le measureReal_nonneg, ?_⟩
  intro η hη
  let c := η * r ^ 2 / 8
  have hc : 0 < c := by dsimp [c]; positivity
  have hlim := (((hproj r hr).add hw).add (hmesh 4)).add
    ((hresidual_limit q hq hqt c hc).add_const (4 * c / r ^ 2))
  simp only [zero_add, add_zero] at hlim
  have hlt : 4 * c / r ^ 2 < η := by
    dsimp [c]
    field_simp [hr.ne']
    nlinarith only [hη, mul_pos hη (sq_pos_of_pos hr)]
  filter_upwards [hg, hlim.eventually_lt_const hlt] with k hk hk'
  refine (measureReal_mono (μ := (ν k).toMeasure) (s₂ := {z | r + (r + 8 * (r + r) +
      2 / (n k : ℝ)) < dist z.1 (singleJumpBridge z.2)}) ?_).trans_lt
    ((hbound k r hr r hr' c hc).trans_lt hk')
  intro z hz
  have hprec : r + (r + 8 * (r + r) + 2 / (n k : ℝ)) < ε := by linarith only [hk]
  exact hprec.trans hz

/-- Exact zero-endpoint characterization. In particular, no upper-bound hypothesis is needed:
at `s=1` the jump is terminal, while `s=0` has value one at time zero. -/
theorem singleJumpBridge_endpoints {s : unitInterval} :
    singleJumpBridge s ∈ bridgeEndpoints ↔ 0 < (s : ℝ) := by
  constructor
  · rintro ⟨h0, -⟩
    by_contra hs
    have hsz : (s : ℝ) = 0 := le_antisymm (le_of_not_gt hs) s.2.1
    have hs0 : s = 0 := Subtype.ext hsz
    subst s
    norm_num [singleJumpBridge_apply] at h0
  · intro hs
    have hs0 : s ≠ 0 := by
      intro h
      subst s
      simp at hs
    have hs1 : s ≤ 1 := s.2.2
    exact ⟨by simp [hs0], by simp [hs1]⟩

/-- Every positive-time one-jump ramp meets every positive prescribed window. If `s ≥ ε`
choose `u=s-ε`; otherwise choose `u=0`. Positivity excludes the conflicting point `u` at `ε=0`
and the path `s=0`, whose value at zero is one. -/
theorem singleJumpBridge_mem_bridgeWindowEvent (s : unitInterval) {ε : ℝ}
    (hs : 0 < (s : ℝ)) (hε : 0 < ε) :
    singleJumpBridge s ∈ bridgeWindowEvent ε := by
  by_cases hεs : ε ≤ (s : ℝ)
  · let u : unitInterval := ⟨(s : ℝ) - ε, sub_nonneg.mpr hεs, by linarith [s.2.2]⟩
    refine ⟨u, ?_, ?_⟩
    · intro t ht
      have hst : ¬ s ≤ t := by
        intro h
        exact (not_le_of_gt (show (t : ℝ) < (s : ℝ) by
          change (t : ℝ) ≤ (s : ℝ) - ε at ht
          linarith)) h
      simp [singleJumpBridge_apply, hst, hε.le]
    · intro t ht
      have hst : s ≤ t := by
        change (s : ℝ) ≤ (t : ℝ)
        change (s : ℝ) - ε + ε ≤ (t : ℝ) at ht
        linarith
      simp [singleJumpBridge_apply, hst, hε.le]
  · have hsε : (s : ℝ) < ε := lt_of_not_ge hεs
    refine ⟨0, ?_, ?_⟩
    · intro t ht
      have hst : ¬ s ≤ t := by
        intro h
        have ht0 : t = 0 := Subtype.ext (le_antisymm (by simpa using ht) t.2.1)
        subst t
        exact (not_le_of_gt hs) h
      simp [singleJumpBridge_apply, hst, hε.le]
    · intro t ht
      have hst : s ≤ t := by
        change (s : ℝ) ≤ (t : ℝ)
        change (0 : ℝ) + ε ≤ (t : ℝ) at ht
        exact le_trans hsε.le (by simpa using ht)
      simp [singleJumpBridge_apply, hst, hε.le]

/-!
Tests are in `BGWTest/ExchangeableBlockBridgeNarrow.lean`.
-/

end BGW.Skorokhod
