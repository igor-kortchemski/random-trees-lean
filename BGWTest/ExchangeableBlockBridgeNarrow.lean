/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Skorokhod.ExchangeableBlockBridge
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Narrow test of exchangeable-block bridges
-/

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators Topology

namespace BGW.Skorokhod
/-! ## Narrow-consumer test fixtures (private) -/

/-- Private physical right endpoint. At `n=0` the local interval is the singleton `{0}`. -/
private def blockEnd (n : ℕ) : Set.Icc (0 : ℝ) (1 / n) :=
  ⟨1 / n, div_nonneg zero_le_one (Nat.cast_nonneg n), le_rfl⟩

/-- Private scalar whole-block increment, aligned with the application's `gridIncr`. -/
private def gridIncrement (b : D 1 ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  recenteredBlocks b n i (blockEnd n)

/-- Private residual mass after deleting caller-selected `I`. At `n=1`, this sum is empty.
This is the empirical small-increment variance at `108.tex:730–733`. -/
private def residualSquareSum (b : D 1 ℝ) {n : ℕ} (I : Fin n) : ℝ :=
  ∑ i ∈ Finset.univ.erase I, (gridIncrement b n i) ^ 2

/-- Constant Dirac family used only by narrow endpoint and calculation tests. -/
private def deterministicSingleJumpFamily (s : unitInterval) :
    ℕ → ProbabilityMeasure (D 1 ℝ) :=
  fun _ => diracProba (singleJumpBridge s)

/-- The deterministic family is supported on bridges exactly for positive jump times. -/
private theorem deterministicSingleJumpFamily_endpoints {s : unitInterval}
    (hs : 0 < (s : ℝ)) (k : ℕ) :
    ∀ᵐ b ∂(deterministicSingleJumpFamily s k : Measure (D 1 ℝ)),
      b ∈ bridgeEndpoints := by
  change ∀ᵐ b ∂(Measure.dirac (singleJumpBridge s)), b ∈ bridgeEndpoints
  rw [ae_dirac_eq]
  exact Filter.eventually_pure.mpr (singleJumpBridge_endpoints.mpr hs)

/-- A single-jump Dirac law is supported on bridges for every positive jump time. -/
private theorem diracSingleJumpBridge_endpoints {s : unitInterval} (hs : 0 < (s : ℝ)) :
    ∀ᵐ b ∂(diracProba (singleJumpBridge s) : Measure (D 1 ℝ)), b ∈ bridgeEndpoints := by
  change ∀ᵐ b ∂(Measure.dirac (singleJumpBridge s)), b ∈ bridgeEndpoints
  rw [ae_dirac_eq]
  exact Filter.eventually_pure.mpr (singleJumpBridge_endpoints.mpr hs)

/-- Nonvacuity fixture: the constant limiting law satisfies all three main hypotheses. -/
private theorem uniformSingleJumpFamily_satisfies_hypotheses :
    let μ : ℕ → ProbabilityMeasure (D 1 ℝ) := fun _ => uniformSingleJumpLaw
    (∀ k, ∀ᵐ b ∂(μ k : Measure (D 1 ℝ)), b ∈ bridgeEndpoints) ∧
    (∀ (k n : ℕ) (π : Equiv.Perm (Fin n)),
      (((μ k).map (fun b => recenteredBlocks b n)).map (permuteBlocks π)) =
        (μ k).map (fun b => recenteredBlocks b n)) ∧
    (∀ ε > 0, Tendsto
      (fun k => (μ k : Measure (D 1 ℝ)).real (bridgeWindowEvent ε)) atTop (𝓝 1)) := by
  classical
  have hpos : ∀ᵐ s : unitInterval ∂volume, 0 < (s : ℝ) := by
    rw [ae_iff]
    rw [show {s : unitInterval | ¬ 0 < (s : ℝ)} = {0} by
      ext s
      simp only [mem_ofPred_eq, not_lt, mem_singleton_iff]
      exact ⟨fun h => Subtype.ext (le_antisymm h s.2.1),
        fun h => by subst s; exact le_rfl⟩]
    exact measure_singleton 0
  refine ⟨?_, ?_, ?_⟩
  · intro k
    change ∀ᵐ b ∂(uniformSingleJumpLaw : Measure (D 1 ℝ)), b ∈ bridgeEndpoints
    rw [uniformSingleJumpLaw_toMeasure, ae_map_iff measurable_singleJumpBridge.aemeasurable]
    · exact hpos.mono fun s hs => singleJumpBridge_endpoints.mpr hs
    · exact (measurableSet_eq_fun (measurable_eval 0) measurable_const).inter
        (measurableSet_eq_fun (measurable_eval 1) measurable_const)
  · intro k n π
    let F (s : unitInterval) := recenteredBlocks (singleJumpBridge s) n
    let G := permuteBlocks π ∘ F
    have hmF : Measurable F :=
      (measurable_recenteredBlocks n).comp measurable_singleJumpBridge
    have hmG : Measurable G := (measurable_permuteBlocks π).comp hmF
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, uniformSingleJumpLaw_toMeasure]
    rw [Measure.map_map (measurable_recenteredBlocks n) measurable_singleJumpBridge]
    change (Measure.map F volume).map (permuteBlocks π) = Measure.map F volume
    rw [Measure.map_map (measurable_permuteBlocks π) hmF]
    change Measure.map G volume = Measure.map F volume
    cases n with
    | zero =>
      congr 1
      funext s i
      exact Fin.elim0 i
    | succ n =>
      ext S hS
      rw [Measure.map_apply hmG hS, Measure.map_apply hmF hS]
      let a (i : Fin (n + 1)) := (i : ℝ) / (↑(n + 1 : ℕ) : ℝ)
      let w : ℝ := 1 / (↑(n + 1 : ℕ) : ℝ)
      let cell (i : Fin (n + 1)) : Set unitInterval :=
        {s | (s : ℝ) ∈ Ioc (a i) (a i + w)}
      have hn : 0 < (↑(n + 1 : ℕ) : ℝ) := by positivity
      have hcell (i) : MeasurableSet (cell i) := measurable_subtype_coe measurableSet_Ioc
      have ha0 (i) : 0 ≤ a i := by dsimp [a]; positivity
      have ha1 (i) : a i + w ≤ 1 := by
        dsimp [a, w]
        rw [← add_div, div_le_one hn]
        exact_mod_cast i.isLt
      have hsep {i j : Fin (n + 1)} (h : i < j) : a i + w ≤ a j := by
        dsimp [a, w]
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hn.le
        exact_mod_cast (show i.val + 1 ≤ j.val from h)
      have hdisj : Pairwise (fun i j => Disjoint (cell i) (cell j)) := by
        intro i j hij
        rw [Set.disjoint_left]
        intro s hi hj
        rcases lt_or_gt_of_ne hij with h | h
        · exact (not_lt_of_ge (hi.2.trans (hsep h))) hj.1
        · exact (not_lt_of_ge (hj.2.trans (hsep h))) hi.1
      have hcover (s : unitInterval) (hs : 0 < (s : ℝ)) : ∃ i, s ∈ cell i := by
        let x := (s : ℝ) * (↑(n + 1 : ℕ) : ℝ)
        have hx : 0 < x := mul_pos hs hn
        have hx' : x ≤ (↑(n + 1 : ℕ) : ℝ) := by
          simpa [x] using mul_le_mul_of_nonneg_right s.2.2 hn.le
        let m := ⌈x⌉₊
        have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hx)
        have hmn : m ≤ n + 1 := Nat.ceil_le.mpr hx'
        let i : Fin (n + 1) := ⟨m - 1, by omega⟩
        have hi : (i : ℝ) = (m : ℝ) - 1 := by
          change (↑(m - 1) : ℝ) = _
          rw [Nat.cast_sub hm, Nat.cast_one]
        have hxl : x ≤ (m : ℝ) := Nat.le_ceil x
        have hxr := Nat.ceil_lt_add_one hx.le
        refine ⟨i, ⟨?_, ?_⟩⟩
        · exact (div_lt_iff₀ hn).mpr (by rw [hi]; linarith)
        · dsimp [a, w]
          rw [← add_div, le_div_iff₀ hn, hi]
          linarith
      have hsplit (T : Set unitInterval) (hT : MeasurableSet T) :
          volume T = ∑ i, volume (T ∩ cell i) := by
        trans volume (⋃ i, T ∩ cell i)
        · apply measure_congr
          filter_upwards [hpos] with s hs
          obtain ⟨i, hi⟩ := hcover s hs
          apply propext
          simp only [mem_iUnion, mem_inter_iff]
          exact ⟨fun h => ⟨i, h, hi⟩, fun ⟨_, h, _⟩ => h⟩
        · rw [measure_iUnion (fun i j hij => (hdisj hij).mono inter_subset_right
            inter_subset_right) (fun i => hT.inter (hcell i)), tsum_fintype]
      have hblock (s : unitInterval) (i) (hs : s ∈ cell i) (j)
          (t : Icc (0 : ℝ) (1 / (↑(n + 1 : ℕ) : ℝ))) :
          F s j t = (if j = i ∧ (s : ℝ) - a i ≤ (t : ℝ) then 1 else 0) - (t : ℝ) := by
        change a i < (s : ℝ) ∧ (s : ℝ) ≤ a i + w at hs
        change recenteredBlocks (singleJumpBridge s) (n + 1) j t = _
        simp only [recenteredBlocks, singleJumpBridge_apply]
        change (if (s : ℝ) ≤ a j + (t : ℝ) then 1 else 0) - (a j + (t : ℝ)) -
          ((if (s : ℝ) ≤ a j then 1 else 0) - a j) = _
        rcases lt_trichotomy j i with h | rfl | h
        · have ht : (t : ℝ) ≤ w := t.2.2
          have hj : a j + (t : ℝ) < (s : ℝ) := by linarith [hsep h, hs.1]
          have hj' : a j < (s : ℝ) := lt_of_le_of_lt (le_add_of_nonneg_right t.2.1) hj
          simp [not_le.mpr hj, not_le.mpr hj', h.ne]
        · simp [not_le.mpr hs.1, add_comm (t : ℝ)]
          ring
        · have hj : (s : ℝ) ≤ a j := hs.2.trans (hsep h)
          have hj' : (s : ℝ) ≤ a j + (t : ℝ) := hj.trans (le_add_of_nonneg_right t.2.1)
          simp [hj, hj', h.ne.symm]
      have htranslate (i j : Fin (n + 1)) (hij : i = π j) :
          volume (G ⁻¹' S ∩ cell i) = volume (F ⁻¹' S ∩ cell j) := by
        let shift (r : ℝ) := r + (a i - a j)
        have hmshift : Measurable shift := measurable_id.add_const _
        have hmeasure :
            Measure.map shift (volume : Measure ℝ) = volume :=
          map_add_right_eq_self (volume : Measure ℝ) (a i - a j)
        rw [unitInterval.volume_apply, unitInterval.volume_apply]
        have hImg : MeasurableSet
            (Subtype.val '' (G ⁻¹' S ∩ cell i)) :=
          unitInterval.measurableEmbedding_coe.measurableSet_image'
            ((hmG hS).inter (hcell i))
        nth_rw 1 [← hmeasure]
        rw [Measure.map_apply hmshift hImg]
        congr 1
        ext r
        change shift r ∈ Subtype.val '' (G ⁻¹' S ∩ cell i) ↔
          r ∈ Subtype.val '' (F ⁻¹' S ∩ cell j)
        have hshiftCell (s t : unitInterval) (hst : (s : ℝ) = shift (t : ℝ)) :
            s ∈ cell i ↔ t ∈ cell j := by
          change (a i < (s : ℝ) ∧ (s : ℝ) ≤ a i + w) ↔
            (a j < (t : ℝ) ∧ (t : ℝ) ≤ a j + w)
          rw [hst]
          dsimp [shift]
          constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
        have hshiftBlocks (s t : unitInterval) (hst : (s : ℝ) = shift (t : ℝ))
            (ht : t ∈ cell j) : G s = F t := by
          funext l u
          change F s (π l) u = F t l u
          have hindex : π l = i ↔ l = j := by rw [hij, π.apply_eq_iff_eq]
          have hr : (s : ℝ) - a i = (t : ℝ) - a j := by rw [hst]; dsimp [shift]; ring
          rw [hblock s i ((hshiftCell s t hst).mpr ht), hblock t j ht]
          simp only [hindex, hr]
        constructor
        · rintro ⟨s, ⟨hsS, hs⟩, hsr⟩
          change G s ∈ S at hsS
          change a i < (s : ℝ) ∧ (s : ℝ) ≤ a i + w at hs
          dsimp [shift] at hsr
          let t : unitInterval := ⟨r, by linarith [ha0 j], by linarith [ha1 j]⟩
          have ht := (hshiftCell s t hsr).mp hs
          refine ⟨t, ⟨?_, ht⟩, rfl⟩
          change F t ∈ S
          rwa [← hshiftBlocks s t hsr ht]
        · rintro ⟨t, ⟨htS, ht⟩, rfl⟩
          change F t ∈ S at htS
          change a j < (t : ℝ) ∧ (t : ℝ) ≤ a j + w at ht
          let s : unitInterval := ⟨shift t, by dsimp [shift]; linarith [ha0 i],
            by dsimp [shift]; linarith [ha1 i]⟩
          refine ⟨s, ⟨?_, (hshiftCell s t rfl).mpr ht⟩, rfl⟩
          change G s ∈ S
          rwa [hshiftBlocks s t rfl ht]
      rw [hsplit _ (hmG hS), hsplit _ (hmF hS)]
      calc
        _ = ∑ i, volume (F ⁻¹' S ∩ cell (π.symm i)) := by
          congr 1
          funext i
          exact htranslate i (π.symm i) (π.apply_symm_apply i).symm
        _ = _ := π.symm.sum_comp (fun i => volume (F ⁻¹' S ∩ cell i))
  · intro ε hε
    have hae : bridgeWindowEvent ε ∈ ae (uniformSingleJumpLaw : Measure (D 1 ℝ)) := by
      rw [uniformSingleJumpLaw_toMeasure]
      exact (ae_map_iff measurable_singleJumpBridge.aemeasurable
        (measurableSet_bridgeWindowEvent ε)).mpr
        (hpos.mono fun s hs => singleJumpBridge_mem_bridgeWindowEvent s hs hε)
    have hm := (mem_ae_iff_prob_eq_one (measurableSet_bridgeWindowEvent ε)).mp hae
    simp [measureReal_def, hm]

/-- Deleting an arbitrary block can leave the unit jump in the residual squared sum. -/
private theorem uniformSingleJumpLaw_residual_exists_eq_one (k : ℕ) :
    (uniformSingleJumpLaw : Measure (D 1 ℝ)).real
      {b | ∃ I : Fin (k + 2), (1 / 4 : ℝ) ≤ residualSquareSum b I} = 1 := by
  classical
  let E : Set (D 1 ℝ) := {b | ∃ I : Fin (k + 2), (1 / 4 : ℝ) ≤ residualSquareSum b I}
  have hmE : MeasurableSet E := by
    rw [show E = ⋃ I : Fin (k + 2), {b | (1 / 4 : ℝ) ≤ residualSquareSum b I} by
      ext b
      simp [E]]
    refine MeasurableSet.iUnion fun I => measurableSet_le measurable_const ?_
    exact Finset.measurable_fun_sum _ fun i _ =>
      (((measurable_eval (blockTime (k + 2) i (blockEnd (k + 2)))).sub
        (measurable_eval (blockStart (k + 2) i))).pow_const 2)
  have hpos : ∀ᵐ s : unitInterval ∂volume, 0 < (s : ℝ) := by
    rw [ae_iff]
    rw [show {s : unitInterval | ¬ 0 < (s : ℝ)} = {0} by
      ext s
      simp only [mem_ofPred_eq, not_lt, mem_singleton_iff]
      exact ⟨fun h => Subtype.ext (le_antisymm h s.2.1),
        fun h => by subst s; exact le_rfl⟩]
    exact measure_singleton 0
  have hae : E ∈ ae (uniformSingleJumpLaw : Measure (D 1 ℝ)) := by
    rw [uniformSingleJumpLaw_toMeasure]
    apply (ae_map_iff measurable_singleJumpBridge.aemeasurable hmE).mpr
    filter_upwards [hpos] with s hs
    let N : ℕ := k + 2
    have hN : (2 : ℝ) ≤ (N : ℝ) := by dsimp [N]; exact_mod_cast Nat.le_add_left 2 k
    have hN0 : 0 < (N : ℝ) := by linarith
    let z := (s : ℝ) * N
    let m := ⌈z⌉₊
    have hz0 : 0 < z := mul_pos hs hN0
    have hzN : z ≤ (N : ℝ) := mul_le_of_le_one_left hN0.le s.2.2
    have hm : 1 ≤ m := Nat.ceil_pos.mpr hz0
    have hmN : m ≤ N := Nat.ceil_le.mpr hzN
    let j : Fin N := ⟨m - 1, by omega⟩
    have hj : (j : ℝ) = (m : ℝ) - 1 := by
      change (↑(m - 1) : ℝ) = _
      rw [Nat.cast_sub hm, Nat.cast_one]
    have hsStart : ¬ s ≤ blockStart N j := by
      change ¬ (s : ℝ) ≤ (j : ℝ) / N
      apply not_le.mpr ((div_lt_iff₀ hN0).mpr _)
      rw [hj]
      linarith [Nat.ceil_lt_add_one hz0.le]
    have hsEnd : s ≤ blockTime N j (blockEnd N) := by
      change (s : ℝ) ≤ (j : ℝ) / N + 1 / N
      rw [← add_div, le_div_iff₀ hN0, hj]
      linarith [Nat.le_ceil z]
    have hinc : gridIncrement (singleJumpBridge s) N j = 1 - 1 / (N : ℝ) := by
      simp only [gridIncrement, recenteredBlocks, singleJumpBridge_apply, hsStart, hsEnd,
        ite_false, ite_true, blockTime_coe, blockStart_coe]
      change _ - ((j : ℝ) / N + 1 / N) - (0 - (j : ℝ) / N) = _
      ring
    obtain ⟨I, hI⟩ := exists_ne j
    refine ⟨I, le_trans ?_ (Finset.single_le_sum
      (f := fun i => (gridIncrement (singleJumpBridge s) N i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨Ne.symm hI, Finset.mem_univ j⟩))⟩
    rw [hinc]
    have hhalf : (1 : ℝ) / N ≤ 1 / 2 := (div_le_iff₀ hN0).mpr (by linarith)
    calc
      (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
      _ ≤ _ := (sq_le_sq₀ (by norm_num) (by linarith)).mpr (by linarith)
  have hE := (mem_ae_iff_prob_eq_one hmE).mp hae
  change ((uniformSingleJumpLaw : Measure (D 1 ℝ)) E).toReal = 1
  simp [hE]

/-- Midpoint physical-time increments are `[1/2,-1/2]`. -/
private theorem twoBlock_gridIncrements :
    let s : unitInterval := ⟨1 / 2, by norm_num⟩
    gridIncrement (singleJumpBridge s) 2 0 = 1 / 2 ∧
      gridIncrement (singleJumpBridge s) 2 1 = -1 / 2 := by
  dsimp
  have hs0 : (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 0 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num at hv
  have hs1 : (⟨1 / 2, by norm_num⟩ : unitInterval) ≤ 1 := by
    change (1 / 2 : ℝ) ≤ 1
    norm_num
  have hslt : (⟨1 / 2, by norm_num⟩ : unitInterval) < 1 := by
    change (1 / 2 : ℝ) < 1
    norm_num
  constructor <;>
    norm_num [hs0, hs1, hslt, gridIncrement, recenteredBlocks, blockEnd, blockTime, blockStart,
      singleJumpBridge_apply]

/-- Swapping the midpoint path's physical blocks exchanges endpoint values to `[-1/2,1/2]`. -/
private theorem twoBlock_permuteBlocks :
    let s : unitInterval := ⟨1 / 2, by norm_num⟩
    permuteBlocks (Equiv.swap 0 1) (recenteredBlocks (singleJumpBridge s) 2) 0
        (blockEnd 2) = -1 / 2 ∧
      permuteBlocks (Equiv.swap 0 1) (recenteredBlocks (singleJumpBridge s) 2) 1
        (blockEnd 2) = 1 / 2 := by
  dsimp
  have hs0 : (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 0 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num at hv
  have hs1 : (⟨1 / 2, by norm_num⟩ : unitInterval) ≤ 1 := by
    change (1 / 2 : ℝ) ≤ 1
    norm_num
  have hslt : (⟨1 / 2, by norm_num⟩ : unitInterval) < 1 := by
    change (1 / 2 : ℝ) < 1
    norm_num
  constructor <;>
    norm_num [hs0, hs1, hslt, permuteBlocks, recenteredBlocks, blockEnd, blockTime, blockStart,
      singleJumpBridge_apply]

/-- Deleting the jump-bearing midpoint block zero leaves residual squared mass `1/4`. -/
private theorem twoBlock_residualSquareSum :
    let s : unitInterval := ⟨1 / 2, by norm_num⟩
    residualSquareSum (singleJumpBridge s) (0 : Fin 2) = 1 / 4 := by
  dsimp
  have hs0 : (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 0 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num at hv
  have hs1 : (⟨1 / 2, by norm_num⟩ : unitInterval) ≤ 1 := by
    change (1 / 2 : ℝ) ≤ 1
    norm_num
  have hslt : (⟨1 / 2, by norm_num⟩ : unitInterval) < 1 := by
    change (1 / 2 : ℝ) < 1
    norm_num
  norm_num [hs0, hs1, hslt, residualSquareSum, gridIncrement, recenteredBlocks, blockEnd,
    blockTime, blockStart, singleJumpBridge_apply]

/-- Terminal jump regression: physical-time blocks see `s=1`, giving increments `[-1/2,1/2]`. -/
private theorem twoBlock_terminalJump_gridIncrements :
    gridIncrement (singleJumpBridge 1) 2 0 = -1 / 2 ∧
      gridIncrement (singleJumpBridge 1) 2 1 = 1 / 2 := by
  have hmid : (⟨1 / 2, by norm_num⟩ : unitInterval) < 1 := by
    change (1 / 2 : ℝ) < 1
    norm_num
  constructor <;>
    norm_num [hmid, gridIncrement, recenteredBlocks, blockEnd, blockTime, blockStart,
      singleJumpBridge_apply]

end BGW.Skorokhod
