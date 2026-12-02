/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.StableBridgeUniformMinimumGrid
public import BGW.Skorokhod.ExchangeableBlockBridge
public import BGW.StableTrees.BridgeProjectiveClose

/-! # Whole-block exchangeability for stable bridges -/

noncomputable section

open BGW.Skorokhod BGW.StableTrees MeasureTheory Filter Set Topology
open scoped BigOperators Topology

namespace BGW.Looptrees.ParameterOneAuxBlocks

private theorem bridge_gridIncr_perm_fixing_last {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (M : ℕ) (π : Equiv.Perm (Fin (M + 1))) (hπ : π (Fin.last M) = Fin.last M) :
    (stableBridgeLaw θ : Measure (D 1 ℝ)).map (fun f i => gridIncr M f (π i)) =
      (stableBridgeLaw θ : Measure (D 1 ℝ)).map (gridIncr M) := by
  let e := finSuccAboveEquiv (Fin.last M)
  let p := π.subtypeEquiv (p := fun i => i ≠ Fin.last M) (q := fun i => i ≠ Fin.last M)
    fun i => not_congr ⟨fun hi => hi ▸ hπ, fun hi => π.injective (hi.trans hπ.symm)⟩
  let σ := e.trans (p.trans e.symm)
  have hcast (i : Fin M) : (σ i).castSucc = π i.castSucc := by
    have he (j : Fin M) : (e j).val = j.castSucc := by
      change (Fin.last M).succAbove j = j.castSucc
      rw [Fin.succAbove_last]
    rw [← he]
    change (e (e.symm (p (e i)))).val = _
    simp [p, he]
  let R (x : Fin M → ℝ) (i : Fin (M + 1)) : ℝ :=
    Fin.lastCases (-(∑ j, x j)) x i
  have hR : Measurable R := by
    apply Measurable.of_eval
    intro i
    cases i using Fin.lastCases with
    | last =>
        simpa only [R, Fin.lastCases_last, Function.comp_def] using
          measurable_neg.comp (Finset.measurable_sum Finset.univ fun j _ => measurable_pi_apply j)
    | cast i => simpa only [R, Fin.lastCases_castSucc] using measurable_pi_apply i
  have hrec (x : Fin (M + 1) → ℝ) (hx : ∑ i, x i = 0) :
      R (fun j => x j.castSucc) = x := by
    funext i
    cases i using Fin.lastCases with
    | last =>
        rw [Fin.sum_univ_castSucc] at hx
        simp only [R, Fin.lastCases_last]
        linarith
    | cast i => simp [R]
  let P (f : D 1 ℝ) (i : Fin M) := gridIncr M f i.castSucc
  let Q (f : D 1 ℝ) (i : Fin M) := gridIncr M f (σ i).castSucc
  have hP : Measurable P := Measurable.of_eval fun i =>
    (measurable_pi_apply i.castSucc).comp (measurable_gridIncr M)
  have hQ : Measurable Q := Measurable.of_eval fun i =>
    (measurable_pi_apply (σ i).castSucc).comp (measurable_gridIncr M)
  have hprefix : (stableBridgeLaw θ : Measure (D 1 ℝ)).map Q =
      (stableBridgeLaw θ : Measure (D 1 ℝ)).map P := by
    by_cases hM : 0 < M
    · exact bridge_first_gridIncr_perm hθ M hM σ
    · have hPQ : Q = P := by
        funext f i
        exact (hM (Nat.zero_lt_of_lt i.isLt)).elim
      rw [hPQ]
  have hleft : (fun f i => gridIncr M f (π i)) =ᵐ[
      (stableBridgeLaw θ : Measure (D 1 ℝ))] R ∘ Q := by
    filter_upwards [stableBridgeLaw_ae_sum_gridIncr hθ M] with f hf
    have hsum : (∑ i, gridIncr M f (π i)) = 0 :=
      (Equiv.sum_comp π (gridIncr M f)).trans hf
    have hq : Q f = fun i => gridIncr M f (π i.castSucc) := by
      funext i
      exact congrArg (gridIncr M f) (hcast i)
    change _ = R (Q f)
    rw [hq, hrec _ hsum]
  have hright : gridIncr M =ᵐ[(stableBridgeLaw θ : Measure (D 1 ℝ))] R ∘ P := by
    filter_upwards [stableBridgeLaw_ae_sum_gridIncr hθ M] with f hf
    exact (hrec _ hf).symm
  rw [Measure.map_congr hleft, Measure.map_congr hright, ← Measure.map_map hR hQ,
    ← Measure.map_map hR hP, hprefix]

private theorem bridge_gridIncr_perm {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (M : ℕ) (π : Equiv.Perm (Fin (M + 1))) :
    (stableBridgeLaw θ : Measure (D 1 ℝ)).map (fun f i => gridIncr M f (π i)) =
      (stableBridgeLaw θ : Measure (D 1 ℝ)).map (gridIncr M) := by
  let k := Fin.last M - π (Fin.last M)
  let σ := π.trans (Equiv.addRight k)
  have hσ : σ (Fin.last M) = Fin.last M := by
    change π (Fin.last M) + (Fin.last M - π (Fin.last M)) = _
    abel
  let P (x : Fin (M + 1) → ℝ) (i : Fin (M + 1)) := x (σ i)
  have hP : Measurable P := Measurable.of_eval fun i => measurable_pi_apply (σ i)
  have hshift : Measurable (fun (f : D 1 ℝ) i => gridIncr M f (i + -k)) :=
    Measurable.of_eval fun i => (measurable_pi_apply (i + -k)).comp (measurable_gridIncr M)
  have heq : (fun (f : D 1 ℝ) i => gridIncr M f (π i)) =
      P ∘ (fun f i => gridIncr M f (i + -k)) := by
    funext f i
    change gridIncr M f (π i) = gridIncr M f (π i + k + -k)
    rw [add_neg_cancel_right]
  rw [heq, ← Measure.map_map hP hshift, bridge_gridIncr_cyclic hθ M (-k),
    Measure.map_map hP (measurable_gridIncr M)]
  exact bridge_gridIncr_perm_fixing_last hθ M σ hσ

/-- Global time at normalized local time `t`, including the right endpoint. -/
private def normalizedBlockTime {n : ℕ} (i : Fin n) (t : unitInterval) : unitInterval :=
  ⟨((i : ℝ) + (t : ℝ)) / n,
    div_nonneg (add_nonneg (Nat.cast_nonneg _) t.2.1) (Nat.cast_nonneg _), by
    apply (div_le_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt))).mpr
    have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    change (i.val : ℝ) + (t : ℝ) ≤ n
    linarith [t.2.2]⟩

private theorem continuous_normalizedBlockTime {n : ℕ} (i : Fin n) :
    Continuous (normalizedBlockTime i) :=
  ((continuous_const.add continuous_subtype_val).div_const _).subtype_mk _

private theorem strictMono_normalizedBlockTime {n : ℕ} (i : Fin n) :
    StrictMono (normalizedBlockTime i) := by
  intro s t h
  change ((i : ℝ) + (s : ℝ)) / n < ((i : ℝ) + (t : ℝ)) / n
  apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt))
  linarith [show (s : ℝ) < (t : ℝ) from h]

/-- The shuffled vector of recentered blocks as a càdlàg path in a finite product. -/
private def recenteredBlockPath {n : ℕ} (π : Equiv.Perm (Fin n)) (b : D 1 ℝ) :
    D 1 (Fin n → ℝ) where
  toFun t i := b (normalizedBlockTime (π i) t) - b (normalizedBlockTime (π i) 0)
  isCadlag' := by
    have hr (j : Fin n) (t : unitInterval) :
        Tendsto (normalizedBlockTime j) (𝓝[>] t) (𝓝[>] normalizedBlockTime j t) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_normalizedBlockTime j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          Eventually.mono self_mem_nhdsWithin fun _ hs => strictMono_normalizedBlockTime j hs⟩
    have hl (j : Fin n) (t : unitInterval) :
        Tendsto (normalizedBlockTime j) (𝓝[<] t) (𝓝[<] normalizedBlockTime j t) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_normalizedBlockTime j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          Eventually.mono self_mem_nhdsWithin fun _ hs => strictMono_normalizedBlockTime j hs⟩
    constructor
    · intro t
      apply tendsto_pi_nhds.mpr
      intro i
      exact (((isCadlag b).isRightContinuous _).tendsto.comp (hr (π i) t)).sub
        tendsto_const_nhds
    · intro t
      choose l hl' using fun i : Fin n =>
        (isCadlag b).tendsto_nhdsLT (normalizedBlockTime (π i) t)
      refine ⟨fun i => l i - b (normalizedBlockTime (π i) 0), tendsto_pi_nhds.mpr ?_⟩
      exact fun i => ((hl' i).comp (hl (π i) t)).sub tendsto_const_nhds

private theorem measurable_recenteredBlockPath {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Measurable (recenteredBlockPath π) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (recenteredBlockPath π) (inferInstance :
    MeasurableSpace (D 1 (Fin n → ℝ))) ≤ _
  rw [measurableSpace_eq_iSup_comap_eval (T := 1) (E := Fin n → ℝ) (S := univ)
    dense_univ zero_le_one (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  exact (Measurable.of_eval fun i : Fin n =>
    (measurable_eval (normalizedBlockTime (π i) t)).sub
      (measurable_eval (normalizedBlockTime (π i) 0))).comap_le

private def rationalBlockTimes : Set unitInterval := {t | ∃ q : ℚ, (q : ℝ) = (t : ℝ)}

private theorem dense_rationalBlockTimes : Dense rationalBlockTimes := by
  let : Nontrivial unitInterval := ⟨⟨0, 1, by norm_num⟩⟩
  apply dense_iff_exists_between.mpr
  intro a b hab
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
  exact ⟨⟨q, a.2.1.trans haq.le, hqb.le.trans b.2.2⟩, ⟨q, rfl⟩, haq, hqb⟩

private theorem common_grid (s : Finset unitInterval)
    (hs : (↑s : Set unitInterval) ⊆ rationalBlockTimes) :
    ∃ (m : ℕ) (k : s → ℕ), 0 < m ∧ ∀ t : s, k t ≤ m ∧
      (t.val : ℝ) = (k t : ℝ) / m := by
  classical
  choose q hq using fun t : s => hs t.property
  let m := ∏ t : s, (q t).den
  have hm : 0 < m := Finset.prod_pos fun t _ => (q t).den_pos
  have hd (t : s) : (q t).den ∣ m :=
    Finset.dvd_prod_of_mem (fun v => (q v).den) (Finset.mem_univ t)
  choose c hc using hd
  let k (t : s) := (q t).num.toNat * c t
  refine ⟨m, k, hm, fun t => ?_⟩
  have hnonneg : 0 ≤ q t := by
    exact_mod_cast (show 0 ≤ (q t : ℝ) from hq t ▸ t.val.2.1)
  have hnum : (0 : ℤ) ≤ (q t).num := Rat.num_nonneg.mpr hnonneg
  have hnumcast : ((q t).num.toNat : ℝ) = ((q t).num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  have hcpos : 0 < c t := by
    apply Nat.pos_of_ne_zero
    intro h
    simp [hc t, h] at hm
  have heq : (t.val : ℝ) = (k t : ℝ) / m := by
    rw [← hq t, Rat.cast_def, hc t]
    simp only [k, Nat.cast_mul, hnumcast]
    field_simp
  refine ⟨?_, heq⟩
  have hkm := (div_le_one (Nat.cast_pos.mpr hm)).mp (heq ▸ t.val.2.2)
  exact_mod_cast hkm

/-- The fine-grid increment indexed by block and position in the block. -/
private def refinementIndex {n m M : ℕ} (h : n * m = M + 1) :
    Fin n × Fin m ≃ Fin (M + 1) :=
  finProdFinEquiv.trans (finCongr h)

private theorem normalizedBlockTime_eq_gridTime {n m M : ℕ} (h : n * m = M + 1)
    (hm : 0 < m) (i : Fin n) (t : unitInterval) {k : ℕ} (hk : k ≤ m)
    (ht : (t : ℝ) = (k : ℝ) / m) :
    normalizedBlockTime i t = gridTime M (m * i.val + k) := by
  have hi : m * i.val + k ≤ M + 1 := by
    calc
      m * i.val + k ≤ m * i.val + m := Nat.add_le_add_left hk _
      _ = (i.val + 1) * m := by ring
      _ ≤ n * m := Nat.mul_le_mul_right _ i.isLt
      _ = M + 1 := h
  have hmul : (n : ℝ) * m = M + 1 := by exact_mod_cast h
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  apply Subtype.ext
  rw [gridTime_coe M _ hi]
  change ((i.val : ℝ) + (t : ℝ)) / n = ((m * i.val + k : ℕ) : ℝ) / (M + 1)
  push_cast
  rw [ht, ← hmul]
  field_simp

private def blockPrefixSum {n m M : ℕ} (h : n * m = M + 1) (x : Fin (M + 1) → ℝ)
    (i : Fin n) (k : ℕ) (hk : k ≤ m) : ℝ :=
  ∑ j : Fin k, x (refinementIndex h (i, j.castLE hk))

private theorem blockPrefixSum_gridIncr {n m M : ℕ} (h : n * m = M + 1)
    (b : D 1 ℝ) (i : Fin n) (k : ℕ) (hk : k ≤ m) :
    blockPrefixSum h (gridIncr M b) i k hk =
      b (gridTime M (m * i.val + k)) - b (gridTime M (m * i.val)) := by
  induction k with
  | zero => simp [blockPrefixSum]
  | succ k ih =>
      rw [blockPrefixSum, Fin.sum_univ_castSucc]
      have hsum : (∑ j : Fin k,
          gridIncr M b (refinementIndex h (i, j.castSucc.castLE hk))) =
          blockPrefixSum h (gridIncr M b) i k (by omega) := by
        rfl
      rw [hsum, ih (by omega)]
      have hindex : (refinementIndex h (i, (Fin.last k).castLE hk)).val = k + m * i.val := rfl
      unfold gridIncr
      rw [hindex, Nat.add_comm k (m * i.val), Nat.add_assoc]
      ring

private theorem map_recenteredBlockPath_perm {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (stableBridgeLaw θ).map (recenteredBlockPath π) =
      (stableBridgeLaw θ).map (recenteredBlockPath (Equiv.refl _)) := by
  classical
  by_cases hn : n = 0
  · subst n
    have h : π = Equiv.refl _ := by ext i; exact Fin.elim0 i
    rw [h]
  apply ext_of_finiteDimensional (S := rationalBlockTimes)
    dense_rationalBlockTimes zero_le_one ⟨1, by norm_num⟩
  intro s hs
  obtain ⟨m, k, hm, hkt⟩ := common_grid s hs
  let M := n * m - 1
  have hnm : n * m = M + 1 := by
    have hpos := Nat.mul_pos (Nat.pos_of_ne_zero hn) hm
    dsimp [M]
    omega
  let e := refinementIndex hnm
  let σ := e.symm.trans ((Equiv.prodCongr π (Equiv.refl _)).trans e)
  let F (x : Fin (M + 1) → ℝ) (t : s) (i : Fin n) :=
    blockPrefixSum hnm x i (k t) (hkt t).1
  have hF : Measurable F := Measurable.of_eval fun t => Measurable.of_eval fun i =>
    Finset.measurable_sum _ fun _ _ => measurable_pi_apply _
  let J (f : D 1 (Fin n → ℝ)) (t : s) := f t.val
  have hJ : Measurable J := Measurable.of_eval fun t => measurable_eval t.val
  have hgrid (b : D 1 ℝ) (i : Fin n) (t : s) :
      blockPrefixSum hnm (gridIncr M b) i (k t) (hkt t).1 =
        b (normalizedBlockTime i t.val) - b (normalizedBlockTime i 0) := by
    rw [blockPrefixSum_gridIncr,
      normalizedBlockTime_eq_gridTime hnm hm i t.val (hkt t).1 (hkt t).2,
      normalizedBlockTime_eq_gridTime hnm hm i 0 (Nat.zero_le m) (by simp), Nat.add_zero]
  have hperm (b : D 1 ℝ) :
      J (recenteredBlockPath π b) = F (fun j => gridIncr M b (σ j)) := by
    funext t i
    change _ = ∑ j : Fin (k t), gridIncr M b (σ (e (i, j.castLE (hkt t).1)))
    simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
    exact (hgrid b (π i) t).symm
  have hid (b : D 1 ℝ) :
      J (recenteredBlockPath (Equiv.refl _) b) = F (gridIncr M b) := by
    funext t i
    exact (hgrid b i t).symm
  have hσ : Measurable (fun b i => gridIncr M b (σ i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply (σ i)).comp (measurable_gridIncr M)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hJ (measurable_recenteredBlockPath π),
    Measure.map_map hJ (measurable_recenteredBlockPath (Equiv.refl _))]
  rw [show J ∘ recenteredBlockPath π = F ∘ (fun b i => gridIncr M b (σ i)) from funext hperm,
    show J ∘ recenteredBlockPath (Equiv.refl _) = F ∘ gridIncr M from funext hid,
    ← Measure.map_map hF hσ, ← Measure.map_map hF (measurable_gridIncr M),
    bridge_gridIncr_perm hθ M σ]

/-- Exchangeability survives restriction or a common change of local observation times. -/
private theorem stableBridgeLaw_recenteredBlocks_perm {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {n : ℕ} (π : Equiv.Perm (Fin n)) {ι : Type*} (τ : ι → unitInterval) :
    (((stableBridgeLaw θ).map (fun b i t =>
      b (normalizedBlockTime i (τ t)) - b (normalizedBlockTime i 0))).map
        (fun x i t => x (π i) t)) =
      (stableBridgeLaw θ).map (fun b i t =>
        b (normalizedBlockTime i (τ t)) - b (normalizedBlockTime i 0)) := by
  let J (f : D 1 (Fin n → ℝ)) : Fin n → ι → ℝ := fun i t => f (τ t) i
  have hJ : Measurable J := Measurable.of_eval fun i => Measurable.of_eval fun t =>
    (measurable_pi_apply i).comp (measurable_eval (τ t))
  have hp : Measurable (fun (x : Fin n → ι → ℝ) i t => x (π i) t) :=
    Measurable.of_eval fun i => Measurable.of_eval fun t =>
      (measurable_pi_apply t).comp (measurable_pi_apply (π i))
  have h₁ := measurable_recenteredBlockPath (Equiv.refl (Fin n))
  have h₂ := measurable_recenteredBlockPath π
  have heq := congrArg (fun μ : ProbabilityMeasure (D 1 (Fin n → ℝ)) =>
    (μ : Measure (D 1 (Fin n → ℝ))).map J) (map_recenteredBlockPath_perm hθ π)
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hJ h₁, Measure.map_map hJ h₂]
    at heq
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [show (fun (b : D 1 ℝ) i t => b (normalizedBlockTime i (τ t)) -
        b (normalizedBlockTime i 0)) = J ∘ recenteredBlockPath (Equiv.refl _) from rfl,
    Measure.map_map hp (hJ.comp h₁)]
  exact heq

/-- The draft's displayed block observations, with its local-time argument inside the division. -/
private def draftRecenteredBlocks (b : D 1 ℝ) (n : ℕ) :
    Fin n → Set.Icc (0 : ℝ) (1 / n) → ℝ := fun i t =>
  b ⟨min 1 (((i : ℝ) + (t : ℝ)) / n), le_min zero_le_one
    (div_nonneg (add_nonneg (Nat.cast_nonneg _) t.2.1) (Nat.cast_nonneg _)), min_le_left _ _⟩ -
  b ⟨min 1 ((i : ℝ) / n), le_min zero_le_one
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), min_le_left _ _⟩

private theorem stableBridgeLaw_draftRecenteredBlocks_perm {θ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (((stableBridgeLaw θ).map (fun b => draftRecenteredBlocks b n)).map
      (fun x i t => x (π i) t)) =
        (stableBridgeLaw θ).map (fun b => draftRecenteredBlocks b n) := by
  let τ (t : Set.Icc (0 : ℝ) (1 / n)) : unitInterval :=
    projIcc 0 1 zero_le_one t.val
  have heq : (fun b => draftRecenteredBlocks b n) = fun (b : D 1 ℝ) i t =>
      b (normalizedBlockTime i (τ t)) - b (normalizedBlockTime i 0) := by
    funext b i t
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    have ht : (t : ℝ) ≤ 1 :=
      t.2.2.trans (div_le_one (zero_lt_one.trans_le hn) |>.mpr hn)
    have hτ : (τ t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨t.2.1, ht⟩)
    have hstart : ((i : ℝ) / n) ≤ 1 := by
      simpa [normalizedBlockTime] using (normalizedBlockTime i 0).2.2
    have hstop : (((i : ℝ) + (t : ℝ)) / n) ≤ 1 := by
      simpa only [normalizedBlockTime, hτ] using (normalizedBlockTime i (τ t)).2.2
    unfold draftRecenteredBlocks
    congr 1
    · congr 1
      exact Subtype.ext (by change min 1 _ = (_ + (τ t : ℝ)) / _; rw [hτ, min_eq_right hstop])
    · congr 1
      exact Subtype.ext (by
        change min 1 ((i : ℝ) / n) = ((i : ℝ) + (0 : ℝ)) / n
        rw [add_zero, min_eq_right hstart])
  rw [heq]
  exact stableBridgeLaw_recenteredBlocks_perm hθ π τ

/-- Stable bridges have exchangeable whole recentered blocks in physical local time. -/
public theorem stableBridgeLaw_physicalRecenteredBlocks_perm {θ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (((stableBridgeLaw θ).map (fun b => recenteredBlocks b n)).map (permuteBlocks π)) =
      (stableBridgeLaw θ).map (fun b => recenteredBlocks b n) := by
  let τ (t : Set.Icc (0 : ℝ) (1 / n)) : unitInterval :=
    projIcc 0 1 zero_le_one ((n : ℝ) * (t : ℝ))
  have heq : (fun b => recenteredBlocks b n) = fun (b : D 1 ℝ) i t =>
      b (normalizedBlockTime i (τ t)) - b (normalizedBlockTime i 0) := by
    funext b i t
    have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
    have ht : (n : ℝ) * t.val ≤ 1 := by
      calc
        (n : ℝ) * t.val ≤ (n : ℝ) * (1 / n) := mul_le_mul_of_nonneg_left t.2.2 hn.le
        _ = 1 := mul_one_div_cancel hn.ne'
    have hτ : (τ t : ℝ) = (n : ℝ) * t.val :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨mul_nonneg hn.le t.2.1, ht⟩)
    have hstart : (normalizedBlockTime i 0 : ℝ) = (i : ℝ) / n := by
      change ((i : ℝ) + 0) / n = _
      rw [add_zero]
    have hstop : (normalizedBlockTime i (τ t) : ℝ) = (i : ℝ) / n + (t : ℝ) := by
      change ((i : ℝ) + (τ t : ℝ)) / n = _
      rw [hτ, add_div, mul_comm (n : ℝ), mul_div_cancel_right₀ _ hn.ne']
    unfold recenteredBlocks
    congr 1
    · congr 1
      exact Subtype.ext hstop.symm
    · congr 1
      exact Subtype.ext hstart.symm
  rw [heq]
  exact stableBridgeLaw_recenteredBlocks_perm hθ π τ

end BGW.Looptrees.ParameterOneAuxBlocks
