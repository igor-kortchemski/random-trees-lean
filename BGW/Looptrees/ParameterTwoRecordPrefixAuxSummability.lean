/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.LadderJumpEstimate
import BGW.StableTrees.ExhaustionTransport

/-!
# Private summability of record increments

A finite-horizon Stieltjes measure bounds the sum of all jumps of the running supremum.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open BGW.Skorokhod BGW.StableTrees
open BGW.StableTrees.Exhaustion (jumpCover jumpCover_spec)

namespace BGW.Looptrees.LooptreeBrownianLimit.RecordPrefixAux

private noncomputable def supJump (f : DLoc) (T s : ℝ≥0) : ℝ :=
  if 0 < s ∧ s ≤ T then supRunning f s - Function.leftLim (supRunning f) s else 0

private theorem summable_supJump (f : DLoc) (T : ℝ≥0) : Summable (supJump f T) := by
  let F : StieltjesFunction ℝ≥0 := ⟨supRunning f, monotone_supRunning f, fun t =>
    continuousWithinAt_Ioi_iff_Ici.mp ((isCadlag_supRunning f).isRightContinuous t)⟩
  let μ := F.measure.restrict (Ioc 0 T)
  have hnonneg (s : ℝ≥0) : 0 ≤ supJump f T s := by
    by_cases hs : 0 < s ∧ s ≤ T
    · rw [supJump, ite_eq_left hs]
      exact sub_nonneg.mpr ((monotone_supRunning f).leftLim_le le_rfl)
    · rw [supJump, ite_eq_right hs]
  have hatom (s : ℝ≥0) : μ {s} = ENNReal.ofReal (supJump f T s) := by
    change F.measure.restrict (Ioc 0 T) {s} = _
    rw [Measure.restrict_apply (measurableSet_singleton s)]
    by_cases hs : 0 < s ∧ s ≤ T
    · rw [inter_eq_left.mpr (show ({s} : Set ℝ≥0) ⊆ Ioc 0 T from
        singleton_subset_iff.mpr hs), StieltjesFunction.measure_singleton,
        supJump, ite_eq_left hs]
    · have he : ({s} : Set ℝ≥0) ∩ Ioc 0 T = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_singleton_iff, mem_Ioc, mem_empty_iff_false,
          iff_false, not_and]
        rintro rfl
        exact fun h0 hT => hs ⟨h0, hT⟩
      rw [he, measure_empty, supJump, ite_eq_right hs, ENNReal.ofReal_zero]
  have hbound : (∑' s : ℝ≥0, ENNReal.ofReal (supJump f T s)) ≤
      ENNReal.ofReal (supRunning f T - supRunning f 0) := by
    have h := tsum_meas_le_meas_iUnion_of_disjoint μ (fun s : ℝ≥0 => measurableSet_singleton s)
      (fun i j hij => Set.disjoint_singleton.mpr hij)
    have htotal : μ univ = ENNReal.ofReal (supRunning f T - supRunning f 0) := by
      change F.measure.restrict (Ioc 0 T) univ = _
      rw [Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
    calc
      _ = ∑' s : ℝ≥0, μ {s} := by simp only [hatom]
      _ ≤ μ (⋃ s : ℝ≥0, {s}) := h
      _ ≤ μ univ := measure_mono (subset_univ _)
      _ = _ := htotal
  have hfin : (∑' s : ℝ≥0, ENNReal.ofReal (supJump f T s)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  simpa only [ENNReal.toReal_ofReal (hnonneg _)] using ENNReal.summable_toReal hfin

private theorem summable_recordIncrements (f : DLoc) (u : ℝ≥0) :
    Summable (fun s : {s : recordJumpSet f // (s : ℝ≥0) < u} =>
      supremumRecordIncrement f s.1) := by
  have h : Summable (fun s : {s : recordJumpSet f // (s : ℝ≥0) < u} =>
      supJump f u s.1.1) := (summable_supJump f u).comp_injective
    (i := fun s : {s : recordJumpSet f // (s : ℝ≥0) < u} => s.1.1)
    (fun a b hab => Subtype.ext (Subtype.ext hab))
  apply h.congr
  intro s
  have hs0 : 0 < (s.1 : ℝ≥0) := by
    rw [pos_iff_ne_zero]
    intro hz
    have hs := s.1.2
    rw [hz] at hs
    simp [recordJumpSet, supremumRecordIncrement, leftLim_eq_of_isBot isBot_zero] at hs
  rw [supJump, ite_eq_left ⟨hs0, s.2.le⟩]
  rfl


private theorem measurable_tsum_of_support_on_jumps {g : DLoc → ℝ≥0 → ℝ}
    (hg : Measurable (fun p : DLoc × ℝ≥0 => g p.1 p.2))
    (hsupp : ∀ f s, g f s ≠ 0 → 0 < s ∧ f.1 s ≠ Function.leftLim f.1 s) :
    Measurable fun f => ∑' s, g f s := by
  classical
  let first (n : ℕ) (f : DLoc) := jumpCover n f ≠ ⊤ ∧
    ∀ k < n, jumpCover k f ≠ jumpCover n f
  let τ (n : ℕ) (f : DLoc) := (jumpCover n f).untopD 0
  let E (n : ℕ) (f : DLoc) := if first n f then g f (τ n f) else 0
  have hE (n : ℕ) : Measurable (E n) := by
    have hmeas : MeasurableSet {f | first n f} := by
      have he : {f | first n f} = {f | jumpCover n f ≠ ⊤} ∩
          ⋂ k, ⋂ (_ : k < n), {f | jumpCover k f ≠ jumpCover n f} := by
        ext f
        simp [first]
      rw [he]
      exact ((jumpCover_spec.1 n) (measurableSet_singleton ⊤)).compl.inter
        (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
          (measurableSet_eq_fun (jumpCover_spec.1 k) (jumpCover_spec.1 n)).compl)
    have hτ : Measurable (τ n) := Measurable.untopD (0 : ℝ≥0) (jumpCover_spec.1 n)
    have hterm : Measurable (fun f : DLoc => g f (τ n f)) :=
      hg.comp (measurable_id.prodMk hτ)
    exact Measurable.ite hmeas hterm measurable_const
  have heq (f : DLoc) : (∑' n, E n f) = ∑' s, g f s := by
    let φ : Function.support (fun n => E n f) → ℝ≥0 := fun n => τ n f
    have hfirst (n : Function.support (fun n => E n f)) : first n f := by
      by_contra h
      exact n.2 (ite_eq_right h)
    have hcast (n : ℕ) (hn : jumpCover n f ≠ ⊤) :
        (τ n f : WithTop ℝ≥0) = jumpCover n f := by
      obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hn
      change (((jumpCover n f).untopD 0 : ℝ≥0) : WithTop ℝ≥0) = _
      rw [← hv, WithTop.untopD_coe]
    have hinj : Function.Injective φ := by
      intro n m h
      have hx : jumpCover n f = jumpCover m f := by
        rw [← hcast n (hfirst n).1, ← hcast m (hfirst m).1, show τ n f = τ m f from h]
      apply Subtype.ext
      rcases lt_trichotomy (n : ℕ) m with hn | hh | hm
      · exact ((hfirst m).2 n hn hx).elim
      · exact hh
      · exact ((hfirst n).2 m hm hx.symm).elim
    have hcover : Function.support (g f) ⊆ range φ := by
      intro s hs
      obtain ⟨hs0, hjump⟩ := hsupp f s hs
      obtain ⟨n₀, hn₀⟩ := jumpCover_spec.2.2 f s hs0 hjump
      let hex : ∃ n, jumpCover n f = (s : WithTop ℝ≥0) := ⟨n₀, hn₀⟩
      let n := Nat.find hex
      have hn : jumpCover n f = (s : WithTop ℝ≥0) := Nat.find_spec hex
      have hτ : τ n f = s := by
        dsimp only [τ]
        rw [hn, WithTop.untopD_coe]
      have hf : first n f := ⟨hn ▸ WithTop.coe_ne_top, fun k hk he =>
        Nat.find_min hex hk (he.trans hn)⟩
      have hval : E n f = g f s := by
        dsimp only [E]
        rw [ite_eq_left hf, hτ]
      refine ⟨⟨n, ?_⟩, hτ⟩
      change E n f ≠ 0
      rw [hval]
      exact hs
    exact (tsum_eq_tsum_of_ne_zero_bij φ hinj hcover (fun n => (ite_eq_left (hfirst n)).symm)).symm
  rw [← funext heq]
  exact Measurable.tsum hE

end BGW.Looptrees.LooptreeBrownianLimit.RecordPrefixAux
