/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.Excursion
public import BGW.Probability.RandomWalk.NegativeDriftHittingTail

/-!
# Measurability helpers for the first-passage tree decoder

Finite-coordinate cylinders and the countable stopped-word decomposition. This module is private
to `BGW.Looptrees.TailTreeMaximum`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace BGW.Looptrees.TailTreeMaximumAux

open BGW BGW.Probability.RandomWalk

/-- A finite-prefix equality event is a measurable cylinder. -/
private theorem measurableSet_range_map_eq (k : ℕ) (xs : List ℤ) :
    MeasurableSet {ω : ℕ → ℤ | (List.range k).map ω = xs} := by
  by_cases hxlen : xs.length = k
  · have heq : {ω : ℕ → ℤ | (List.range k).map ω = xs} =
        Set.pi (Finset.range k) (fun i => {xs[i]?.getD 0}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_singleton_iff]
      constructor
      · intro h i hi
        have hik : i < k := Finset.mem_range.mp hi
        have hxi : i < xs.length := by omega
        have hg := congrArg (fun ys : List ℤ => ys[i]?) h
        simpa [List.getElem?_eq_getElem (by simp [hik] : i < ((List.range k).map ω).length),
          List.getElem?_eq_getElem hxi] using hg
      · intro hcoords
        apply List.ext_getElem (by simp [hxlen])
        intro i hi hj
        have hc := hcoords i (Finset.mem_range.mpr (by omega : i < k))
        simpa [List.getElem?_eq_getElem hj] using hc
    rw [heq]
    exact MeasurableSet.pi (Finset.range k).countable_toSet
      (fun _ _ => measurableSet_singleton _)
  · have heq : {ω : ℕ → ℤ | (List.range k).map ω = xs} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_map, List.length_range] at hlen
      exact hxlen hlen.symm
    rw [heq]
    exact MeasurableSet.empty

/-- The closed tail of an integer law has the same regular variation as its strict tail. -/
private theorem isRegVaryAtTop_closed_of_strict {T R : ℝ → ℝ} {ρ : ℝ}
    (hanti : Antitone T) (hTR : ∀ x, T x ≤ R x) (hRs : ∀ x, R x ≤ T (x - 1))
    (hreg : BGW.Analysis.RegularVariation.IsRegVaryAtTop T ρ)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < T x) :
    BGW.Analysis.RegularVariation.IsRegVaryAtTop R ρ := by
  intro c hc
  have hscale (d : ℝ) (hd : 0 < d) : Tendsto (fun x : ℝ => d * x) atTop atTop :=
    tendsto_id.const_mul_atTop hd
  have hpos' (d : ℝ) (hd : 0 < d) : ∀ᶠ x : ℝ in atTop, 0 < T (d * x) :=
    (hscale d hd).eventually hpos
  have hratio (d u : ℝ) (hd : 0 < d) (hu : 0 < u) :
      Tendsto (fun x : ℝ => T (d * x) / T (u * x)) atTop (𝓝 ((d / u) ^ ρ)) := by
    have he : d / u * u = d := div_mul_cancel₀ d hu.ne'
    simpa only [Function.comp_def, ← mul_assoc, he] using
      (hreg (d / u) (div_pos hd hu)).comp (hscale u hu)
  have hbelow (v : ℝ) (hv : 0 < v) (hv1 : v < 1) :
      ∀ᶠ x : ℝ in atTop, T (c * x) / T (v * x) ≤ R (c * x) / R x := by
    have hv0 : 0 < 1 - v := sub_pos.mpr hv1
    filter_upwards [hpos' c hc, hpos' 1 one_pos,
      eventually_ge_atTop (1 / (1 - v))] with x hTc hTx hx
    have hx' : 1 ≤ x * (1 - v) := (div_le_iff₀ hv0).mp hx
    have hvx : v * x ≤ x - 1 := by nlinarith
    have hRx : R x ≤ T (v * x) := (hRs x).trans (hanti hvx)
    have hTx' : 0 < T x := by simpa using hTx
    have hRxpos : 0 < R x := hTx'.trans_le (hTR x)
    exact div_le_div₀ (hTc.trans_le (hTR _)).le (hTR _) hRxpos hRx
  have habove (v : ℝ) (hv : 0 < v) (hv1 : v < 1) :
      ∀ᶠ x : ℝ in atTop, R (c * x) / R x ≤ T (c * v * x) / T x := by
    have hv0 : 0 < c * (1 - v) := mul_pos hc (sub_pos.mpr hv1)
    filter_upwards [hpos' 1 one_pos, hpos' (c * v) (mul_pos hc hv),
      eventually_ge_atTop (1 / (c * (1 - v)))] with x hTx hTcv hx
    have hx' : 1 ≤ x * (c * (1 - v)) := (div_le_iff₀ hv0).mp hx
    have hvx : c * v * x ≤ c * x - 1 := by nlinarith
    have hRc : R (c * x) ≤ T (c * v * x) := (hRs (c * x)).trans (hanti hvx)
    exact div_le_div₀ hTcv.le hRc (by simpa using hTx) (hTR x)
  rw [tendsto_order]
  constructor
  · intro a ha
    have hlim : Tendsto (fun v : ℝ => (c / v) ^ ρ) (𝓝 1) (𝓝 (c ^ ρ)) := by
      have hid : Tendsto (fun v : ℝ => v) (𝓝 1) (𝓝 1) := tendsto_id
      have hdiv : Tendsto (fun v : ℝ => c / v) (𝓝 1) (𝓝 c) := by
        have h := (tendsto_const_nhds (x := c)).div hid one_ne_zero
        have h' : Tendsto (fun v : ℝ => c / v) (𝓝 1) (𝓝 (c / 1)) := by
          apply h.congr'
          filter_upwards with v
          rfl
        simpa only [div_one] using h' 
      simpa using hdiv.rpow_const (p := ρ) (Or.inl hc.ne')
    have hev := (hlim.eventually_const_lt ha).and
      (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨l, u, hlu, hsub⟩ := hev.exists_Ioo_subset
    obtain ⟨v, hlv, hv1⟩ := exists_between hlu.1
    have hvall := hsub ⟨hlv, hv1.trans hlu.2⟩
    have hv : 0 < v := hvall.2
    have hl := (hratio c v hc hv).eventually_const_lt hvall.1
    filter_upwards [hl, hbelow v hv hv1] with x hx hle
    exact hx.trans_le hle
  · intro b hb
    have hlim : Tendsto (fun v : ℝ => (c * v) ^ ρ) (𝓝 1) (𝓝 (c ^ ρ)) := by
      have hid : Tendsto (fun v : ℝ => v) (𝓝 1) (𝓝 1) := tendsto_id
      have hmul : Tendsto (fun v : ℝ => c * v) (𝓝 1) (𝓝 c) := by
        simpa only [id_eq, mul_one] using (tendsto_const_nhds (x := c)).mul hid
      simpa using hmul.rpow_const (p := ρ) (Or.inl hc.ne')
    have hev := (hlim.eventually_lt_const hb).and
      (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨l, u, hlu, hsub⟩ := hev.exists_Ioo_subset
    obtain ⟨v, hlv, hv1⟩ := exists_between hlu.1
    have hvall := hsub ⟨hlv, hv1.trans hlu.2⟩
    have hv : 0 < v := hvall.2
    have hu := (hreg (c * v) (mul_pos hc hv)).eventually_lt_const hvall.1
    filter_upwards [hu, habove v hv hv1] with x hx hle
    exact hle.trans_lt hx

end BGW.Looptrees.TailTreeMaximumAux
