/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.ExcursionCoding
public import BGW.Skorokhod.JumpMatching
public import BGW.Looptrees.CodedDist
public import BGW.Looptrees.DiscreteCoding
public import BGW.Tree.Height
public import BGW.Skorokhod.VervaatStep
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Order.Interval.Set.OrderIso

/-!
# Generic estimates for ancestor matching

Finite summable-tail estimates, step-path left limits, cycle casts, and convergence of
interval infima under uniformly aligned càdlàg paths.
-/

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
open BGW.Skorokhod

namespace BGW.Looptrees.AncestorMatchingAux
open BGW.PlaneTree
open BGW.Looptrees

theorem leftLim_stepPath_of_mul_eq_nat (x : List ℤ) (B : ℝ) {N q : ℕ}
    (hN : 0 < N) (hq : 0 < q) (hNx : N = x.length) (t : unitInterval)
    (ht : (N : ℝ) * (t : ℝ) = q) :
    Function.leftLim (stepPath x B) t = ((x.take (q - 1)).sum : ℝ) / B := by
  have ht0 : t ≠ 0 := by
    intro h
    have hval : (t : ℝ) = 0 := congrArg Subtype.val h
    rw [hval, mul_zero] at ht
    have hq0 : q = 0 := by exact_mod_cast ht.symm
    omega
  have htpos : (0 : unitInterval) < t := bot_lt_iff_ne_bot.mpr ht0
  have hnebot : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
  apply leftLim_eq_of_tendsto (h := hnebot)
  change Tendsto (fun s : unitInterval =>
    ((x.take ⌊(x.length : ℝ) * (s : ℝ)⌋₊).sum : ℝ) / B) (𝓝[<] t)
    (𝓝 (((x.take (q - 1)).sum : ℝ) / B))
  have hm : Tendsto (fun s : unitInterval => (N : ℝ) * (s : ℝ)) (𝓝[<] t)
      (𝓝[<] ((N : ℝ) * (t : ℝ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_const.mul continuous_subtype_val).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_lt_mul_of_pos_left hs (Nat.cast_pos.mpr hN)
  have hfloor := (tendsto_floor_left_pure_ceil_sub_one ((N : ℝ) * (t : ℝ))).comp hm
  have hlim := (tendsto_pure_nhds
    (fun z : ℤ => ((x.take z.toNat).sum : ℝ) / B) (⌈(N : ℝ) * (t : ℝ)⌉ - 1)).comp hfloor
  have hqnat : ((q : ℤ) - 1).toNat = q - 1 := by omega
  simpa only [← hNx, Function.comp_def, Int.floor_toNat, ht, Int.ceil_natCast, hqnat,
    stepPath] using hlim


theorem cycleDist_cast (m x y : ℕ) (B : ℝ) (hB : 0 < B)
    (hx : x < m) (hy : y < m) :
    (cycleDist m x y : ℝ) / B = loopCircleDist ((m : ℝ) / B)
      ((x : ℝ) / B) ((y : ℝ) / B) := by
  have hd : Nat.dist x y ≤ m := by
    simp only [Nat.dist]
    omega
  have hdc : ((Nat.dist x y : ℕ) : ℝ) = |(x : ℝ) - (y : ℝ)| := by
    rcases le_total x y with hxy | hyx
    · rw [Nat.dist_eq_sub_of_le hxy, Nat.cast_sub hxy,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hxy))]
      ring
    · rw [Nat.dist_eq_sub_of_le_right hyx, Nat.cast_sub hyx,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hyx))]
  have hab : ((Nat.dist x y : ℕ) : ℝ) / B = |(x : ℝ) / B - (y : ℝ) / B| := by
    rw [hdc, ← sub_div, abs_div, abs_of_pos hB]
  have hsub : (((m - Nat.dist x y : ℕ) : ℝ) / B) =
      (m : ℝ) / B - |(x : ℝ) / B - (y : ℝ) / B| := by
    rw [Nat.cast_sub hd, sub_div, hab]
  simp only [cycleDist, Nat.cast_min, loopCircleDist]
  rw [← min_div_div_right hB.le, hab, hsub]

theorem ancestorCoord_lt (τ : PlaneTree) (k i : Fin τ.size) :
    ancestorCoord τ (τ.dfsEquiv k).1 (τ.dfsEquiv i).1 <
      childCount τ (τ.dfsEquiv k).1 + 1 := by
  by_cases ha : (τ.dfsEquiv k).1 <+: (τ.dfsEquiv i).1 ∧
      (τ.dfsEquiv k).1 ≠ (τ.dfsEquiv i).1
  · rcases ancestorCoord_mem_Icc τ (τ.dfsEquiv i).2 ha.1 ha.2 with ⟨hb1, hb2⟩
    omega
  · rw [ancestorCoord]
    split
    · next hcond => exact (ha hcond).elim
    · omega


theorem finite_gt_of_summable {α : Type*} (f : α → ℝ) (hf : Summable f)
    {η : ℝ} (hη : 0 < η) : {r | η < f r}.Finite := by
  have he := hf.tendsto_cofinite_zero.eventually (Iio_mem_nhds hη)
  have hle : {r | ¬ f r < η}.Finite := Filter.eventually_cofinite.mp he
  have hle' : {r | η ≤ f r}.Finite := by simpa only [not_lt] using hle
  apply hle'.subset
  intro r hr
  change η < f r at hr
  exact hr.le

theorem exists_coordinate_tail_bound {α : Type*} (f : α → ℝ) (hf : Summable f)
    (hf0 : ∀ r, 0 ≤ f r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → η < δ →
      (∑' r : α, if f r ≤ η then f r else 0) < ε := by
  obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hf.hasSum) ε hε
  let m := if h : F.Nonempty then F.inf' h (fun r => if 0 < f r then f r else 1) else 1
  have hm : 0 < m := by
    dsimp only [m]
    split
    · next hne =>
      apply (Finset.lt_inf'_iff hne).mpr
      intro r _
      split
      · assumption
      · exact zero_lt_one
    · exact zero_lt_one
  refine ⟨m / 2, half_pos hm, fun η hη hηm => ?_⟩
  have hFm : ∀ r ∈ F, 0 < f r → η < f r := by
    intro r hr hfr
    have hne : F.Nonempty := ⟨r, hr⟩
    have hmle : m ≤ f r := by
      simp only [m, hne, dite_true]
      have hle := Finset.inf'_le (fun r => if 0 < f r then f r else 1) hr
      simpa only [hfr, ↓reduceIte] using hle
    linarith
  let g := fun r => if f r ≤ η then f r else 0
  let out := fun r => if r ∈ F then 0 else f r
  have hg : Summable g := Summable.of_nonneg_of_le
    (fun r => by dsimp [g]; split <;> simp [hf0 r]) (fun r => by
      dsimp [g]
      split
      · exact le_rfl
      · exact hf0 r) hf
  have hout : Summable out := Summable.of_nonneg_of_le
    (fun r => by dsimp [out]; split <;> simp [hf0 r]) (fun r => by
      dsimp [out]
      split
      · exact hf0 r
      · exact le_rfl) hf
  have hgout : ∀ r, g r ≤ out r := by
    intro r
    by_cases hr : r ∈ F
    · by_cases hle : f r ≤ η
      · have hfz : f r = 0 := by
          apply le_antisymm _ (hf0 r)
          by_contra hpos
          have hfr : 0 < f r := lt_of_not_ge hpos
          have hlt := hFm r hr hfr
          exact (not_lt_of_ge hle) hlt
        simp [g, out, hr, hfz]
      · simp [g, out, hr, hle]
    · dsimp [g, out]
      simp only [hr, ↓reduceIte]
      split
      · exact le_rfl
      · exact hf0 r
  have hout_eq : (∑' r, out r) = ∑' r : {r // r ∉ F}, f r := by
    rw [show (∑' r : {r // r ∉ F}, f r) =
      ∑' r, ((F : Set α)ᶜ).indicator f r from tsum_subtype _ _]
    apply tsum_congr
    intro r
    by_cases hr : r ∈ F <;> simp [out, Set.indicator, hr]
  have hsum_le : (∑ r ∈ F, f r) ≤ ∑' r, f r :=
    hf.sum_le_tsum F (fun r _ => hf0 r)
  have hdist := hF F le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsum_le)] at hdist
  have hdecomp := hf.sum_add_tsum_subtype_compl F
  have htail : (∑' r : {r // r ∉ F}, f r) < ε := by linarith
  exact (hg.tsum_le_tsum hgout hout).trans_lt (hout_eq.trans_lt htail)


theorem intervalInf_abs_sub_le (u f : D 1 ℝ) (σ : TimeChange 1)
    {a b : unitInterval} (hab : a ≤ b) :
    |sInf ((fun s => u (σ s)) '' Icc a b) - sInf (f '' Icc a b)| ≤
      ⨆ s : unitInterval, |u (σ s) - f s| := by
  let E := ⨆ s : unitInterval, |u (σ s) - f s|
  have hE : BddAbove (Set.range fun s : unitInterval => |u (σ s) - f s|) := by
    simpa only [Real.dist_eq, abs_sub_comm] using bddAbove_range_dist f u σ
  have hsE (s : unitInterval) : |u (σ s) - f s| ≤ E := le_ciSup_of_le hE s le_rfl
  have hub : BddBelow ((fun s => u (σ s)) '' Icc a b) := by
    apply (isBounded_range u).bddBelow.mono
    rintro y ⟨s, _, rfl⟩
    exact ⟨σ s, rfl⟩
  have hfb : BddBelow (f '' Icc a b) := by
    apply (isBounded_range f).bddBelow.mono
    exact Set.image_subset_range _ _
  have hne : (Icc a b).Nonempty := nonempty_Icc.mpr hab
  change |sInf ((fun s => u (σ s)) '' Icc a b) - sInf (f '' Icc a b)| ≤ E
  apply abs_le.mpr
  constructor
  · have hhigh : sInf (f '' Icc a b) - E ≤ sInf ((fun s => u (σ s)) '' Icc a b) := by
      apply le_csInf (hne.image _)
      rintro y ⟨s, hs, rfl⟩
      have hm := csInf_le hfb ⟨s, hs, rfl⟩
      have he := hsE s
      linarith [abs_le.mp he]
    linarith
  · have hlow : sInf ((fun s => u (σ s)) '' Icc a b) - E ≤ sInf (f '' Icc a b) := by
      apply le_csInf (hne.image f)
      rintro y ⟨s, hs, rfl⟩
      have hm := csInf_le hub ⟨s, hs, rfl⟩
      have he := hsE s
      linarith [abs_le.mp he]
    linarith

theorem aligned_intervalInf_tendsto (u : ℕ → D 1 ℝ) (f : D 1 ℝ)
    (hf : IsLoopExcursion f) (σ : ℕ → TimeChange 1)
    (halign : JumpAligned u f σ) (q : ℕ → unitInterval) (r t : unitInterval)
    (hq : Tendsto q atTop (𝓝 t)) (hrq : ∀ᶠ n in atTop, r ≤ q n) :
    Tendsto (fun n => sInf ((fun s => u n (σ n s)) '' Icc r (q n))) atTop
      (𝓝 (excursionInf f r t)) := by
  have hct : Tendsto (fun n => sInf (f '' Icc r (q n))) atTop
      (𝓝 (excursionInf f r t)) := by
    have hrt : r ≤ t := le_of_tendsto_of_tendsto tendsto_const_nhds hq hrq
    exact (continuousOn_excursionInf_aux f hf r t hrt).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hq, hrq⟩)
  have hzero : Tendsto (fun n =>
      |sInf ((fun s => u n (σ n s)) '' Icc r (q n)) - sInf (f '' Icc r (q n))|)
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ halign.2
    filter_upwards [hrq] with n hn
    exact intervalInf_abs_sub_le _ _ _ hn
  have hdiff : Tendsto (fun n =>
      sInf ((fun s => u n (σ n s)) '' Icc r (q n)) - sInf (f '' Icc r (q n)))
      atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq, sub_zero] using hzero
  simpa only [sub_add_cancel, zero_add] using hdiff.add hct


theorem abs_loopCircleDist_sub_le (L a b c : ℝ) (hL : 0 ≤ L)
    (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) (hc : c ∈ Icc 0 L) :
    |loopCircleDist L a b - loopCircleDist L a c| ≤ |b - c| := by
  have hbc := loopCircleDist_laws L hL b c c hb hc hc
  have hab := loopCircleDist_laws L hL a b c ha hb hc
  have hac := loopCircleDist_laws L hL a c b ha hc hb
  have hcb : loopCircleDist L c b ≤ |b - c| := by
    rw [← hbc.2.2.1]
    exact hbc.2.2.2.2
  apply abs_le.mpr
  constructor <;> linarith [hab.2.2.2.1, hac.2.2.2.1, hbc.2.2.2.2]


end BGW.Looptrees.AncestorMatchingAux

namespace BGW.Looptrees.AncestorMatchingAux

/-- The left limit at the bottom of the unit interval. -/
theorem leftLim_at_zero (p : unitInterval → ℝ) : Function.leftLim p 0 = p 0 :=
  leftLim_eq_of_isBot (fun b => b.2.1)

/-- Left limits commute with time-change reparametrizations. -/
theorem leftLim_comp_timeChange (u : D 1 ℝ) (σ : TimeChange 1) (t : unitInterval) :
    Function.leftLim u (σ t) = Function.leftLim (fun s => u (σ s)) t := by
  by_cases ht : t = 0
  · subst t
    have hσ : σ (0 : unitInterval) = 0 := TimeChange.apply_zero σ zero_le_one
    simp only [leftLim_at_zero, hσ]
  · have ht0 : (0 : unitInterval) < t := bot_lt_iff_ne_bot.mpr ht
    have hnebot : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    symm
    apply leftLim_eq_of_tendsto (h := hnebot)
    apply ((isCadlag u).tendsto_nhdsLT_leftLim (σ t)).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨σ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact σ.strictMono hs

/-- The aligned left-limit error is bounded by the aligned value supremum. -/
theorem leftLim_aligned_abs_le (u f : D 1 ℝ) (σ : TimeChange 1) (t : unitInterval) :
    |Function.leftLim u (σ t) - Function.leftLim f t| ≤
      ⨆ s : unitInterval, |u (σ s) - f s| := by
  rw [leftLim_comp_timeChange]
  have hb : BddAbove (Set.range fun s : unitInterval => |u (σ s) - f s|) := by
    simpa only [Real.dist_eq, abs_sub_comm] using bddAbove_range_dist f u σ
  by_cases ht : t = 0
  · subst t
    have hσ : σ (0 : unitInterval) = 0 := TimeChange.apply_zero σ zero_le_one
    have hh := le_ciSup_of_le hb 0 le_rfl
    simpa only [leftLim_at_zero, hσ] using hh
  · have ht0 : (0 : unitInterval) < t := bot_lt_iff_ne_bot.mpr ht
    have hnebot : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    have hu : Tendsto (fun s => u (σ s)) (𝓝[<] t)
        (𝓝 (Function.leftLim (fun s => u (σ s)) t)) := by
      apply tendsto_leftLim_of_tendsto
      refine ⟨Function.leftLim u (σ t), ?_⟩
      apply ((isCadlag u).tendsto_nhdsLT_leftLim (σ t)).comp
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨σ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact σ.strictMono hs
    have hf := (isCadlag f).tendsto_nhdsLT_leftLim t
    apply le_of_tendsto (hx := hnebot) (hu.sub hf).abs
    exact Eventually.of_forall fun s => le_ciSup_of_le hb s le_rfl

/-- Signed jumps under one alignment differ by at most twice the value error. -/
theorem aligned_pathJump_abs_sub_le (u f : D 1 ℝ) (σ : TimeChange 1)
    (t : unitInterval) :
    |pathJump u (σ t) - pathJump f t| ≤
      2 * (⨆ s : unitInterval, |u (σ s) - f s|) := by
  have hb : BddAbove (Set.range fun s : unitInterval => |u (σ s) - f s|) := by
    simpa only [Real.dist_eq, abs_sub_comm] using bddAbove_range_dist f u σ
  have hv := le_ciSup_of_le hb t le_rfl
  have hl := leftLim_aligned_abs_le u f σ t
  calc
    |pathJump u (σ t) - pathJump f t| =
        |(u (σ t) - f t) - (Function.leftLim u (σ t) - Function.leftLim f t)| := by
      simp only [pathJump]
      ring_nf
    _ ≤ |u (σ t) - f t| + |Function.leftLim u (σ t) - Function.leftLim f t| :=
      abs_sub _ _
    _ ≤ 2 * (⨆ s : unitInterval, |u (σ s) - f s|) := by linarith

end BGW.Looptrees.AncestorMatchingAux
