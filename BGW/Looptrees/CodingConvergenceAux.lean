/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.Looptrees.AncestorMatching
public import BGW.Looptrees.DiscreteComparison
public import BGW.Looptrees.ExcursionQuotient
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Normalization for deterministic looptree convergence

This module derives the normalization and spectral properties of a Skorokhod
limit of normalized Łukasiewicz paths, matches the discrete and continuous
coding distances, and transfers the resulting convergence to the discrete
looptrees and their quotients.
-/

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
open BGW.Skorokhod

namespace BGW.Looptrees

open BGW.PlaneTree
open BGW.Looptrees.AncestorMatchingAux
open BGW.MetricMeasure GromovHausdorff

/-- Positive reciprocal scale used in every actual GH carrier;
[CurienKortchemski2014] l. 993–1000,1040–1044. -/
def reciprocalScale (B : ℝ) (hB : 0 < B) : Ioi (0 : ℝ) :=
  ⟨1 / B, one_div_pos.mpr hB⟩

private theorem stepPath_apply_zero (x : List ℤ) (B : ℝ) :
    stepPath x B 0 = 0 := by
  change ((x.take ⌊(x.length : ℝ) * (0 : ℝ)⌋₊).sum : ℝ) / B = 0
  simp

private theorem stepPath_apply_one (x : List ℤ) (B : ℝ) :
    stepPath x B 1 = (x.sum : ℝ) / B := by
  change ((x.take ⌊(x.length : ℝ) * (1 : ℝ)⌋₊).sum : ℝ) / B = _
  rw [mul_one, Nat.floor_natCast, List.take_length]

private theorem bddAbove_range_abs (u f : D 1 ℝ) (σ : TimeChange 1) :
    BddAbove (Set.range fun t : unitInterval => |u (σ t) - f t|) := by
  obtain ⟨Cu, hu⟩ := Metric.isBounded_range_iff.mp (isBounded_range u)
  obtain ⟨Cf, hf⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨Cu + dist (u 0) (f 0) + Cf, ?_⟩
  rintro x ⟨t, rfl⟩
  change |u (σ t) - f t| ≤ Cu + dist (u 0) (f 0) + Cf
  rw [← Real.dist_eq]
  calc
    dist (u (σ t)) (f t) ≤ dist (u (σ t)) (u 0) + dist (u 0) (f 0) +
        dist (f 0) (f t) := dist_triangle4 _ _ _ _
    _ ≤ Cu + dist (u 0) (f 0) + Cf := by
      gcongr
      · exact hu (σ t) 0
      · exact hf 0 t

private theorem aligned_eval_tendsto {u : ℕ → D 1 ℝ} {f : D 1 ℝ}
    {σ : ℕ → TimeChange 1} (h : JumpAligned u f σ) (t : unitInterval) :
    Tendsto (fun n => u n (σ n t)) atTop (𝓝 (f t)) := by
  have he : Tendsto (fun n => |u n (σ n t) - f t|) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) h.2
    exact le_ciSup_of_le (bddAbove_range_abs (u n) f (σ n)) t le_rfl
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq, sub_zero] using he)

private theorem terminal_tendsto {τ : ℕ → PlaneTree} {B : ℕ → ℝ}
    {f : D 1 ℝ} (hpath : Tendsto (fun n => stepPath (τ n).increments (B n))
      atTop (𝓝 f)) :
    Tendsto (fun n => (-1 : ℝ) / B n) atTop (𝓝 (f 1)) := by
  obtain ⟨σ, hσ⟩ := exists_jumpAligned hpath
  have h := aligned_eval_tendsto hσ (1 : unitInterval)
  convert h using 1
  ext n
  have htime : σ n (1 : unitInterval) = 1 := TimeChange.apply_top (σ n) zero_le_one
  rw [htime, stepPath_apply_one, PlaneTree.sum_increments]
  norm_num

private theorem initial_tendsto {τ : ℕ → PlaneTree} {B : ℕ → ℝ}
    {f : D 1 ℝ} (hpath : Tendsto (fun n => stepPath (τ n).increments (B n))
      atTop (𝓝 f)) : f 0 = 0 := by
  obtain ⟨σ, hσ⟩ := exists_jumpAligned hpath
  have h := aligned_eval_tendsto hσ (0 : unitInterval)
  have htime : ∀ n, σ n (0 : unitInterval) = 0 := fun n =>
    TimeChange.apply_zero (σ n) zero_le_one
  simp only [htime, stepPath_apply_zero] at h
  exact (tendsto_const_nhds_iff.mp h).symm

private theorem atTop_of_one_div_tendsto_zero {B : ℕ → ℝ} (hB : ∀ n, 0 < B n)
    (h : Tendsto (fun n => 1 / B n) atTop (𝓝 0)) : Tendsto B atTop atTop := by
  apply tendsto_atTop.2
  intro C
  have hC : 0 < max C 1 + 1 := by positivity
  filter_upwards [h.eventually (Iio_mem_nhds (show 0 < (max C 1 + 1)⁻¹ by positivity))]
    with n hn
  have hinv : 0 < (B n)⁻¹ := inv_pos.mpr (hB n)
  rw [one_div] at hn
  have hlt : max C 1 + 1 < B n := by
    exact (inv_lt_inv₀ (hB n) hC).mp hn
  exact (le_max_left C 1).trans (by linarith)

/-- Terminal zero forces B→∞; no height or exhaustion needed once
excursion endpoints are bundled. [CurienKortchemski2014] l. 1033. -/
theorem norming_tendsto_atTop (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (e : LoopExcursion)
    (hpath : Tendsto (fun n => stepPath (τ n).increments (B n)) atTop (𝓝 e.1)) :
    Tendsto B atTop atTop := by
  apply atTop_of_one_div_tendsto_zero hB
  have h := terminal_tendsto hpath
  rw [e.2.2.1] at h
  simpa only [neg_div, neg_neg, neg_zero] using h.neg

private theorem neg_length_le_sum {x : List ℤ} (hx : ∀ a ∈ x, -1 ≤ a) :
    -(x.length : ℤ) ≤ x.sum := by
  induction x with
  | nil => simp
  | cons a x ih =>
      simp only [List.length_cons, List.sum_cons, List.mem_cons] at *
      have ha := hx a (by simp)
      have hx' : ∀ b ∈ x, -1 ≤ b := fun b hb => hx b (by simp [hb])
      have hi := ih hx'
      push_cast
      omega

private theorem lukasiewicz_abs_le (τ : PlaneTree) {k : ℕ} (hk : k ≤ τ.size) :
    |(τ.lukasiewicz k : ℝ)| ≤ τ.size := by
  rw [← τ.length_increments] at hk
  have hnonneg : -(1 : ℤ) ≤ τ.lukasiewicz k := by
    by_cases hkt : k = τ.increments.length
    · rw [lukasiewicz, hkt, List.take_length, τ.sum_increments]
    · have h := τ.isTreeExcursion_increments.2.2 k (lt_of_le_of_ne hk hkt)
      change -(1 : ℤ) ≤ (τ.increments.take k).sum
      omega
  have hdrop : -((τ.increments.drop k).length : ℤ) ≤ (τ.increments.drop k).sum :=
    neg_length_le_sum (fun a ha => τ.neg_one_le_increment (List.mem_of_mem_drop ha))
  have hsplit : τ.lukasiewicz k + (τ.increments.drop k).sum = -1 := by
    rw [lukasiewicz, List.sum_take_add_sum_drop, τ.sum_increments]
  have hlen : (τ.increments.drop k).length = τ.increments.length - k :=
    List.length_drop
  have hupper : τ.lukasiewicz k ≤ (τ.increments.length : ℤ) := by
    rw [hlen] at hdrop
    omega
  have hsize : τ.increments.length = τ.size := τ.length_increments
  have hl : -(τ.size : ℤ) ≤ τ.lukasiewicz k :=
    (neg_le_neg (by exact_mod_cast τ.size_pos)).trans hnonneg
  have hu : τ.lukasiewicz k ≤ (τ.size : ℤ) := by
    rw [← hsize]
    exact hupper
  rw [abs_le]
  constructor
  · exact_mod_cast hl
  · exact_mod_cast hu

private theorem stepPath_abs_le (τ : PlaneTree) {B : ℝ} (hB : 0 < B)
    (t : unitInterval) : |stepPath τ.increments B t| ≤ (τ.size : ℝ) / B := by
  have hk : ⌊(τ.increments.length : ℝ) * (t : ℝ)⌋₊ ≤ τ.size := by
    rw [← τ.length_increments]
    exact Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) t.2.2)
  rw [show stepPath τ.increments B t =
    (τ.lukasiewicz ⌊(τ.increments.length : ℝ) * (t : ℝ)⌋₊ : ℝ) / B by rfl,
    abs_div, abs_of_pos hB]
  exact (div_le_div_iff_of_pos_right hB).mpr (lukasiewicz_abs_le τ hk)

private def zeroPath : D 1 ℝ := ⟨fun _ => 0, IsCadlag.const⟩

private theorem stepPath_dist_zero_le (τ : PlaneTree) {B : ℝ} (hB : 0 < B) :
    dist (stepPath τ.increments B) zeroPath ≤ (τ.size : ℝ) / B := by
  refine (dist_le_iSup_dist _ _).trans ?_
  refine csSup_le ⟨_, ⟨(0 : unitInterval), rfl⟩⟩ ?_
  rintro x ⟨t, rfl⟩
  change dist (stepPath τ.increments B t) 0 ≤ (τ.size : ℝ) / B
  rw [Real.dist_eq, sub_zero]
  exact stepPath_abs_le τ hB t

/-- Only nonzero limits force |τ_n|→∞; [CurienKortchemski2014] l. 1070–1075,
blueprint §5(7). Zero excursion deliberately excluded from this derived lemma. -/
theorem size_tendsto_atTop_of_nonzero (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (e : LoopExcursion) (hne : ∃ t, e.1 t ≠ 0)
    (hpath : Tendsto (fun n => stepPath (τ n).increments (B n)) atTop (𝓝 e.1)) :
    Tendsto (fun n => (τ n).size) atTop atTop := by
  have hBtop := norming_tendsto_atTop τ B hB e hpath
  by_contra htop
  simp only [tendsto_atTop_atTop, not_forall, not_exists, not_le] at htop
  obtain ⟨M, hM⟩ := htop
  have hfreq : ∃ᶠ n in atTop, (τ n).size < M := by
    rw [frequently_atTop']
    intro N
    obtain ⟨n, hnN, hnM⟩ := hM (N + 1)
    exact ⟨n, by omega, hnM⟩
  obtain ⟨φ, hφ, hφM⟩ := extraction_of_frequently_atTop hfreq
  have hBφ : Tendsto (fun n => B (φ n)) atTop atTop := hBtop.comp hφ.tendsto_atTop
  have hratio : Tendsto (fun n => ((τ (φ n)).size : ℝ) / B (φ n)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n => (B (φ n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hBφ
    have hlim : Tendsto (fun n => (M : ℝ) * (B (φ n))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (M : ℝ))).mul hinv
    apply squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (hB _).le)
      (fun n => ?_) (by simpa only [div_eq_mul_inv] using hlim)
    apply (div_le_div_iff_of_pos_right (hB _)).mpr
    show ((τ (φ n)).size : ℝ) ≤ (M : ℝ)
    exact_mod_cast (hφM n).le
  have hzero : Tendsto (fun n => stepPath (τ (φ n)).increments (B (φ n)))
      atTop (𝓝 zeroPath) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun n => dist_nonneg) (fun n => stepPath_dist_zero_le _ (hB _))
    simpa only [sub_zero] using hratio
  have heq : e.1 = zeroPath := tendsto_nhds_unique (hpath.comp hφ.tendsto_atTop) hzero
  obtain ⟨t, ht⟩ := hne
  exact ht (by rw [heq]; rfl)

private theorem excursionTotalCoord_nonneg_any (f : D 1 ℝ) (r t : unitInterval) :
    0 ≤ excursionTotalCoord f r t := by
  simp only [excursionTotalCoord]
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- Raw-limit endpoint and nonnegativity facts, derived BEFORE the
spectral assertion: exhaustion gives nonnegativity, terminal evaluation gives
f(1)≤0, hence f(1)=0. [CurienKortchemski2014] l. 1033,1113. -/
theorem raw_limit_endpoints_nonneg (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (f : D 1 ℝ)
    (hpath : Tendsto (fun n => stepPath (τ n).increments (B n)) atTop (𝓝 f))
    (hex : ExcursionExhaustion f) :
    f 0 = 0 ∧ f 1 = 0 ∧ (∀ t, 0 ≤ f t) ∧ Tendsto B atTop atTop := by
  have hn : ∀ t, 0 ≤ f t := by
    intro t
    exact (hex t).nonneg fun r => excursionTotalCoord_nonneg_any f r t
  have ht := terminal_tendsto hpath
  have hle : f 1 ≤ 0 := by
    apply le_of_tendsto ht
    filter_upwards [] with n
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (hB n).le
  have hf1 : f 1 = 0 := le_antisymm hle (hn 1)
  refine ⟨initial_tendsto hpath, hf1, hn, ?_⟩
  apply atTop_of_one_div_tendsto_zero hB
  rw [hf1] at ht
  simpa only [neg_div, neg_neg, neg_zero] using ht.neg

private theorem leftLim_stepPath_ceil (x : List ℤ) (B : ℝ) {t : unitInterval}
    (ht : t ≠ 0) : Function.leftLim (stepPath x B) t =
      ((x.take (⌈(x.length : ℝ) * (t : ℝ)⌉ - 1).toNat).sum : ℝ) / B := by
  by_cases hx : x.length = 0
  · have hxnil : x = [] := List.length_eq_zero_iff.mp hx
    subst x
    have ht0 : (0 : unitInterval) < t := bot_lt_iff_ne_bot.mpr ht
    have hnebot : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    apply leftLim_eq_of_tendsto (h := hnebot)
    simp [stepPath]
  have ht0 : (0 : unitInterval) < t := bot_lt_iff_ne_bot.mpr ht
  have hnebot : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  apply leftLim_eq_of_tendsto (h := hnebot)
  have hm : Tendsto (fun s : unitInterval => (x.length : ℝ) * (s : ℝ)) (𝓝[<] t)
      (𝓝[<] ((x.length : ℝ) * (t : ℝ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_const.mul continuous_subtype_val).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_lt_mul_of_pos_left hs (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx))
  have hfloor := (tendsto_floor_left_pure_ceil_sub_one
    ((x.length : ℝ) * (t : ℝ))).comp hm
  have hlim := (tendsto_pure_nhds
    (fun z : ℤ => ((x.take z.toNat).sum : ℝ) / B)
    (⌈(x.length : ℝ) * (t : ℝ)⌉ - 1)).comp hfloor
  change Tendsto (fun s : unitInterval =>
    ((x.take ⌊(x.length : ℝ) * (s : ℝ)⌋₊).sum : ℝ) / B) (𝓝[<] t)
    (𝓝 (((x.take (⌈(x.length : ℝ) * (t : ℝ)⌉ - 1).toNat).sum : ℝ) / B))
  simpa only [Function.comp_def, Int.floor_toNat] using hlim

private theorem find_vertexJumpTime (τ : PlaneTree) (B : ℝ) (t : unitInterval)
    (hj : pathJump (stepPath τ.increments B) t ≠ 0) :
    ∃ i : Fin τ.size, vertexJumpTime τ i = t := by
  have ht : t ≠ 0 := by
    intro h
    subst t
    apply hj
    simp only [pathJump, leftLim_at_zero, sub_self]
  by_cases hz : (τ.size : ℝ) * (t : ℝ) ∈ Set.range (fun q : ℤ => (q : ℝ))
  · obtain ⟨q, hq⟩ := hz
    change (q : ℝ) = (τ.size : ℝ) * (t : ℝ) at hq
    have hqnonneg : 0 ≤ q := by
      have hzreal : 0 ≤ (q : ℝ) := by
        rw [hq]
        exact mul_nonneg (Nat.cast_nonneg _) t.2.1
      exact_mod_cast hzreal
    have hqposZ : 0 < q := by
      apply lt_of_le_of_ne hqnonneg
      intro heq
      apply ht
      apply Subtype.ext
      have hs : (τ.size : ℝ) * (t : ℝ) = 0 := by rw [← hq, ← heq]; norm_num
      exact (mul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr τ.size_pos.ne')
    have hqpos : 0 < q.toNat := by omega
    have hqle : q.toNat ≤ τ.size := by
      have hf := Nat.floor_le (show 0 ≤ (τ.size : ℝ) * (t : ℝ) from
        mul_nonneg (Nat.cast_nonneg _) t.2.1)
      have hfloor : ⌊(τ.size : ℝ) * (t : ℝ)⌋₊ = q.toNat := by
        rw [← hq]
        apply (Nat.floor_eq_iff (by positivity : 0 ≤ (q : ℝ))).mpr
        have hqnat' : (q.toNat : ℝ) = (q : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg hqnonneg)
        rw [hqnat']
        exact ⟨le_rfl, by norm_num⟩
      rw [hfloor] at hf
      have htmax : (τ.size : ℝ) * (t : ℝ) ≤ τ.size := by
        nlinarith [mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg (α := ℝ) τ.size)]
      exact_mod_cast hf.trans htmax
    let i : Fin τ.size := ⟨q.toNat - 1, by omega⟩
    refine ⟨i, ?_⟩
    apply Subtype.ext
    change ((q.toNat - 1 : ℕ) + 1 : ℝ) / τ.size = (t : ℝ)
    have hsucc : q.toNat - 1 + 1 = q.toNat := by omega
    have hsucc' : ((q.toNat - 1 : ℕ) : ℝ) + 1 = (q.toNat : ℝ) := by
      exact_mod_cast hsucc
    rw [hsucc']
    apply (div_eq_iff (Nat.cast_ne_zero.mpr τ.size_pos.ne')).mpr
    have hqnat : (q.toNat : ℝ) = (q : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hqnonneg)
    rw [hqnat, hq]
    ring
  · exfalso
    apply hj
    have hc := (Int.ceil_eq_floor_add_one_iff_notMem
      ((τ.size : ℝ) * (t : ℝ))).mpr hz
    rw [← τ.length_increments] at hc
    rw [pathJump, leftLim_stepPath_ceil _ _ ht]
    change ((τ.increments.take ⌊(τ.increments.length : ℝ) * (t : ℝ)⌋₊).sum : ℝ) / B -
      ((τ.increments.take
        (⌈(τ.increments.length : ℝ) * (t : ℝ)⌉ - 1).toNat).sum : ℝ) / B = 0
    rw [hc]
    simp only [add_sub_cancel_right, Int.floor_toNat, sub_self]

private theorem stepPath_jump_lower (τ : PlaneTree) {B : ℝ} (hB : 0 < B)
    (t : unitInterval) : -1 / B ≤ pathJump (stepPath τ.increments B) t := by
  by_cases hj : pathJump (stepPath τ.increments B) t = 0
  · rw [hj]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hB.le
  obtain ⟨i, hi⟩ := find_vertexJumpTime τ B t hj
  subst t
  have hc : (0 : ℝ) ≤ childCount τ (τ.dfsEquiv i).1 := Nat.cast_nonneg _
  calc
    -1 / B ≤ ((childCount τ (τ.dfsEquiv i).1 : ℝ) - 1) / B :=
      (div_le_div_iff_of_pos_right hB).mpr (by linarith)
    _ = (((childCount τ (τ.dfsEquiv i).1 : ℝ) + 1) / B) - 2 / B := by ring
    _ = pathJump (stepPath τ.increments B) (vertexJumpTime τ i) := by
      linarith [discrete_circumference_offset τ B i]

/-- Spectral property from J1 and the vanishing lower bound -1/B on
step-path jumps; it does not follow from exhaustion alone. [CurienKortchemski2014] l. 980,1033;
The increment bound is retained. -/
theorem no_negative_jumps_of_stepPath_limit (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (hBtop : Tendsto B atTop atTop) (f : D 1 ℝ)
    (hpath : Tendsto (fun n => stepPath (τ n).increments (B n)) atTop (𝓝 f)) :
    ∀ t : unitInterval, Function.leftLim f t ≤ f t := by
  obtain ⟨σ, hσ⟩ := exists_jumpAligned hpath
  intro t
  have hv := aligned_eval_tendsto hσ t
  have hl : Tendsto (fun n => Function.leftLim (stepPath (τ n).increments (B n))
      (σ n t)) atTop (𝓝 (Function.leftLim f t)) := by
    have he : Tendsto (fun n => |Function.leftLim
        (stepPath (τ n).increments (B n)) (σ n t) - Function.leftLim f t|)
        atTop (𝓝 0) := by
      apply squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) (jumpAligned_leftLim hσ)
      have hb : BddAbove (Set.range fun q : unitInterval =>
          |Function.leftLim (stepPath (τ n).increments (B n)) (σ n q) -
            Function.leftLim f q|) := by
        refine ⟨⨆ q : unitInterval,
          |stepPath (τ n).increments (B n) (σ n q) - f q|, ?_⟩
        rintro x ⟨q, rfl⟩
        exact leftLim_aligned_abs_le _ _ _ q
      exact le_ciSup_of_le hb t le_rfl
    exact tendsto_iff_dist_tendsto_zero.mpr
      (by simpa only [Real.dist_eq, sub_zero] using he)
  have hj : Tendsto (fun n => pathJump (stepPath (τ n).increments (B n)) (σ n t))
      atTop (𝓝 (pathJump f t)) := by
    exact hv.sub hl
  have hlo : Tendsto (fun n => -1 / B n) atTop (𝓝 0) := by
    simpa only [neg_div, one_div, Function.comp_def, neg_zero] using
      (tendsto_inv_atTop_zero.comp hBtop).neg
  have hnonneg : 0 ≤ pathJump f t := by
    exact le_of_tendsto_of_tendsto hlo hj (Eventually.of_forall fun n =>
      stepPath_jump_lower (τ n) (hB n) (σ n t))
  simpa only [pathJump, sub_nonneg] using hnonneg

/-- Both endpoint residual series have the right total mass, including
at zero and one. Derived from the proved B exhaustion equivalence, not a new
assumption. [CurienKortchemski2014] l. 582,1113–1119. -/
theorem endpointCoord_hasSum (e : LoopExcursion) (hex : ExcursionExhaustion e.1)
    (left : Bool) (t : unitInterval) :
    HasSum (fun r : unitInterval => endpointCoord e.1 left r t)
      (endpointValue e.1 left t) := by
  cases left
  · simpa only [endpointCoord, endpointValue, Bool.false_eq_true, false_and,
      ↓reduceIte] using hex t
  · have h := (hasSum_excursionTotalCoord_iff_left e.1 e.2 t).mp (hex t)
    convert h using 1
    ext r
    by_cases hr : r = t
    · subst r
      simp [endpointCoord]
    · by_cases hrt : r < t
      · simp [endpointCoord, hr, hrt]
      · have htr : t < r := lt_of_le_of_ne (le_of_not_gt hrt) (Ne.symm hr)
        simp [endpointCoord, hr, hrt, excursionTotalCoord, not_le_of_gt htr]
    simp [endpointValue]

/-- Derived raw-limit normalization and spectral properties in one
lemma, using J1 AND exhaustion, not exhaustion alone. [CurienKortchemski2014] l. 1033,1113–1119;
Height negligibility is not needed for this lemma. -/
theorem isLoopExcursion_of_stepPath_limit_exhaustion (τ : ℕ → PlaneTree)
    (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) (f : D 1 ℝ)
    (hpath : Tendsto (fun n => stepPath (τ n).increments (B n)) atTop (𝓝 f))
    (hex : ExcursionExhaustion f) : IsLoopExcursion f := by
  obtain ⟨h0, h1, hn, hBtop⟩ := raw_limit_endpoints_nonneg τ B hB f hpath hex
  exact ⟨h0, h1, hn, no_negative_jumps_of_stepPath_limit τ B hB hBtop f hpath⟩


end BGW.Looptrees
