/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Skorokhod.CompleteMetricInterpolation
import Mathlib.Algebra.Order.Floor.Semiring
import all BGW.Skorokhod.Basic

/-!
# Matching finite clock knots

Aligning the same chain indices gives an exact match before the final matched knot. The cost
after that knot is bounded by the oscillation of the remaining values.
-/

open Filter Set
open BGW.Skorokhod
open scoped Topology

namespace BGW.Probability.TimeChange.Lamperti

private theorem exists_timeChange_of_matched_knots
    {H d : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (x y : ι → Icc (0 : ℝ) H) (i₀ iH : ι)
    (hx₀ : (x i₀ : ℝ) = 0) (hxH : (x iH : ℝ) = H)
    (hy₀ : (y i₀ : ℝ) = 0) (hyH : (y iH : ℝ) = H)
    (horder : ∀ i j, x i < x j ↔ y i < y j)
    (hd : 0 ≤ d) (hclose : ∀ i, |(y i : ℝ) - x i| ≤ d) :
    ∃ σ : TimeChange H, (∀ i, σ (x i) = y i) ∧ ∀ t, |(σ t : ℝ) - t| ≤ d := by
  classical
  let slope (ij : ι × ι) : ℝ :=
    if x ij.1 < x ij.2 then ((y ij.2 : ℝ) - y ij.1) / ((x ij.2 : ℝ) - x ij.1) else 1
  let B : Finset (ι × ι) := Finset.univ
  have hB : B.Nonempty := Finset.univ_nonempty
  let c := B.inf' hB slope
  let C := B.sup' hB slope
  have hpos (ij : ι × ι) : 0 < slope ij := by
    unfold slope
    split_ifs with h
    · exact div_pos (sub_pos.mpr ((horder _ _).mp h)) (sub_pos.mpr h)
    · exact one_pos
  have hc : 0 < c := by
    obtain ⟨ij, _, hij⟩ := Finset.exists_mem_eq_inf' hB slope
    change 0 < B.inf' hB slope
    rw [hij]
    exact hpos ij
  have hlow (ij : ι × ι) : c ≤ slope ij :=
    Finset.inf'_le slope (Finset.mem_univ _)
  have hupp (ij : ι × ι) : slope ij ≤ C :=
    Finset.le_sup' slope (Finset.mem_univ _)
  have hcC := (hlow (i₀, i₀)).trans (hupp (i₀, i₀))
  obtain ⟨τ, hτ, _⟩ := exists_timeChange_of_finite_secant_bounds
    x y i₀ iH hx₀ hxH hy₀ hyH
    hc hcC (fun i j hij => by
      rcases hij.lt_or_eq with h | h
      · have hL := hlow (i, j)
        have hU := hupp (i, j)
        simp only [slope, ite_eq_left h] at hL hU
        have hp : 0 < (x j : ℝ) - x i := sub_pos.mpr (show (x i : ℝ) < x j from h)
        exact ⟨(le_div_iff₀ hp).mp hL, (div_le_iff₀ hp).mp hU⟩
      · have hy : y i = y j := le_antisymm
          (le_of_not_gt fun hh => (ne_of_lt ((horder j i).mpr hh)) h.symm)
          (le_of_not_gt fun hh => (ne_of_lt ((horder i j).mpr hh)) h)
        simp [h, hy])
  let F (t : Icc (0 : ℝ) H) := min (max (τ t : ℝ) (t.1 - d)) (t.1 + d)
  have hF (t : Icc (0 : ℝ) H) : F t ∈ Icc 0 H :=
    ⟨le_min ((τ t).2.1.trans (le_max_left _ _)) (add_nonneg t.2.1 hd),
      min_le_left _ _ |>.trans (max_le (τ t).2.2 ((sub_le_self _ hd).trans t.2.2))⟩
  let G (t : Icc (0 : ℝ) H) := (⟨F t, hF t⟩ : Icc (0 : ℝ) H)
  have hnode (i : ι) : G (x i) = y i := by
    apply Subtype.ext
    change min (max (τ (x i) : ℝ) ((x i : ℝ) - d)) ((x i : ℝ) + d) = y i
    rw [hτ i, max_eq_left (by linarith [(abs_le.mp (hclose i)).1]),
      min_eq_left (by linarith [(abs_le.mp (hclose i)).2])]
  have hg : StrictMono G := by
    intro s t h
    change F s < F t
    have hs : (s : ℝ) < t := h
    have hτ' : (τ s : ℝ) < τ t := τ.strictMono h
    exact lt_min
      ((min_le_left _ _).trans_lt (max_lt
        (hτ'.trans_le (le_max_left _ _)) ((sub_lt_sub_right hs _).trans_le (le_max_right _ _))))
      ((min_le_right _ _).trans_lt (add_lt_add_left hs _))
  have hcF : Continuous F :=
    (((continuous_subtype_val.comp τ.continuous).max
      (continuous_subtype_val.sub continuous_const)).min
      (continuous_subtype_val.add continuous_const))
  let : PreconnectedSpace (Icc (0 : ℝ) H) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hsurj : Function.Surjective G := by
    intro t
    have hz : F (x i₀) = 0 := (congrArg Subtype.val (hnode i₀)).trans hy₀
    have hT : F (x iH) = H := (congrArg Subtype.val (hnode iH)).trans hyH
    have ht : t.1 ∈ Icc (F (x i₀)) (F (x iH)) := by rw [hz, hT]; exact t.2
    obtain ⟨r, hr⟩ := intermediate_value_univ (x i₀) (x iH) hcF ht
    exact ⟨r, Subtype.ext hr⟩
  refine ⟨StrictMono.orderIsoOfSurjective G hg hsurj, hnode, fun t => ?_⟩
  change |F t - t.1| ≤ d
  apply abs_le.mpr
  constructor
  · have h := le_min (le_max_right (τ t : ℝ) (t.1 - d))
      (show t.1 - d ≤ t.1 + d by linarith)
    change t.1 - d ≤ F t at h
    linarith
  · have h : F t ≤ t.1 + d := min_le_right _ _
    linarith

private theorem dist_sampled_paths_le_of_matched_knots
    {H d e : ℝ} (hH : 0 ≤ H) (hd : 0 ≤ d) (he : 0 ≤ e)
    {K : ℕ} (f g : D H ℝ)
    {F G : Icc (0 : ℝ) H → ℕ} (v : ℕ → ℝ)
    (hf : ∀ t, f t = v (F t)) (hg : ∀ t, g t = v (G t))
    (x y : Fin (K + 1) → Icc (0 : ℝ) H)
    (hx₀ : (x 0 : ℝ) = 0) (hy₀ : (y 0 : ℝ) = 0)
    (hx : StrictMono x) (hy : StrictMono y)
    (hxH : ∀ i, (x i : ℝ) < H) (hyH : ∀ i, (y i : ℝ) < H)
    (hclose : ∀ i, |(y i : ℝ) - x i| ≤ d)
    (hF : ∀ (i : Fin (K + 1)) t, (i : ℕ) ≤ F t ↔ x i ≤ t)
    (hG : ∀ (i : Fin (K + 1)) t, (i : ℕ) ≤ G t ↔ y i ≤ t)
    (htail : ∀ s t, K ≤ F s → K ≤ G t → dist (f s) (g t) ≤ e) :
    dist f g ≤ max d e := by
  let endH : Icc (0 : ℝ) H := ⟨H, hH, le_rfl⟩
  let X : Option (Fin (K + 1)) → Icc (0 : ℝ) H := fun i => i.elim endH x
  let Y : Option (Fin (K + 1)) → Icc (0 : ℝ) H := fun i => i.elim endH y
  have hord (i j : Option (Fin (K + 1))) : X i < X j ↔ Y i < Y j := by
    cases i <;> cases j
    · simp [X, Y]
    · simp only [X, Y, Option.elim_none, Option.elim_some, endH]
      exact iff_of_false (not_lt_of_ge (hxH _).le) (not_lt_of_ge (hyH _).le)
    · exact ⟨fun _ => hyH _, fun _ => hxH _⟩
    · exact hx.lt_iff_lt.trans hy.lt_iff_lt.symm
  have hnear (i : Option (Fin (K + 1))) : |(Y i : ℝ) - X i| ≤ d := by
    cases i with
    | none => simpa [X, Y] using hd
    | some i => exact hclose i
  obtain ⟨σ, hσ, hmove⟩ := exists_timeChange_of_matched_knots X Y (some 0) none
    hx₀ rfl hy₀ rfl hord hd hnear
  have hpos (i : Fin (K + 1)) (t : Icc (0 : ℝ) H) :
      (i : ℕ) ≤ F t ↔ (i : ℕ) ≤ G (σ t) := by
    have ha : σ (x i) = y i := hσ (some i)
    rw [hF, hG, ← ha, OrderIso.le_iff_le]
  have hdiff (t : Icc (0 : ℝ) H) : dist (f t) (g (σ t)) ≤ e := by
    let j := Fin.last K
    by_cases hk : K ≤ F t
    · exact htail t (σ t) hk ((hpos j t).mp hk)
    · have hgk : ¬K ≤ G (σ t) := fun h => hk ((hpos j t).mpr h)
      have ha := (hpos (⟨F t, by omega⟩ : Fin (K + 1)) t).mp le_rfl
      have hb := (hpos (⟨G (σ t), by omega⟩ : Fin (K + 1)) t).mpr le_rfl
      have hj : F t = G (σ t) := le_antisymm ha hb
      rw [hf, hg, hj, dist_self]
      exact he
  rw [dist_eq_j1Dist]
  refine (j1Dist_le_cost f g σ).trans (max_le_max ?_ ?_)
  · let : Nonempty (Icc (0 : ℝ) H) := ⟨endH⟩
    exact ciSup_le hmove
  · let : Nonempty (Icc (0 : ℝ) H) := ⟨endH⟩
    exact ciSup_le hdiff

private theorem dist_floor_poisson_le
    {H d e r : ℝ} (hd : 0 < d) (hH : 2 * d < H) (he : 0 ≤ e)
    (hr : 0 < r) (hinv : 1 / r ≤ d) (hd₁ : d ≤ 1)
    (f g : D H ℝ) (F : ℝ → ℝ) (A : ℕ → ℝ) (v : ℕ → ℝ)
    (hf : ∀ t, f t = v ⌊r * t.1⌋₊) (hg : ∀ t, g t = v ⌊F t.1⌋₊)
    (hA₀ : A 0 = 0) (hA : StrictMono A) (hF : ∀ t ≥ 0, 0 ≤ F t)
    (hlevel : ∀ (k : ℕ) t, 0 ≤ t → ((k : ℝ) ≤ F t ↔ A k ≤ t))
    (hcount : ∀ k, F (A k) = k)
    (hclose : ∀ t ∈ Icc 0 (H + 1), |F t / r - t| ≤ d)
    (htail : ∀ s t, 0 ≤ s → 0 ≤ t → |s - H| ≤ 4 * d → |t - H| ≤ 4 * d →
      dist (v ⌊F s⌋₊) (v ⌊F t⌋₊) ≤ e) :
    dist f g ≤ max d e := by
  let K := ⌊r * (H - 2 * d)⌋₊
  have hH₀ : 0 ≤ H := by linarith
  have hA₀' (k : ℕ) : 0 ≤ A k := hA₀ ▸ hA.monotone (Nat.zero_le k)
  have htime (k : ℕ) (hk : (k : ℝ) / r ≤ H) : |A k - (k : ℝ) / r| ≤ d := by
    have hpos : 0 ≤ (k : ℝ) / r := by positivity
    have htest : (k : ℝ) / r + d ∈ Icc 0 (H + 1) :=
      ⟨add_nonneg hpos hd.le, add_le_add hk hd₁⟩
    have ht := (abs_le.mp (hclose _ htest)).1
    have hupper : A k ≤ (k : ℝ) / r + d :=
      (hlevel _ _ htest.1).mp ((div_le_div_iff_of_pos_right hr).mp (by linarith))
    have hAt : A k ∈ Icc 0 (H + 1) := ⟨hA₀' k, hupper.trans htest.2⟩
    rw [← abs_sub_comm, ← hcount]
    exact hclose _ hAt
  have hK : (K : ℝ) / r ≤ H - 2 * d :=
    (div_le_iff₀ hr).mpr (by
      simpa only [K, mul_comm r] using Nat.floor_le (mul_nonneg hr.le (sub_nonneg.mpr hH.le)))
  have hKlo : H - 3 * d ≤ (K : ℝ) / r := by
    have hu := Nat.lt_floor_add_one (r * (H - 2 * d))
    have hdif : H - 2 * d < (K : ℝ) / r + 1 / r := by
      rw [← add_div, lt_div_iff₀ hr, mul_comm]
      exact hu
    linarith
  have hx (i : Fin (K + 1)) : (i : ℕ) / r ≤ H - 2 * d :=
    (div_le_div_of_nonneg_right (by exact_mod_cast Fin.le_last i) hr.le).trans hK
  have hy (i : Fin (K + 1)) : A i < H := by
    have h := (abs_le.mp (htime i (by linarith [hx i]))).2
    linarith [hx i]
  let x (i : Fin (K + 1)) : Icc (0 : ℝ) H := ⟨(i : ℕ) / r, by positivity,
    (hx i).trans (by linarith)⟩
  let y (i : Fin (K + 1)) : Icc (0 : ℝ) H := ⟨A i, hA₀' i, (hy i).le⟩
  refine dist_sampled_paths_le_of_matched_knots hH₀ hd.le he f g v hf hg x y
    (by simp [x]) (by simpa [y] using hA₀) ?_ (fun _ _ h => hA h)
    (fun i => by linarith [hx i]) hy (fun i => htime i (by linarith [hx i])) ?_ ?_ ?_
  · intro i j hij
    change (i : ℕ) / r < (j : ℕ) / r
    exact div_lt_div_of_pos_right (by exact_mod_cast (show (i : ℕ) < (j : ℕ) from hij)) hr
  · intro i t
    rw [Nat.le_floor_iff (mul_nonneg hr.le t.2.1)]
    change (i : ℕ) ≤ r * t.1 ↔ (i : ℕ) / r ≤ t.1
    rw [div_le_iff₀' hr]
  · intro i t
    exact (Nat.le_floor_iff (hF _ t.2.1)).trans (hlevel i t.1 t.2.1)
  · intro s t hKs hKt
    let j := ⌊r * s.1⌋₊
    have hj : (j : ℝ) / r ≤ H := (div_le_iff₀' hr).mpr
      ((Nat.floor_le (mul_nonneg hr.le s.2.1)).trans
        (mul_le_mul_of_nonneg_left s.2.2 hr.le))
    have hclosej := abs_le.mp (htime j hj)
    have hlow : H - 4 * d ≤ A K := by
      have hh := (abs_le.mp (htime K (by linarith))).1
      linarith
    have hAj : |A j - H| ≤ 4 * d := by
      exact abs_le.mpr ⟨by linarith [hlow.trans (hA.monotone hKs)], by linarith⟩
    have hAt : |t.1 - H| ≤ 4 * d := by
      have ht := (hlevel K t.1 t.2.1).mp
        ((Nat.le_floor_iff (hF _ t.2.1)).mp hKt)
      exact abs_le.mpr ⟨by linarith [hlow.trans ht], by linarith [t.2.2]⟩
    have hdt := htail (A j) t.1 (hA₀' _) t.2.1 hAj hAt
    rw [hcount j, Nat.floor_natCast] at hdt
    rw [hf, hg]
    exact hdt

private theorem eventually_oscillation_le_of_moving_eval
    {H v e : ℝ} (hH : 0 ≤ H) (he : 0 < e) {d : ℕ → ℝ}
    (hd : ∀ n, 0 ≤ d n) (hdlim : Tendsto d atTop (𝓝 0)) {f : ℕ → ℝ → ℝ}
    (hseq : ∀ u : ℕ → ℝ, (∀ n, 0 ≤ u n) → Tendsto u atTop (𝓝 H) →
      Tendsto (fun n => f n (u n)) atTop (𝓝 v)) :
    ∀ᶠ n in atTop, ∀ s t, 0 ≤ s → 0 ≤ t → |s - H| ≤ d n → |t - H| ≤ d n →
      dist (f n s) (f n t) ≤ e := by
  classical
  let P (n : ℕ) (s t : ℝ) := 0 ≤ s ∧ 0 ≤ t ∧ |s - H| ≤ d n ∧ |t - H| ≤ d n
  let Bad (n : ℕ) := ∃ s t, P n s t ∧ e < dist (f n s) (f n t)
  have hex (n : ℕ) : ∃ s t, P n s t ∧ (Bad n → e < dist (f n s) (f n t)) := by
    by_cases h : Bad n
    · obtain ⟨s, t, hp, hst⟩ := h
      exact ⟨s, t, hp, fun _ => hst⟩
    · exact ⟨H, H, ⟨hH, hH, by simp [hd], by simp [hd]⟩, fun h' => (h h').elim⟩
  choose s t hP hBad using hex
  have hlim (u : ℕ → ℝ) (hu : ∀ n, |u n - H| ≤ d n) :
      Tendsto u atTop (𝓝 H) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hdlim.eventually_lt_const hε] with n hn
    exact (Real.dist_eq _ _ ▸ hu n).trans_lt hn
  have hs := hseq s (fun n => (hP n).1) (hlim s fun n => (hP n).2.2.1)
  have ht := hseq t (fun n => (hP n).2.1) (hlim t fun n => (hP n).2.2.2)
  filter_upwards [(hs.dist ht).eventually_lt_const (show dist v v < e by simpa using he)]
    with n hn s' t' hs' ht' hds hdt
  exact le_of_not_gt fun h => (hBad n ⟨s', t', ⟨hs', ht', hds, hdt⟩, h⟩).not_ge hn.le

end BGW.Probability.TimeChange.Lamperti
