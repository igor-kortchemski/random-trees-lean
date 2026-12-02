/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.RandomJumpBridgeAuxCond
public import BGW.Probability.RealWalk
import Mathlib.Data.List.InsertIdx

/-!
# Finite-vector decompositions for the random-jump bridge

Deleting the first maximum and inserting it back gives an exact decomposition of every
prefix sum.  This file also records the elementary maximality facts used on strict-maximum
cells.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump.RandomJumpBridge

open MeasureTheory Filter
open scoped Topology BigOperators
open BGW.Probability.OneLargeJump.ArmendarizLoulakis
open BGW.Probability.RealWalk
open BGW.Skorokhod

noncomputable section

/-- The sum of the entries with indices below `k`. -/
private def finPrefix {n : ℕ} (y : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), y i

private theorem sum_take_ofFn {n : ℕ} (y : Fin n → ℝ) (k : ℕ) :
    ((List.ofFn y).take k).sum =
      ∑ i ∈ Finset.range k, if h : i < n then y ⟨i, h⟩ else 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
      rw [← Fin.cons_self_tail y]
      cases k with
      | zero => simp
      | succ k =>
          simp only [List.ofFn_cons, List.take_succ_cons, List.sum_cons,
            Finset.sum_range_succ']
          rw [ih, add_comm (y 0)]
          apply congrArg₂ (· + ·)
          · apply Finset.sum_congr rfl
            intro i hi
            by_cases hi' : i < n
            · simp only [Nat.add_lt_add_iff_right, dite_eq_left hi']
              have hind : (⟨i + 1, by omega⟩ : Fin (n + 1)) =
                  (⟨i, hi'⟩ : Fin n).succ := by rfl
              rw [hind, Fin.cons_succ]
            · simp [hi']
          · rfl

/-- `finPrefix` agrees with the partial sum of the zero-extended vector. -/
private theorem finPrefix_eq_partialSum {n : ℕ} (y : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    finPrefix y k = partialSum (fun i => if h : i < n then y ⟨i, h⟩ else 0) k := by
  classical
  rw [partialSum]
  let z : ℕ → ℝ := fun i => if h : i < n then y ⟨i, h⟩ else 0
  have hz (i : Fin n) : z i = y i := by simp [z, i.isLt]
  have hrw : finPrefix y k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), z i := by
    apply Finset.sum_congr rfl
    intro i _
    exact (hz i).symm
  change finPrefix y k = ∑ i ∈ Finset.range k, z i
  rw [hrw, Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (fun i => if i < k then z i else 0) n]
  calc
    (∑ i ∈ Finset.range n, if i < k then z i else 0) =
        ∑ i ∈ Finset.range k, if i < k then z i else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono hk)
      intro i _ hik
      simp only [Finset.mem_range, not_lt] at hik
      simp [hik]
    _ = ∑ i ∈ Finset.range k, z i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]

private theorem insertIdx_eq_take_cons_drop (l : List ℝ) (a : ℝ) {k : ℕ}
    (hk : k ≤ l.length) :
    l.insertIdx k a = l.take k ++ a :: l.drop k := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
      obtain ⟨z, l, rfl⟩ := List.exists_cons_of_length_pos (Nat.zero_lt_of_lt hk)
      simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append]
      rw [ih l (by simpa using Nat.lt_succ_iff.mp hk)]

private theorem sum_take_insertIdx (l : List ℝ) (a : ℝ) {k m : ℕ} (hk : k ≤ l.length) :
    ((l.insertIdx k a).take m).sum =
      if m ≤ k then (l.take m).sum else a + (l.take (m - 1)).sum := by
  rw [insertIdx_eq_take_cons_drop l a hk]
  split_ifs with hm
  · have hmk : m ≤ (l.take k).length := by
      simpa [List.length_take, Nat.min_eq_left hk] using hm
    rw [List.take_append_of_le_length hmk, List.take_take, min_eq_left hm]
  · have hkm : k + 1 ≤ m := by omega
    have hlen : (l.take k ++ [a]).length = k + 1 := by simp [Nat.min_eq_left hk]
    rw [show l.take k ++ a :: l.drop k = (l.take k ++ [a]) ++ l.drop k by simp]
    conv_lhs => rw [← Nat.sub_add_cancel hkm]
    rw [List.take_append]
    have hle : (l.take k ++ [a]).length ≤ m - (k + 1) + (k + 1) := by omega
    simp only [hlen, Nat.add_sub_cancel_right]
    rw [List.take_of_length_le hle, List.sum_append]
    have hsecond : ((l.drop k).take (m - (k + 1))).sum + (l.take k).sum =
        (l.take (m - 1)).sum := by
      have htake : ((l.take (m - 1)).take k) = l.take k := by
        simp only [List.take_take]
        rw [min_eq_left (by omega)]
      have hdrop : ((l.take (m - 1)).drop k) =
          (l.drop k).take (m - (k + 1)) := by
        rw [List.drop_take]
        congr 1
        omega
      have hlist : l.take (m - 1) =
          l.take k ++ (l.drop k).take (m - (k + 1)) := by
        rw [← List.take_append_drop k (l.take (m - 1)), htake, hdrop]
      calc
        ((l.drop k).take (m - (k + 1))).sum + (l.take k).sum =
            (l.take k).sum + ((l.drop k).take (m - (k + 1))).sum := add_comm _ _
        _ = (l.take k ++ (l.drop k).take (m - (k + 1))).sum := List.sum_append.symm
        _ = (l.take (m - 1)).sum := congrArg List.sum hlist.symm
    have hsumA : (l.take k ++ [a]).sum = (l.take k).sum + a := by simp
    rw [hsumA]
    linarith

private theorem ofFn_insertNth {m : ℕ} (k : Fin (m + 1)) (a : ℝ) (r : Fin m → ℝ) :
    List.ofFn (k.insertNth a r) = (List.ofFn r).insertIdx k a := by
  apply List.ext_getElem
  · simp [List.length_insertIdx, (Nat.lt_succ_iff.mp k.isLt)]
  · intro i hi hi'
    simp only [List.getElem_ofFn]
    let j : Fin (m + 1) := ⟨i, by simpa using hi⟩
    change @Fin.insertNth m (fun _ : Fin (m + 1) => ℝ) k a r j = _
    rw [List.getElem_insertIdx]
    split_ifs with h₁ h₂
    · have hlt : j < k := h₁
      rw [Fin.insertNth_apply_below hlt]
      simp only [eq_rec_constant, List.getElem_ofFn]
      congr 1
    · subst i
      simp [j]
    · have hgt : k < j := by
        apply Fin.mk_lt_mk.mpr
        omega
      rw [Fin.insertNth_apply_above hgt]
      simp only [eq_rec_constant, List.getElem_ofFn]
      congr 1

/-- A saturated prefix is the full finite sum. -/
private theorem finPrefix_of_le {n : ℕ} (y : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    finPrefix y k = ∑ i, y i := by
  classical
  unfold finPrefix
  rw [Finset.filter_true_of_mem]
  intro i _
  exact Nat.lt_of_lt_of_le i.isLt hk

/-- Inserting after the prefix leaves the prefix sum unchanged. -/
private theorem finPrefix_insertNth_of_le {m : ℕ} (k : Fin (m + 1)) (a : ℝ) (r : Fin m → ℝ)
    {j : ℕ} (hj : j ≤ k) :
    finPrefix (Fin.insertNth k a r) j = finPrefix r j := by
  classical
  rw [finPrefix_eq_partialSum _ (hj.trans (Nat.lt_succ_iff.mp k.isLt)),
    finPrefix_eq_partialSum _ (by omega), partialSum, partialSum,
    ← sum_take_ofFn, ← sum_take_ofFn, ofFn_insertNth,
    sum_take_insertIdx _ _ (by simpa using (show k.val ≤ m by omega)),
    ite_eq_left hj]

/-- After the inserted position, the prefix is the inserted value plus the residual prefix. -/
private theorem finPrefix_insertNth_of_lt {m : ℕ} (k : Fin (m + 1)) (a : ℝ) (r : Fin m → ℝ)
    {j : ℕ} (hj : k < j) :
    finPrefix (Fin.insertNth k a r) j = a + finPrefix r (j - 1) := by
  classical
  by_cases hjm : j ≤ m + 1
  · rw [finPrefix_eq_partialSum _ hjm, finPrefix_eq_partialSum _ (by omega),
      partialSum, partialSum, ← sum_take_ofFn, ← sum_take_ofFn, ofFn_insertNth,
      sum_take_insertIdx _ _ (by simpa using (show k.val ≤ m by omega)), ite_eq_right (by omega)]
  · rw [finPrefix_of_le _ (by omega), finPrefix_of_le _ (by omega),
      Fin.sum_univ_succAbove _ k]
    simp

/-- Every coordinate other than the selected one occurs in the AL residual. -/
private theorem exists_alResidual_eq_of_ne {m : ℕ} (k : Fin (m + 1)) (z : Fin (m + 1) → ℝ)
    {j : Fin (m + 1)} (hj : j ≠ k) : ∃ i, alResidual k z i = z j := by
  by_cases hjl : j = Fin.last m
  · subst j
    have hkl : k ≠ Fin.last m := Ne.symm hj
    have hkm : k.val < m := by
      have hk := k.isLt
      by_contra h
      apply hkl
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    refine ⟨⟨k.val, hkm⟩, ?_⟩
    simp [alResidual]
  · have hjm : j.val < m := by
      have hj' := j.isLt
      by_contra h
      apply hjl
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    refine ⟨⟨j.val, hjm⟩, ?_⟩
    simp [alResidual, Equiv.swap_apply_of_ne_of_ne, hj, hjl]

private theorem finPrefix_succ {m : ℕ} (r : Fin m → ℝ) {j : ℕ} (hj : j < m) :
    finPrefix r (j + 1) = finPrefix r j + r ⟨j, hj⟩ := by
  classical
  rw [finPrefix_eq_partialSum _ (by omega), finPrefix_eq_partialSum _ (by omega),
    partialSum, partialSum, Finset.sum_range_succ]
  simp [hj]

private theorem abs_apply_le_of_prefix {m : ℕ} {η b : ℝ} (k : Fin (m + 1))
    (z : Fin (m + 1) → ℝ)
    (hgood : ∀ {j : ℕ}, j ≤ m → |finPrefix (alResidual k z) j| ≤ η * b) (i : Fin m) :
    |alResidual k z i| ≤ 2 * (η * b) := by
  have hprev := hgood (Nat.le_of_lt i.isLt)
  have hnext := hgood i.isLt
  have hdiff := finPrefix_succ (alResidual k z) i.isLt
  rw [show alResidual k z i = finPrefix (alResidual k z) (i.val + 1) -
    finPrefix (alResidual k z) i.val by rw [hdiff]; ring]
  exact (abs_sub _ _).trans (by linarith)

/-- Ordered residual prefixes are controlled by AL residual prefixes.  On the middle
segment, AL rotates the final ordered residual entry to the selected position. -/
private theorem abs_finPrefix_removeNth_le {m : ℕ} {η b : ℝ} (k : Fin (m + 1))
    (z : Fin (m + 1) → ℝ) {j : ℕ} (hj : j ≤ m)
    (hgood : ∀ {j : ℕ}, j ≤ m → |finPrefix (alResidual k z) j| ≤ η * b) :
    |finPrefix (k.removeNth z) j| ≤ 5 * (η * b) := by
  let R : Fin m → ℝ := k.removeNth z
  let A : Fin m → ℝ := alResidual k z
  have hnonneg : 0 ≤ η * b := by
    have h := hgood (Nat.zero_le m)
    simpa [finPrefix] using (abs_nonneg (finPrefix A 0)).trans h
  by_cases hkl : k = Fin.last m
  · subst k
    have heq : R = A := by
      funext i
      simp [R, A, Fin.init, alResidual]
    change |finPrefix R j| ≤ 5 * (η * b)
    rw [heq]
    exact (hgood hj).trans (by linarith)
  have hkm : k.val < m := by
    have hk := k.isLt
    by_contra h
    apply hkl
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  have hm : 0 < m := by omega
  let q : Fin m := ⟨k.val, hkm⟩
  let l : Fin m := ⟨m - 1, by omega⟩
  have hql : q ≤ l := by
    apply Fin.mk_le_mk.mpr
    omega
  have hbefore {i : ℕ} (hi : i ≤ q.val) : finPrefix R i = finPrefix A i := by
    unfold finPrefix
    apply Finset.sum_congr rfl
    intro u hu
    have huq : u.val < q.val := (Finset.mem_filter.mp hu).2.trans_le hi
    have huk : u.castSucc ≠ k := Fin.ne_of_lt huq
    have hul : u.castSucc ≠ Fin.last m := Fin.ne_of_lt (Fin.castSucc_lt_last u)
    change z (k.succAbove u) = z (Equiv.swap k (Fin.last m) u.castSucc)
    rw [Equiv.swap_apply_of_ne_of_ne huk hul,
      Fin.succAbove_of_castSucc_lt _ _ huq]
  have hAq : A q = R l := by
    change z (Equiv.swap k (Fin.last m) q.castSucc) = z (k.succAbove l)
    have hqcast : q.castSucc = k := by apply Fin.ext; rfl
    rw [hqcast, Equiv.swap_apply_left, Fin.succAbove_of_le_castSucc _ _ hql]
    congr 1
    apply Fin.ext
    simp [l, Nat.sub_add_cancel hm]
  have hmiddle (u : Fin m) (huq : q < u) (hul : u < l) :
      A u = R ⟨u.val - 1, by change k.val < u.val at huq; omega⟩ := by
    let v : Fin m := ⟨u.val - 1, by change k.val < u.val at huq; omega⟩
    change A u = R v
    change z (Equiv.swap k (Fin.last m) u.castSucc) = z (k.succAbove v)
    have huk : u.castSucc ≠ k := by
      apply Fin.ne_of_gt
      exact huq
    have hlast : u.castSucc ≠ Fin.last m := Fin.ne_of_lt (Fin.castSucc_lt_last u)
    have hkp : k ≤ v.castSucc := by
      apply Fin.mk_le_mk.mpr
      change k.val ≤ u.val - 1
      change k.val < u.val at huq
      omega
    rw [Equiv.swap_apply_of_ne_of_ne huk hlast, Fin.succAbove_of_le_castSucc _ _ hkp]
    congr 1
    apply Fin.ext
    dsimp [v]
    change k.val < u.val at huq
    omega
  have hshift {i : ℕ} (hiq : q.val < i) (hil : i ≤ l.val) :
      finPrefix R (i - 1) = finPrefix A i - A q := by
    induction i with
    | zero => omega
    | succ i ih =>
        simp only [Nat.add_sub_cancel]
        by_cases hi : q.val = i
        · subst i
          rw [finPrefix_succ A q.isLt, hbefore (le_refl q.val)]
          ring
        · have hqi : q.val < i := by omega
          have him : i < m := by omega
          have hi0 : 0 < i := by omega
          have hip : i - 1 < m := by omega
          have ih' := ih hqi (by omega)
          have hmid : A ⟨i, him⟩ = R ⟨i - 1, hip⟩ := by
            have h := hmiddle ⟨i, him⟩ (by exact hqi) (by exact Nat.lt_of_succ_le hil)
            simpa using h
          have hrecR := finPrefix_succ R hip
          have hii : i - 1 + 1 = i := by omega
          rw [hii] at hrecR
          rw [hrecR, ih', ← hmid, finPrefix_succ A him]
          ring
  have hcoord (u : Fin m) : |R u| ≤ 2 * (η * b) := by
    obtain ⟨v, hv⟩ := exists_alResidual_eq_of_ne k z (Fin.succAbove_ne k u)
    change |z (k.succAbove u)| ≤ 2 * (η * b)
    rw [← hv]
    exact abs_apply_le_of_prefix k z hgood v
  have hfull : finPrefix R m = finPrefix A m := by
    rw [finPrefix_of_le _ (le_refl m), finPrefix_of_le _ (le_refl m)]
    have hs1 := Fin.sum_univ_succAbove z k
    have hs2 := al_sum_eq_sum_residual_add z k
    change (∑ i, R i) = ∑ i, A i
    dsimp [R, A, Fin.removeNth] at hs1 hs2 ⊢
    linarith
  by_cases hiq : j ≤ q.val
  · rw [hbefore hiq]
    exact (hgood hj).trans (by linarith)
  by_cases hil : j ≤ l.val
  · have hqi : q.val < j := by omega
    have hj0 : 0 < j := by omega
    have hjp : j - 1 < m := by omega
    have hrecR := finPrefix_succ R hjp
    have hjj : j - 1 + 1 = j := by omega
    rw [hjj] at hrecR
    have hs := hshift hqi hil
    have ha := hgood hj
    have haq := abs_apply_le_of_prefix k z hgood q
    have hr := hcoord ⟨j - 1, hjp⟩
    rw [hrecR]
    calc
      |finPrefix R (j - 1) + R ⟨j - 1, hjp⟩| ≤
          |finPrefix R (j - 1)| + |R ⟨j - 1, hjp⟩| := abs_add_le _ _
      _ ≤ 5 * (η * b) := by rw [hs]; linarith [abs_sub (finPrefix A j) (A q)]
  have hjl : j = m := by dsimp [l] at hil; omega
  subst j
  rw [hfull]
  exact (hgood le_rfl).trans (by linarith)

/-- Every coordinate is at most the coordinate selected by `firstMaxIndex`. -/
private theorem le_firstMaxIndex {m : ℕ} (z : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    z j ≤ z (firstMaxIndex z) := by
  have hm : firstMaxIndex z ∈ Finset.univ.filter
      (fun i : Fin (m + 1) => ∀ j, z j ≤ z i) := by
    unfold firstMaxIndex
    apply Finset.min'_mem
  exact (Finset.mem_filter.mp hm).2 j

/-- On a strict-maximum cell, `firstMaxIndex` selects that cell. -/
private theorem firstMaxIndex_eq_of_strictMaxAt {m : ℕ} (z : Fin (m + 1) → ℝ) {k : Fin (m + 1)}
    (h : alStrictMaxAt k z) : firstMaxIndex z = k := by
  unfold firstMaxIndex
  rw [Finset.min'_eq_iff]
  constructor
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    by_cases hjk : j = k
    · simp [hjk]
    · exact (h j hjk).le
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hkj
    exact (not_lt_of_ge (hj k)) (h j (lt_of_not_ge hkj).ne)

/-- The event that some residual prefix exceeds the prescribed scale. -/
private def residualBad (η b : ℝ) (m : ℕ) : Set (Fin m → ℝ) :=
  {r | ∃ k : ℕ, k ≤ m ∧ η * b < |finPrefix r k|}

/-- The residual bad event is measurable. -/
private theorem measurableSet_residualBad (η b : ℝ) (m : ℕ) :
    MeasurableSet (residualBad η b m) := by
  rw [show residualBad η b m =
    ⋃ k : ℕ, {r : Fin m → ℝ | k ≤ m ∧ η * b < |finPrefix r k|} by
      ext r; simp [residualBad]]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ m
  · have hfin : Measurable (fun r : Fin m → ℝ => |finPrefix r k|) := by
      unfold finPrefix
      fun_prop
    simpa only [hk, true_and] using measurableSet_lt measurable_const hfin
  · simp [hk]

/-- A measurable event changes mass by at most the total-variation distance. -/
private theorem measureReal_le_add_tvDist {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (A : Set Ω) (hA : MeasurableSet A) :
    P.real A ≤ Q.real A + tvDist P Q := by
  let V := P.toSignedMeasure - Q.toSignedMeasure
  have hv : ENNReal.ofReal |P.real A - Q.real A| ≤ etvDist P Q := by
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
    change _ ≤ V.variation Set.univ
    rw [← Measure.toSignedMeasure_sub_apply hA, ← Real.enorm_eq_ofReal_abs]
    exact (V.enorm_measure_le_variation A).trans (measure_mono (Set.subset_univ A))
  have hv' := ENNReal.toReal_mono (etvDist_ne_top P Q) hv
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ← tvDist] at hv'
  linarith [le_abs_self (P.real A - Q.real A)]

/-- Residual-prefix control transfers from the iid residual law to the conditioned law. -/
private theorem tendsto_cond_residualBad (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {x b : ℕ → ℝ} {η : ℝ}
    (htv : Tendsto (fun n : ℕ => tvDist ((ProbabilityTheory.cond
        (Measure.pi fun _ : Fin n => ρ) {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)}).map
          (alSwapDrop n)) (Measure.pi fun _ : Fin (n - 1) => ρ)) atTop (𝓝 0))
    (hres : Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => ρ).real
        (residualBad η (b n) (n - 1))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (ProbabilityTheory.cond (Measure.pi fun _ : Fin n => ρ)
      {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)}).real
        {y | alSwapDrop n y ∈ residualBad η (b n) (n - 1)}) atTop (𝓝 0) := by
  have hsum := hres.add htv
  rw [add_zero] at hsum
  apply squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hsum
  calc
    (ProbabilityTheory.cond (Measure.pi fun _ : Fin n => ρ)
        {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)}).real
        {y | alSwapDrop n y ∈ residualBad η (b n) (n - 1)} =
      ((ProbabilityTheory.cond (Measure.pi fun _ : Fin n => ρ)
        {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)}).map (alSwapDrop n)).real
        (residualBad η (b n) (n - 1)) := by
          symm
          apply map_measureReal_apply (al_alSwapDrop_measurable n)
          exact measurableSet_residualBad _ _ _
    _ ≤ _ := measureReal_le_add_tvDist _ _ _ (measurableSet_residualBad _ _ _)

/-- Outside the bad event, every prefix is bounded, including the empty prefix. -/
private theorem abs_finPrefix_le_of_not_mem_residualBad {η b : ℝ} {m : ℕ} {r : Fin m → ℝ}
    (hr : r ∉ residualBad η b m) {k : ℕ} (hk : k ≤ m) :
    |finPrefix r k| ≤ η * b := by
  exact le_of_not_gt fun h => hr ⟨k, hk, h⟩

/-- Consecutive prefix bounds also bound every residual coordinate. -/
private theorem abs_apply_le_of_not_mem_residualBad {η b : ℝ} {m : ℕ} {r : Fin m → ℝ}
    (hr : r ∉ residualBad η b m) (j : Fin m) :
    |r j| ≤ 2 * (η * b) := by
  have hprev := abs_finPrefix_le_of_not_mem_residualBad hr (Nat.le_of_lt j.isLt)
  have hnext := abs_finPrefix_le_of_not_mem_residualBad hr j.isLt
  have hdiff := finPrefix_succ r j.isLt
  rw [show r j = finPrefix r (j.val + 1) - finPrefix r j.val by rw [hdiff]; ring]
  exact (abs_sub _ _).trans (by linarith)

/-- On a window, the distinguished coordinate differs from the left endpoint by at most the
absolute residual sum plus the window width. -/
private theorem abs_apply_sub_le_of_window {m : ℕ} {x : ℝ} (z : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) (hz : ∑ i, z i ∈ Set.Ioc x (x + 1)) :
    |z k - x| ≤ |finPrefix (alResidual k z) m| + 1 := by
  let r : Fin m → ℝ := alResidual k z
  have hfull : finPrefix r m = ∑ i, r i := by simp [finPrefix]
  have hsum : (∑ i, z i) = (∑ i, r i) + z k := al_sum_eq_sum_residual_add z k
  rcases hz with ⟨hlo, hhi⟩
  have hrewrite : z k - x = ((∑ i, z i) - x) - ∑ i, r i := by rw [hsum]; ring
  rw [hrewrite, hfull]
  calc
    |(∑ i, z i - x) - ∑ i, r i| ≤ |∑ i, z i - x| + |∑ i, r i| := abs_sub _ _
    _ ≤ 1 + |∑ i, r i| := by
      have habs : |∑ i, z i - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      linarith
    _ = |∑ i, r i| + 1 := by ring

private theorem jumpTime_iff {m : ℕ} (k : Fin (m + 1)) (t : Set.Icc (0 : ℝ) 1) :
    (((k : ℝ) + 1) / (m + 1) ≤ (t : ℝ)) ↔
      k.val < ⌊((m + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊ := by
  have hn : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hn]
  change (k : ℝ) + 1 ≤ (t : ℝ) * (m + 1) ↔ _
  norm_num only [Nat.cast_add, Nat.cast_one]
  rw [mul_comm ((t : ℝ)) ((m : ℝ) + 1)]
  simpa only [Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one, Nat.add_one_le_iff] using
    (Nat.le_floor_iff' (R := ℝ) (a := ((m : ℝ) + 1) * (t : ℝ)) (n := k.val + 1)
      (by omega)).symm

/-- On a conditioned window, deleting one coordinate and restoring it as a single jump changes
the path by at most `2η + 1 / b` whenever all residual prefixes are at most `η b`. -/
private theorem dist_finStepPath_oneJumpPath_le {m : ℕ} {η b x : ℝ} (hb : 0 < b)
    (z : Fin (m + 1) → ℝ) (k : Fin (m + 1))
    (hz : ∑ i, z i ∈ Set.Ioc x (x + 1))
    (hr : alResidual k z ∉ residualBad η b m) :
    dist (finStepPath (m + 1) b z) (oneJumpPath (x / b) (((k : ℝ) + 1) / (m + 1))) ≤
      6 * η + 1 / b := by
  classical
  let r : Fin m → ℝ := k.removeNth z
  have hzins : Fin.insertNth k (z k) r = z := Fin.insertNth_self_removeNth k z
  have hgood {j : ℕ} (hj : j ≤ m) : |finPrefix r j| ≤ 5 * (η * b) := by
    apply abs_finPrefix_removeNth_le k z hj
    intro j' hj'
    exact abs_finPrefix_le_of_not_mem_residualBad hr hj'
  have hgoodAL {j : ℕ} (hj : j ≤ m) : |finPrefix (alResidual k z) j| ≤ η * b :=
    abs_finPrefix_le_of_not_mem_residualBad hr hj
  have hmax : |z k - x| ≤ |finPrefix (alResidual k z) m| + 1 :=
    abs_apply_sub_le_of_window z k hz
  apply (dist_le_iSup_dist _ _).trans
  refine ciSup_le fun t => ?_
  let j := ⌊((m + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊
  have hjm : j ≤ m + 1 := by
    have hreal : (j : ℝ) ≤ (m + 1 : ℕ) := by
      calc
        (j : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (t : ℝ) :=
          Nat.floor_le (mul_nonneg (by positivity) t.2.1)
        _ ≤ (m + 1 : ℕ) := by simpa using mul_le_of_le_one_right (by positivity) t.2.2
    exact_mod_cast hreal
  by_cases hj : k.val < j
  · have hjt : (((k : ℝ) + 1) / (m + 1) ≤ (t : ℝ)) := (jumpTime_iff k t).2 hj
    have hres : |finPrefix r (j - 1)| ≤ 5 * (η * b) := hgood (by omega)
    rw [finStepPath_apply, oneJumpPath_apply, ite_eq_left hjt, Real.dist_eq]
    change |finPrefix z j / b - x / b| ≤ _
    rw [← hzins, finPrefix_insertNth_of_lt k (z k) r hj]
    have hdecomp : (z k + finPrefix r (j - 1)) / b - x / b =
        finPrefix r (j - 1) / b + (z k - x) / b := by ring
    rw [hdecomp]
    calc
      |finPrefix r (j - 1) / b + (z k - x) / b| ≤
          |finPrefix r (j - 1) / b| + |(z k - x) / b| := abs_add_le _ _
      _ ≤ 5 * η + (η + 1 / b) := by
        simp only [abs_div, abs_of_pos hb]
        have h1 : |finPrefix r (j - 1)| / b ≤ 5 * η := (div_le_iff₀ hb).2 (by
          nlinarith [hres])
        have h2 : |z k - x| / b ≤ η + 1 / b := by
          apply (div_le_iff₀ hb).2
          calc
            |z k - x| ≤ η * b + 1 :=
              hmax.trans (add_le_add (hgoodAL le_rfl) (le_refl 1))
            _ = (η + 1 / b) * b := by field_simp
        exact add_le_add h1 h2
      _ = 6 * η + 1 / b := by ring
  · have hjt : ¬(((k : ℝ) + 1) / (m + 1) ≤ (t : ℝ)) := by
      simpa only [jumpTime_iff k t] using hj
    have hjk : j ≤ k := by omega
    have hres : |finPrefix r j| ≤ 5 * (η * b) := hgood (by omega)
    rw [finStepPath_apply, oneJumpPath_apply, ite_eq_right hjt, Real.dist_eq, sub_zero]
    change |finPrefix z j / b| ≤ _
    rw [← hzins, finPrefix_insertNth_of_le k (z k) r hjk, abs_div, abs_of_pos hb]
    apply (div_le_iff₀ hb).2
    calc
      |finPrefix r j| ≤ 5 * (η * b) := hres
      _ ≤ (6 * η + 1 / b) * b := by
        have heq : (6 * η + 1 / b) * b = 6 * (η * b) + 1 := by field_simp
        rw [heq]
        have hb0 : 0 ≤ 5 * (η * b) := (abs_nonneg (finPrefix r j)).trans hres
        linarith

end

end BGW.Probability.OneLargeJump.RandomJumpBridge
