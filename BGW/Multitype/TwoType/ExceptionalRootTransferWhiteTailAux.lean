/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.ExceptionalRootTransferExcursionAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferPacketAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRecordAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRecordReverseAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRerootPathAux
import BGW.Multitype.TwoType.ExceptionalRootTransferReducedAux
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi

/-!
# White reduced-tree tails

The unconditioned maximum estimate controls the reduced maximum. At each vertex, the
height estimate uses weak records of an identically distributed reversed prefix.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

private def reverseIndex (k i : ℕ) : ℕ := if i < k then k - 1 - i else i

private theorem measure_reversePackets {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℕ × ℕ)
    (hmeas : ∀ j, Measurable (Z j)) (hindep : iIndepFun Z μ)
    (hatom : ∀ j p, μ {ω | Z j ω = p} = μ {ω | Z 0 ω = p})
    (k : ℕ) (E : Set (ℕ → ℕ × ℕ)) (hE : MeasurableSet E) :
    μ {ω | (fun j => Z (reverseIndex k j) ω) ∈ E} =
      μ {ω | (fun j => Z j ω) ∈ E} := by
  have hrev : Function.Involutive (reverseIndex k) := by
    intro i
    by_cases hi : i < k
    · have hi' : k - 1 - i < k := by omega
      simp only [reverseIndex, ite_eq_left hi, ite_eq_left hi']
      omega
    · simp only [reverseIndex, ite_eq_right hi]
  let V : Ω → ℕ → ℕ × ℕ := fun ω j => Z j ω
  let R : (ℕ → ℕ × ℕ) → ℕ → ℕ × ℕ := fun u j => u (reverseIndex k j)
  have hV : Measurable V := Measurable.of_eval hmeas
  have hR : Measurable R := Measurable.of_eval fun j => measurable_pi_apply (reverseIndex k j)
  have hmarg (j : ℕ) : μ.map (Z j) = μ.map (Z 0) := by
    apply Measure.ext_of_singleton
    intro p
    rw [Measure.map_apply (hmeas j) (measurableSet_singleton p),
      Measure.map_apply (hmeas 0) (measurableSet_singleton p)]
    exact hatom j p
  have hmap : μ.map V = Measure.infinitePi (fun _ : ℕ => μ.map (Z 0)) := by
    rw [hindep.map_fun_eq_infinitePi_map hmeas]
    simp only [hmarg]
  change μ ((R ∘ V) ⁻¹' E) = μ (V ⁻¹' E)
  rw [← Measure.map_apply (hR.comp hV) hE, ← Measure.map_apply hV hE,
    ← Measure.map_map hR hV, hmap,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ.map (Z 0)) hrev.injective]

private theorem walk_reversePackets (z : ℕ → ℕ × ℕ) {k j : ℕ} (hj : j ≤ k) :
    BGW.Probability.RandomWalk.walkPath (fun i => pairCode (z (reverseIndex k i))) j =
      BGW.Probability.RandomWalk.walkPath (fun i => pairCode (z i)) k -
      BGW.Probability.RandomWalk.walkPath (fun i => pairCode (z i)) (k - j) := by
  induction j with
  | zero => simp [BGW.Probability.RandomWalk.walkPath]
  | succ j ih =>
    rw [BGW.Probability.RandomWalk.walkPath, Finset.sum_range_succ,
      ← BGW.Probability.RandomWalk.walkPath, ih (by omega)]
    have hidx : k - (j + 1) + 1 = k - j := by omega
    have hstep := Finset.sum_range_succ (fun i => pairCode (z i)) (k - (j + 1))
    rw [hidx] at hstep
    simp only [reverseIndex, ite_eq_left (show j < k by omega)]
    have heq : k - 1 - j = k - (j + 1) := by omega
    rw [heq]
    simp only [BGW.Probability.RandomWalk.walkPath] at *
    linarith only [hstep]

private theorem records_congr {x y : ℕ → ℤ} {k : ℕ} (h : ∀ j ≤ k, x j = y j) :
    weakUpperRecords x k = weakUpperRecords y k := by
  classical
  ext j
  simp only [weakUpperRecords, Finset.mem_filter, Finset.mem_Icc]
  constructor <;> rintro ⟨hj, hr⟩ <;> refine ⟨hj, fun i hi => ?_⟩
  · rw [← h i (hi.trans hj.2), ← h j hj.2]
    exact hr i hi
  · rw [h i (hi.trans hj.2), h j hj.2]
    exact hr i hi

private theorem measurableSet_recordTail (k : ℕ) (L : ℝ) :
    MeasurableSet {z : ℕ → ℕ × ℕ | L ≤
      ((weakUpperRecords (BGW.Probability.RandomWalk.walkPath (fun i => pairCode (z i)))
        k).card : ℝ)} := by
  let P : (ℕ → ℕ × ℕ) → Fin k → ℕ × ℕ := fun z i => z i
  let S : Set (Fin k → ℕ × ℕ) := {v | L ≤ ((
    weakUpperRecords (fun j => (((List.ofFn v).map pairCode).take j).sum) k).card : ℝ)}
  have hpre : {z : ℕ → ℕ × ℕ | L ≤
      ((weakUpperRecords (BGW.Probability.RandomWalk.walkPath (fun i => pairCode (z i)))
        k).card : ℝ)} = P ⁻¹' S := by
    ext z
    change (L ≤ ((weakUpperRecords _ k).card : ℝ)) ↔
      L ≤ ((weakUpperRecords (fun j => (((List.ofFn (P z)).map pairCode).take j).sum)
        k).card : ℝ)
    have he : weakUpperRecords (BGW.Probability.RandomWalk.walkPath
        (fun i => pairCode (z i))) k = _ :=
      records_congr (fun j hj => walkPath_eq_take k (P z) j hj z fun _ => rfl)
    rw [he]
  rw [hpre]
  exact (Set.to_countable S).measurableSet.preimage
    (Measurable.of_eval fun i => measurable_pi_apply (i : ℕ))

private theorem whitePackets_reduced {N A : ℕ} (t : CountCell .odd N A) :
    (whitePackets t.1.tree).map pairCode = (reduceEvenDepth t.1.tree).increments ∧
      (reduceEvenDepth t.1.tree).size = A := by
  have hinc : (whitePackets t.1.tree).map pairCode =
      (reduceEvenDepth t.1.tree).increments := by
    rw [← blackIncrements_reduceEvenDepth]
    simp only [whitePackets, List.map_map]
    rfl
  have hlen : (whitePackets t.1.tree).length = A := by
    let s : CountCell .even A N := ⟨⟨t.1.tree, .even⟩, rfl,
      by simpa only [count, t.2.1] using t.2.2.2,
      by simpa only [count, t.2.1] using t.2.2.1⟩
    exact (List.length_map ..).trans (length_evenDepthAddresses s)
  refine ⟨hinc, ?_⟩
  rw [← BGW.PlaneTree.length_increments, ← hinc, List.length_map, hlen]

private def wordWalk (v : List (ℕ × ℕ)) (k : ℕ) : ℤ :=
  ((v.map pairCode).take k).sum

private def whiteBadWords (A : ℕ) (L : ℝ) : Set (List (ℕ × ℕ)) :=
  {v | (∃ k ≤ A, L ≤ ((weakUpperRecords (fun j => wordWalk v k - wordWalk v (k - j))
    k).card : ℝ)) ∨ L ≤ (pathMaximum (wordWalk v) A : ℝ)}

private theorem whiteBadTrees_subset {N A : ℕ} (L : ℝ) (hL : 0 < L) :
    {t : CountCell .odd N A | L ≤ (reduceEvenDepth t.1.tree).treeHeight ∨
      L ≤ lukasiewiczMaximum (reduceEvenDepth t.1.tree)} ⊆
      {t | whitePackets t.1.tree ∈ whiteBadWords A L} := by
  intro t ht
  obtain ⟨hinc, hsize⟩ := whitePackets_reduced t
  let s := reduceEvenDepth t.1.tree
  have hword : wordWalk (whitePackets t.1.tree) = s.lukasiewicz := by
    funext j
    simp only [wordWalk, hinc, BGW.PlaneTree.lukasiewicz, s]
  change L ≤ (s.treeHeight : ℝ) ∨ L ≤ (lukasiewiczMaximum s : ℝ) at ht
  change (∃ k ≤ A, L ≤ ((weakUpperRecords
    (fun j => wordWalk (whitePackets t.1.tree) k - wordWalk (whitePackets t.1.tree) (k - j))
    k).card : ℝ)) ∨ L ≤ (pathMaximum (wordWalk (whitePackets t.1.tree)) A : ℝ)
  rw [hword]
  rcases ht with hh | hm
  · left
    have hpos : 0 < s.treeHeight := by exact_mod_cast hL.trans_le hh
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
      (by
        by_contra hn
        simp [BGW.PlaneTree.treeHeight, Finset.not_nonempty_iff_eq_empty.mp hn] at hpos) s.height
    have hs : s.size = A := hsize
    have hiA : i.val ≤ A := by have := i.isLt; omega
    refine ⟨i.val, hiA, ?_⟩
    have he : s.height i = (weakUpperRecords
        (fun j => s.lukasiewicz i.val - s.lukasiewicz (i.val - j)) i.val).card :=
      height_eq_card_weakUpperRecords_reverse s i
    rw [← he, ← hi]
    exact hh
  · right
    unfold lukasiewiczMaximum at hm
    let T := (Finset.range s.size).image s.lukasiewicz
    have hT : T.Nonempty := Finset.Nonempty.image ⟨0, by simpa using s.size_pos⟩ _
    have hmax0 : 0 ≤ T.max' hT := by
      have hz : s.lukasiewicz 0 ∈ T :=
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr s.size_pos)
      simpa [BGW.PlaneTree.lukasiewicz] using T.le_max' _ hz
    have hs : s.size = A := hsize
    have hmax : T.max' hT ≤ pathMaximum s.lukasiewicz A := by
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (T.max'_mem hT)
      rw [← he]
      apply Finset.le_max'
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr
        ((Finset.mem_range.mp hj).trans (show s.size < A + 1 by omega)))
    exact hm.trans (by
      rw [← Int.toNat_of_nonneg hmax0] at hmax
      exact_mod_cast hmax)

private theorem measure_whiteBadWords_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℕ × ℕ)
    (A : ℕ) (L e M : ℝ)
    (hmeas : ∀ j, Measurable (Z j)) (hindep : iIndepFun Z μ)
    (hatom : ∀ j p, μ {ω | Z j ω = p} = μ {ω | Z 0 ω = p})
    (hrec : ∀ k ≤ A, (μ {ω | L ≤ ((weakUpperRecords
      (BGW.Probability.RandomWalk.walkPath (fun i => pairCode (Z i ω))) k).card : ℝ)}).toReal ≤ e)
    (hmax : (μ {ω | L ≤ (pathMaximum
      (BGW.Probability.RandomWalk.walkPath (fun i => pairCode (Z i ω))) A : ℝ)}).toReal ≤ M) :
    μ {ω | List.ofFn (fun i : Fin A => Z i.1 ω) ∈ whiteBadWords A L} ≤
      (A + 1 : ℕ) * ENNReal.ofReal e + ENNReal.ofReal M := by
  let R : Fin (A + 1) → Set Ω := fun k => {ω | L ≤ ((weakUpperRecords
    (BGW.Probability.RandomWalk.walkPath (fun i => pairCode (Z (reverseIndex k i) ω)))
    k).card : ℝ)}
  let T : Set Ω := {ω | L ≤ (pathMaximum
    (BGW.Probability.RandomWalk.walkPath (fun i => pairCode (Z i ω))) A : ℝ)}
  have hsubset : {ω | List.ofFn (fun i : Fin A => Z i.1 ω) ∈ whiteBadWords A L} ⊆
      (⋃ k : Fin (A + 1), R k) ∪ T := by
    intro ω hω
    let v : Fin A → ℕ × ℕ := fun i => Z i.1 ω
    let S := BGW.Probability.RandomWalk.walkPath (fun i => pairCode (Z i ω))
    have hw (j : ℕ) (hj : j ≤ A) : wordWalk (List.ofFn v) j = S j :=
      (walkPath_eq_take A v j hj (fun i => Z i ω) (fun _ => rfl)).symm
    change (∃ k ≤ A, _) ∨ _ at hω
    rcases hω with ⟨k, hk, hrec⟩ | hmax
    · left
      refine Set.mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hk⟩, ?_⟩
      change L ≤ ((weakUpperRecords (BGW.Probability.RandomWalk.walkPath
        (fun i => pairCode (Z (reverseIndex k i) ω))) k).card : ℝ)
      have hrev : weakUpperRecords (BGW.Probability.RandomWalk.walkPath
          (fun i => pairCode (Z (reverseIndex k i) ω))) k =
          weakUpperRecords (fun j => S k - S (k - j)) k :=
        records_congr (fun _ hj => walk_reversePackets (fun i => Z i ω) hj)
      rw [hrev, records_congr (fun j _ =>
        congrArg₂ (· - ·) (hw k hk).symm (hw (k - j) (by omega)).symm)]
      exact hrec
    · right
      change L ≤ (pathMaximum S A : ℝ)
      have hfin : (Finset.range (A + 1)).image (wordWalk (List.ofFn v)) =
          (Finset.range (A + 1)).image S := by
        apply Finset.image_congr
        intro j hj
        exact hw j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have heq : pathMaximum (wordWalk (List.ofFn v)) A = pathMaximum S A := by
        unfold pathMaximum
        congr
      exact hmax.trans (le_of_eq (congrArg (fun x : ℤ => (x : ℝ)) heq))
  refine (measure_mono hsubset).trans ((measure_union_le _ _).trans ?_)
  have htoENN (s : Set Ω) (b : ℝ) (h : (μ s).toReal ≤ b) : μ s ≤ ENNReal.ofReal b := by
    simpa only [ENNReal.ofReal_toReal (measure_ne_top μ s)] using ENNReal.ofReal_le_ofReal h
  have hR (k : Fin (A + 1)) : μ (R k) ≤ ENNReal.ofReal e := by
    change μ {ω | (fun j => Z (reverseIndex k j) ω) ∈ {z : ℕ → ℕ × ℕ | L ≤
      ((weakUpperRecords (BGW.Probability.RandomWalk.walkPath
        (fun i => pairCode (z i))) k).card : ℝ)}} ≤ _
    rw [measure_reversePackets μ Z hmeas hindep hatom k _ (measurableSet_recordTail k L)]
    exact htoENN _ _ (hrec k (Nat.lt_succ_iff.mp k.2))
  have hle : μ (⋃ k : Fin (A + 1), R k) ≤ (A + 1 : ℕ) * ENNReal.ofReal e := by
    refine (measure_iUnion_le R).trans ?_
    rw [tsum_fintype]
    simpa using (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hR k)
  exact add_le_add hle (htoENN T M hmax)

/-- Transfer uniform unconditioned prefix estimates to the ordinary white-rooted excursion.
Reverse each prefix for height, and use the full horizon for the strict-prefix maximum.
A polynomial lower bound for the excursion mass absorbs the union over all vertices. -/
private theorem ordinary_whiteReducedTail_tendsto
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : (n : ℕ) → ℕ → Ω n → ℕ × ℕ)
    (w : ℕ → VertexType → ℕ → ℝ≥0) (m N A : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) (hA : ∃ C : ℕ, ∀ᶠ n in atTop, A n ≤ C * m n)
    (hmeas : ∀ n k, Measurable (Z n k))
    (hindep : ∀ n, iIndepFun (Z n) (μ n))
    (hatom : ∀ n k p, μ n {ω | Z n k ω = p} =
      (twoCoordinateStepWeight (fun c => w n (if c = .even then .odd else .even)) p : ℝ≥0∞))
    (ho : ∀ n, 0 < countNormalizer (w n) .odd (N n) (A n))
    (hlower : ∃ r : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c / (m n : ℝ) ^ r ≤ countNormalizer (w n) .odd (N n) (A n))
    {ε : ℝ} (hε : 0 < ε)
    (hdeviation : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ k ≤ A n,
      let S := fun ω j => BGW.Probability.RandomWalk.walkPath
        (fun i => ((Z n i ω).2 : ℤ) - 1) j
      ((μ n).toOuterMeasure {ω | ((weakUpperRecords (S ω) k).card : ℝ) ≥
        (m n : ℝ) ^ (1 / 2 + ε)}).toReal ≤ Real.exp (-(m n : ℝ) ^ ρ) ∧
      ((μ n).toOuterMeasure {ω | (pathMaximum (S ω) k : ℝ) ≥
        (m n : ℝ) ^ (1 / 2 + ε)}).toReal ≤ (m n : ℝ) * Real.exp (-(m n : ℝ) ^ ρ)) :
    Tendsto (fun n => ((countPMF (w n) .odd (N n) (A n) (ho n)).toOuterMeasure
      {t | (m n : ℝ) ^ (1 / 2 + ε) ≤ (reduceEvenDepth t.1.tree).treeHeight ∨
        (m n : ℝ) ^ (1 / 2 + ε) ≤ lukasiewiczMaximum (reduceEvenDepth t.1.tree)}).toReal)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hA
  obtain ⟨r, c, hc, hl⟩ := hlower
  obtain ⟨ρ, hρ, hd⟩ := hdeviation
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  let p : ℝ := ((r : ℝ) + 1) / ρ
  have hdecay : Tendsto (fun n => (m n : ℝ) ^ r * (m n : ℝ) *
      Real.exp (-(m n : ℝ) ^ ρ)) atTop (𝓝 0) := by
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 1 one_pos).comp
      ((tendsto_rpow_atTop hρ).comp hmR)).congr' ?_
    filter_upwards [hmR.eventually_ge_atTop 1] with n hn
    change ((m n : ℝ) ^ ρ) ^ p * Real.exp (-1 * (m n : ℝ) ^ ρ) = _
    rw [← Real.rpow_mul (by positivity), neg_one_mul]
    have hp : ρ * p = (r : ℝ) + 1 := by
      dsimp [p]
      field_simp
    rw [hp, Real.rpow_add (by positivity), Real.rpow_natCast, Real.rpow_one]
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
    (by simpa using hdecay.const_mul ((C + 2 : ℝ) / c))
  filter_upwards [hC, hl, hd, hmR.eventually_ge_atTop 1] with n hnC hnl hnd hn1
  let L : ℝ := (m n : ℝ) ^ (1 / 2 + ε)
  let e : ℝ := Real.exp (-(m n : ℝ) ^ ρ)
  have hL : 0 < L := zero_lt_one.trans_le (Real.one_le_rpow hn1 (by linarith))
  let S := whiteBadWords (A n) L
  have hlaw := (whitePacketExcursionLaw_apply (μ n) (Z n) (w n) (N n) (A n)
    (ho n) (hmeas n) (hindep n) (hatom n) S).2
  have htail := measure_whiteBadWords_le (μ n) (Z n) (A n) L e ((m n : ℝ) * e)
    (hmeas n) (hindep n)
    (fun j a => (hatom n j a).trans (hatom n 0 a).symm)
    (fun k hk => (hnd k hk).1) (hnd (A n) le_rfl).2
  let z := (countNormalizer (w n) .odd (N n) (A n) : ℝ≥0∞)
  have hz : z ≠ 0 := ENNReal.coe_ne_zero.mpr (ho n).ne'
  have hz' : z ≠ ⊤ := ENNReal.coe_ne_top
  have hbound : (countPMF (w n) .odd (N n) (A n) (ho n)).toOuterMeasure
      {t | L ≤ (reduceEvenDepth t.1.tree).treeHeight ∨
        L ≤ lukasiewiczMaximum (reduceEvenDepth t.1.tree)} ≤
        ((A n + 1 : ℕ) * ENNReal.ofReal e + ENNReal.ofReal ((m n : ℝ) * e)) / z := by
    refine (measure_mono (whiteBadTrees_subset L hL)).trans ?_
    rw [hlaw]
    exact ENNReal.div_le_div_right ((measure_mono Set.inter_subset_right).trans htail) _
  refine (ENNReal.toReal_mono (by finiteness) hbound).trans ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  have hzR : 0 < z.toReal := ENNReal.toReal_pos hz hz'
  have hAreal : (A n : ℝ) ≤ (C : ℝ) * m n := by exact_mod_cast hnC
  have hpoly : 0 < (m n : ℝ) ^ r := by positivity
  have hnl' : c ≤ z.toReal * (m n : ℝ) ^ r := (div_le_iff₀ hpoly).mp hnl
  have hnum : ((A n + 1 : ℕ) : ℝ) * e + (m n : ℝ) * e ≤
      (C + 2 : ℝ) * m n * e := by
    push_cast
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  calc
    _ ≤ (C + 2 : ℝ) * m n * e / z.toReal := div_le_div_of_nonneg_right hnum hzR.le
    _ ≤ ((C + 2 : ℝ) / c) * ((m n : ℝ) ^ r * (m n : ℝ) * e) := by
      rw [div_le_iff₀ hzR, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
      convert mul_le_mul_of_nonneg_right hnl' (show 0 ≤ (C + 2 : ℝ) * m n * e by positivity)
        using 1 <;> ring

end BGW.Multitype.TwoType
