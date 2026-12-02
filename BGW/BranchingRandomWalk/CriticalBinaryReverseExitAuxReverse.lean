/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxMarked
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import all BGW.BranchingRandomWalk.CriticalUndershoot
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxSign
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxSign
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxMarked
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxLastMinimum
/-!
# Critical binary reverse exits
Reverse coordinates, non-junk conditioning, and the fixed-window joint limit interface.
-/
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace BGW.BranchingRandomWalk
open BGW.LocallyFinite
/-! ## First upper exits, stopped data and reverse coordinates -/
/-- The first time at which a path lies strictly above `L`. -/
private abbrev firstStrictAbove (L : ℝ) (S : ℕ → ℝ) : ℕ∞ :=
  MeasureTheory.hittingAfter (fun n (_ : Unit) => S n) (Set.Ioi L) 0 ()

private theorem binaryReverseExit_measurable_firstStrictAbove_path (L : ℝ) :
    Measurable (fun S : ℕ → ℝ => firstStrictAbove L S) := by
  let f : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    Filtration.const ℕ inferInstance le_rfl
  have hτ : IsStoppingTime f (fun S : ℕ → ℝ => firstStrictAbove L S) := by
    apply MeasureTheory.Adapted.isStoppingTime_hittingAfter
      (s := Set.Ioi L) (hu := fun n => measurable_pi_apply n)
    exact measurableSet_Ioi
  apply ENat.measurable_iff.mpr
  intro n
  exact hτ.measurableSet_eq n

private theorem binaryReverseExit_measurable_stoppedValue {Ω : Type*} [MeasurableSpace Ω]
    {u : ℕ → Ω → ℝ} (hu : ∀ n, Measurable (u n)) {τ : Ω → ℕ∞}
    (hτ : Measurable τ) :
    Measurable (fun ω => if τ ω = ⊤ then 0 else u (τ ω).toNat ω) := by
  intro s hs
  have heq : (fun ω => if τ ω = ⊤ then 0 else u (τ ω).toNat ω) ⁻¹' s =
      (τ ⁻¹' {⊤} ∩ (fun _ => (0 : ℝ)) ⁻¹' s) ∪
        ⋃ n : ℕ, τ ⁻¹' {(n : ℕ∞)} ∩ u n ⁻¹' s := by
    ext ω
    by_cases h : τ ω = ⊤
    · simp [h]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_singleton_iff]
      have hnat : (τ ω).toNat = n := by
        rw [← hn]
        exact ENat.toNat_natCast n
      simp only [h, ↓reduceIte, hnat]
      simp only [← hn, false_and, false_or]
      constructor
      · intro huω
        exact ⟨n, rfl, huω⟩
      · rintro ⟨i, hi, hui⟩
        have hni : n = i := by injection hi
        simpa [hni] using hui
  rw [heq]
  exact ((hτ (measurableSet_singleton _)).inter (measurable_const hs)).union
    (MeasurableSet.iUnion fun n => (hτ (measurableSet_singleton _)).inter (hu n hs))

/-- The first strict upper-exit overshoot, with zero fallback if no exit exists. -/
private abbrev pathStrictAboveOvershoot (L : ℝ) (S : ℕ → ℝ) : ℝ :=
  if firstStrictAbove L S = ⊤ then 0 else S (firstStrictAbove L S).toNat - L

/-- The last `K` reversed increments, with zero padding outside the available history. -/
private abbrev pathReversedStrictAboveIncrements
    (L : ℝ) (K : ℕ) (S : ℕ → ℝ) : Fin K → ℝ :=
  let τ := firstStrictAbove L S
  fun j => if τ = ⊤ then 0
    else if j.val + 1 ≤ τ.toNat then S τ.toNat - S (τ.toNat - (j.val + 1)) else 0

/-- The joint overshoot and reverse-window observation of a path. -/
private theorem binaryReverseExit_measurable_pathStrictAboveOvershoot (L : ℝ) :
    Measurable (pathStrictAboveOvershoot L) := by
  unfold pathStrictAboveOvershoot
  exact binaryReverseExit_measurable_stoppedValue
    (fun n => (measurable_pi_apply n).sub measurable_const)
    (binaryReverseExit_measurable_firstStrictAbove_path L)

private theorem binaryReverseExit_measurable_pathReversedStrictAboveIncrements (L : ℝ) (K : ℕ) :
    Measurable (pathReversedStrictAboveIncrements L K) := by
  apply Measurable.of_eval
  intro j
  unfold pathReversedStrictAboveIncrements
  apply binaryReverseExit_measurable_stoppedValue
    (u := fun n S => if j.val + 1 ≤ n then S n - S (n - (j.val + 1)) else 0)
    _ (binaryReverseExit_measurable_firstStrictAbove_path L)
  intro n
  by_cases h : j.val + 1 ≤ n
  · simp only [h, ite_true]
    exact (measurable_pi_apply n).sub (measurable_pi_apply (n - (j.val + 1)))
  · simp [h]

private abbrev pathStrictAboveReverseExit
    (L : ℝ) (K : ℕ) (S : ℕ → ℝ) : ℝ × (Fin K → ℝ) :=
  (pathStrictAboveOvershoot L S, pathReversedStrictAboveIncrements L K S)

/-- The overshoot of the ordinary walk. -/
private abbrev strictAboveOvershoot (L x : ℝ) (ξ : ℕ → ℝ) : ℝ :=
  pathStrictAboveOvershoot L (walkPositions x ξ)

/-- The reverse window of the ordinary walk. -/
private abbrev reversedStrictAboveIncrements
    (L x : ℝ) (K : ℕ) (ξ : ℕ → ℝ) : Fin K → ℝ :=
  pathReversedStrictAboveIncrements L K (walkPositions x ξ)

/-- The joint reverse observation of an ordinary walk. -/
private abbrev strictAboveReverseExit
    (L x : ℝ) (K : ℕ) (ξ : ℕ → ℝ) : ℝ × (Fin K → ℝ) :=
  (strictAboveOvershoot L x ξ, reversedStrictAboveIncrements L x K ξ)

/-- The joint reverse observation on the marked positive field. -/
private abbrev markedStrictAboveReverseExit (L x : ℝ) (K : ℕ)
    (m : CriticalMarkedField) : ℝ × (Fin K → ℝ) :=
  pathStrictAboveReverseExit L K (criticalMarkedPath x m)

/-- The event `K < τ` for an ordinary walk. -/
private abbrev strictAboveHistoryEvent (L x : ℝ) (K : ℕ) : Set (ℕ → ℝ) :=
  {ξ | (K : ℕ∞) < firstStrictAbove L (walkPositions x ξ)}

/-- The event `K < τ` on the marked positive field. -/
private abbrev markedStrictAboveHistoryEvent (L x : ℝ) (K : ℕ) : Set CriticalMarkedField :=
  {m | (K : ℕ∞) < firstStrictAbove L (criticalMarkedPath x m)}

/-- Under the positive law, the selected address is a surviving first upper exit. -/
private theorem ae_criticalPositiveMarkedSelectedExit {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    ∀ᵐ m ∂criticalPositiveMarkedFieldLaw x,
      criticalUpperExit L x m.1
        (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)) := by
  filter_upwards [ae_criticalPositiveMarkedCrossing hx hxL,
    ae_criticalPositiveMarkedRay hx] with m hcross hray
  let τ := criticalUpperSpineTime L x m
  obtain ⟨n, hn⟩ := hcross
  have hne : {n : ℕ | L < criticalMarkedPosition x m n}.Nonempty := ⟨n, hn⟩
  have hτ : L < criticalMarkedPosition x m τ := Nat.sInf_mem hne
  refine ⟨hray.1 τ, ?_, hτ⟩
  intro k hk
  rw [length_criticalSpineAddress] at hk
  have hle' : position x m.1 ((criticalSpineAddress m.2 τ).take k) ≤ L := by
    by_contra hnot
    have hmem : L < criticalMarkedPosition x m k := by
      unfold criticalMarkedPosition
      rw [← take_criticalSpineAddress m.2 hk.le]
      exact lt_of_not_ge hnot
    have hle : τ ≤ k := Nat.sInf_le hmem
    dsimp [τ] at hle
    omega
  refine ⟨?_, hle'⟩
  rw [take_criticalSpineAddress m.2 hk.le]
  exact hray.2 k

/-- The marked spine time agrees with the finite path hitting time almost surely. -/
private theorem ae_criticalUpperSpineTime_eq_firstStrictAbove {L x : ℝ}
    (hx : 0 ≤ x) (hxL : x < L) :
    ∀ᵐ m ∂criticalPositiveMarkedFieldLaw x,
      firstStrictAbove L (criticalMarkedPath x m) ≠ ⊤ ∧
        (firstStrictAbove L (criticalMarkedPath x m)).toNat = criticalUpperSpineTime L x m := by
  classical
  filter_upwards [ae_criticalPositiveMarkedCrossing hx hxL] with m hcross
  obtain ⟨n, hn⟩ := hcross
  have hex : ∃ n, L < criticalMarkedPath x m n := ⟨n, hn⟩
  have heq : firstStrictAbove L (criticalMarkedPath x m) =
      (criticalUpperSpineTime L x m : ℕ∞) := by
    unfold firstStrictAbove
    rw [MeasureTheory.hittingAfter_def]
    simp only [zero_le, true_and, Set.mem_Ioi]
    simp only [hex, ↓reduceIte]
    rfl
  refine ⟨by rw [heq]; exact ENat.natCast_ne_top _, ?_⟩
  exact congrArg ENat.toNat heq

/-- Positions reconstructed from stopped active reproduction and truncated directions. -/
private abbrev criticalStoppedMarkedPosition (x : ℝ) (d : CriticalStoppedSpineData) : ℕ → ℝ
  | 0 => x
  | n + 1 => criticalStoppedMarkedPosition x d n +
      match d.2.2 n with
      | Sum.inl r => r.2 (d.2.1 n - 1)
      | Sum.inr () => 0

/-- The stopped reconstruction agrees with the marked path through the exit. -/
private theorem criticalStoppedMarkedPosition_eq {L x : ℝ} (m : CriticalMarkedField)
    {n : ℕ} (hn : n ≤ criticalUpperSpineTime L x m)
    (hpresent : ∀ k ≤ n,
      Present (tree m.1) (criticalSpineAddress m.2 k)) :
    criticalStoppedMarkedPosition x (criticalStoppedSpineData L x m) n =
      criticalMarkedPosition x m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hn' : n ≤ criticalUpperSpineTime L x m := by omega
      have hp : ∀ k ≤ n, Present (tree m.1) (criticalSpineAddress m.2 k) :=
        fun k hk => hpresent k (by omega)
      unfold criticalStoppedMarkedPosition
      rw [ih hn' hp]
      have hpres : Present (tree m.1) (criticalSpineAddress m.2 (n + 1)) :=
        hpresent (n + 1) le_rfl
      rw [criticalSpineAddress_succ] at hpres
      have hb := binaryReverseExit_child_bounds_of_present_append hpres
      unfold criticalMarkedPosition
      rw [criticalSpineAddress_succ, binaryReverseExit_position_append_singleton]
      simp [criticalStoppedSpineData, restrictActive_displacement,
        hb.2, show n < criticalUpperSpineTime L x m by omega]

/-- An active sibling's absolute start is determined by the stopped projection. -/
private theorem criticalStoppedOffSpineStart_eq {L x : ℝ} (m : CriticalMarkedField)
    {kj : ℕ × ℕ} (hkj : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj)
    (hpresent : ∀ k ≤ kj.1,
      Present (tree m.1) (criticalSpineAddress m.2 k)) :
    criticalStoppedMarkedPosition x (criticalStoppedSpineData L x m) kj.1 +
        (m.1 (criticalSpineAddress m.2 kj.1)).2 (kj.2 - 1) =
      criticalOffSpineStart x m kj := by
  rw [criticalStoppedMarkedPosition_eq m hkj.1.le hpresent]
  unfold criticalMarkedPosition criticalOffSpineStart
  exact (binaryReverseExit_position_append_singleton x m.1
    (criticalSpineAddress m.2 kj.1) kj.2).symm

/-! ## Measurability and non-junk conditioning -/

/-- The ordinary reverse observation is measurable. -/
private theorem measurable_strictAboveReverseExit (L x : ℝ) (K : ℕ) :
    Measurable (strictAboveReverseExit L x K) := by
  have hpath : Measurable (walkPositions x) := by
    apply Measurable.of_eval
    exact measurable_walkPositions x
  exact (binaryReverseExit_measurable_pathStrictAboveOvershoot L).comp hpath |>.prodMk
    ((binaryReverseExit_measurable_pathReversedStrictAboveIncrements L K).comp hpath)

/-- The marked reverse observation is measurable. -/
private theorem measurable_markedStrictAboveReverseExit (L x : ℝ) (K : ℕ) :
    Measurable (markedStrictAboveReverseExit L x K) := by
  have hpath : Measurable (criticalMarkedPath x) := by
    apply Measurable.of_eval
    exact binaryReverseExit_measurable_markedPosition x
  exact (binaryReverseExit_measurable_pathStrictAboveOvershoot L).comp hpath |>.prodMk
    ((binaryReverseExit_measurable_pathReversedStrictAboveIncrements L K).comp hpath)

/-- The ordinary history event is measurable. -/
private theorem measurableSet_strictAboveHistoryEvent (L x : ℝ) (K : ℕ) :
    MeasurableSet (strictAboveHistoryEvent L x K) := by
  have hpath : Measurable (walkPositions x) := by
    apply Measurable.of_eval
    exact measurable_walkPositions x
  exact (MeasurableSet.of_discrete (s := {e : ℕ∞ | (K : ℕ∞) < e})).preimage
    ((binaryReverseExit_measurable_firstStrictAbove_path L).comp hpath)

/-- The marked history event is measurable. -/
private theorem measurableSet_markedStrictAboveHistoryEvent (L x : ℝ) (K : ℕ) :
    MeasurableSet (markedStrictAboveHistoryEvent L x K) := by
  have hpath : Measurable (criticalMarkedPath x) := by
    apply Measurable.of_eval
    exact binaryReverseExit_measurable_markedPosition x
  exact (MeasurableSet.of_discrete (s := {e : ℕ∞ | (K : ℕ∞) < e})).preimage
    ((binaryReverseExit_measurable_firstStrictAbove_path L).comp hpath)

/-- The ordinary critical walk crosses every higher barrier almost surely. The proof works from
every real start; `_hx` preserves the nonnegative-start domain. -/
private theorem ae_firstStrictAbove_ne_top_ordinary {x : ℝ} (_hx : 0 ≤ x) (L : ℝ) :
    ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw),
      firstStrictAbove L (walkPositions x ξ) ≠ ⊤ := by
  have hmean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    simp [hmean]
  obtain ⟨hmem, hcenter, hnondeg⟩ := critical_memLp_mean_nondeg (Measure.dirac 2) hm
  simp only [hmean] at hmem hcenter hnondeg
  let νp : ProbabilityMeasure ℝ := ⟨criticalBinaryStepLaw, criticalBinaryStepLaw_probability⟩
  have hrec := BGW.Probability.RealWalk.ae_partialSum_unbounded νp hmem hcenter hnondeg
  rw [BGW.Probability.RealWalk.coe_iidLaw] at hrec
  filter_upwards [hrec] with ξ hξ
  obtain ⟨n, hn⟩ := hξ.2 (L - x)
  have hpos : L < walkPositions x ξ n := by
    simp only [walkPositions]
    linarith
  intro htop
  have hno := (MeasureTheory.hittingAfter_eq_top_iff.mp htop) n (Nat.zero_le n)
  exact hno hpos

private theorem binaryReverseExit_transform_eq {x : ℝ} {Q R : Measure (ℕ → ℝ)}
    (hQ : IsCriticalPositiveWalkTransform Q x)
    (hR : IsCriticalPositiveWalkTransform R x) : Q = R := by
  let _ : IsProbabilityMeasure Q := hQ.1
  let _ : IsProbabilityMeasure R := hR.1
  let W : (ℕ → ℝ) → (ℕ → ℝ) := walkPositions x
  have hW : Measurable W := Measurable.of_eval (measurable_walkPositions x)
  have hprefix (J : Finset ℕ) :
      (Q.map W).map J.restrict = (R.map W).map J.restrict := by
    let n := J.sup id
    let e : J → Fin (n + 1) := fun j =>
      ⟨j.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) j.2)⟩
    let c : C((Fin (n + 1) → ℝ), (J → ℝ)) :=
      ⟨fun V j => V (e j), by fun_prop⟩
    have hc : Measurable c := c.continuous.measurable
    have hcomp : J.restrict ∘ W = c ∘
        (fun ξ => fun i : Fin (n + 1) => walkPositions x ξ i.val) := by
      funext ξ j
      rfl
    have hp : Measurable
        (fun ξ => fun i : Fin (n + 1) => walkPositions x ξ i.val) :=
      Measurable.of_eval (fun i => measurable_walkPositions x i.val)
    have hrestr : Measurable (J.restrict : (ℕ → ℝ) → (J → ℝ)) :=
      Measurable.of_eval (fun j : J => measurable_pi_apply j.1)
    have hleft : (Q.map W).map J.restrict =
        (Q.map (fun ξ => fun i : Fin (n + 1) => walkPositions x ξ i.val)).map c := by
      rw [Measure.map_map hrestr hW, Measure.map_map hc hp, hcomp]
    have hright : (R.map W).map J.restrict =
        (R.map (fun ξ => fun i : Fin (n + 1) => walkPositions x ξ i.val)).map c := by
      rw [Measure.map_map hrestr hW, Measure.map_map hc hp, hcomp]
    rw [hleft, hright]
    apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let g := f.compContinuous c
    have hgmeas : Measurable g := g.continuous.measurable
    have hgb : ∃ C : ℝ, ∀ y, |g y| ≤ C :=
      ⟨‖g‖, fun y => by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm y⟩
    have hQn := hQ.2 n g hgmeas hgb
    have hRn := hR.2 n g hgmeas hgb
    rw [integral_map hc.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_map hc.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    calc
      _ = ∫ ξ, g (fun i : Fin (n + 1) => walkPositions x ξ i.val) ∂Q :=
        integral_map hp.aemeasurable g.continuous.measurable.aestronglyMeasurable
      _ = _ := hQn
      _ = ∫ ξ, g (fun i : Fin (n + 1) => walkPositions x ξ i.val) ∂R := hRn.symm
      _ = _ := (integral_map hp.aemeasurable
        g.continuous.measurable.aestronglyMeasurable).symm
  have hmaps : Q.map W = R.map W := by
    let P : ∀ J : Finset ℕ, Measure (J → ℝ) := fun J => (Q.map W).map J.restrict
    apply IsProjectiveLimit.unique (P := P) (fun _ => rfl)
    intro J
    exact (hprefix J).symm
  let D : (ℕ → ℝ) → (ℕ → ℝ) := fun S n => S (n + 1) - S n
  have hD : Measurable D := Measurable.of_eval fun n =>
    (measurable_pi_apply (n + 1)).sub (measurable_pi_apply n)
  have hDW : D ∘ W = id := by
    funext ξ n
    simp [D, W, walkPositions_succ]
  calc
    Q = Q.map id := Measure.map_id.symm
    _ = Q.map (D ∘ W) := congrArg (Q.map ·) hDW.symm
    _ = (Q.map W).map D := (Measure.map_map hD hW).symm
    _ = (R.map W).map D := congrArg (Measure.map D) hmaps
    _ = R.map (D ∘ W) := Measure.map_map hD hW
    _ = R.map id := congrArg (R.map ·) hDW
    _ = R := Measure.map_id

/-- Every positive-walk transform crosses every higher barrier almost surely. -/
private theorem ae_firstStrictAbove_ne_top_positive {x : ℝ} (hx : 0 ≤ x)
    (Q : Measure (ℕ → ℝ)) (hQ : IsCriticalPositiveWalkTransform Q x) {L : ℝ} (hxL : x < L) :
    ∀ᵐ ξ ∂Q, firstStrictAbove L (walkPositions x ξ) ≠ ⊤ := by
  have hinc : Measurable (criticalMarkedIncrements x) := by
    apply Measurable.of_eval
    intro n
    exact binaryReverseExit_measurable_markedPosition x (n + 1) |>.sub
      (binaryReverseExit_measurable_markedPosition x n)
  have hpath : Measurable (walkPositions x) := Measurable.of_eval (measurable_walkPositions x)
  have hset : MeasurableSet {ξ : ℕ → ℝ |
      firstStrictAbove L (walkPositions x ξ) ≠ ⊤} :=
    (MeasurableSet.of_discrete (s := {e : ℕ∞ | e ≠ ⊤})).preimage
      ((binaryReverseExit_measurable_firstStrictAbove_path L).comp hpath)
  have hlaw : Q = (criticalPositiveMarkedFieldLaw x).map (criticalMarkedIncrements x) :=
    binaryReverseExit_transform_eq hQ
      (isCriticalPositiveWalkTransform_criticalMarkedLaw_map_increments hx)
  rw [hlaw, ae_map_iff hinc.aemeasurable hset]
  filter_upwards [ae_criticalPositiveMarkedCrossing hx hxL] with m hm
  rw [walkPositions_criticalMarkedIncrements]
  obtain ⟨n, hn⟩ := hm
  intro htop
  have hno := (MeasureTheory.hittingAfter_eq_top_iff.mp htop) n (Nat.zero_le n)
  exact hno hn

private theorem binaryReverseExit_tendsto_historyMass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : ℕ) (S : Ω → ℕ → ℝ) :
    Tendsto (fun L : ℝ => (μ {ω | (K : ℕ∞) < firstStrictAbove L (S ω)}).toReal)
      atTop (𝓝 1) := by
  let s : ℝ → Set Ω := fun L => {ω | (K : ℕ∞) < firstStrictAbove L (S ω)}
  have hmono : Monotone s := by
    intro L₁ L₂ hLL ω h₁
    change (K : ℕ∞) < firstStrictAbove L₁ (S ω) at h₁
    change (K : ℕ∞) < firstStrictAbove L₂ (S ω)
    by_contra h₂
    have hτ₂ : firstStrictAbove L₂ (S ω) ≤ (K : ℕ∞) := le_of_not_gt h₂
    obtain ⟨n, hn, hnpos⟩ := MeasureTheory.hittingAfter_le_iff.mp hτ₂
    have hτ₁ : firstStrictAbove L₁ (S ω) ≤ (n : ℕ∞) :=
      MeasureTheory.hittingAfter_le_of_mem hn.1 (lt_of_le_of_lt hLL hnpos)
    apply (not_le_of_gt h₁)
    apply hτ₁.trans
    exact_mod_cast hn.2
  have hunion : (⋃ L, s L) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    let L := 1 + ∑ k ∈ Finset.range (K + 1), |S ω k|
    have hLb (n : ℕ) (hn : n ≤ K) : S ω n ≤ L := by
      calc
        S ω n ≤ |S ω n| := le_abs_self _
        _ ≤ ∑ k ∈ Finset.range (K + 1), |S ω k| := by
          apply Finset.single_le_sum (fun i _ => abs_nonneg (S ω i))
          exact Finset.mem_range.mpr (by omega)
        _ ≤ L := by dsimp [L]; linarith
    have hgood : (K : ℕ∞) < firstStrictAbove L (S ω) := by
      by_contra hbad
      have hτ : firstStrictAbove L (S ω) ≤ (K : ℕ∞) := le_of_not_gt hbad
      obtain ⟨n, hn, hnpos⟩ := MeasureTheory.hittingAfter_le_iff.mp hτ
      have hnK : n ≤ K := by exact_mod_cast hn.2
      exact (not_le_of_gt hnpos) (hLb n hnK)
    exact Set.mem_iUnion.mpr ⟨L, hgood⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) (s := s) hmono
  rw [hunion, measure_univ] at ht
  exact (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (by simp)).2 ht

/-- The ordinary history mass tends to one for every fixed window. The proof works from every real
start; `_hx` preserves the nonnegative-start domain. -/
private theorem tendsto_strictAboveHistoryMass_ordinary {x : ℝ} (_hx : 0 ≤ x) (K : ℕ) :
    Tendsto (fun L : ℝ => ((Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw))
      (strictAboveHistoryEvent L x K)).toReal) atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  exact binaryReverseExit_tendsto_historyMass _ K (walkPositions x)

/-- The positive-walk history mass tends to one for every fixed window. `_hx` preserves the
nonnegative-start domain even though this private proof does not use the bound. -/
private theorem tendsto_strictAboveHistoryMass_positive {x : ℝ} (_hx : 0 ≤ x)
    (Q : Measure (ℕ → ℝ)) (hQ : IsCriticalPositiveWalkTransform Q x) (K : ℕ) :
    Tendsto (fun L : ℝ => (Q (strictAboveHistoryEvent L x K)).toReal) atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure Q := hQ.1
  exact binaryReverseExit_tendsto_historyMass Q K (walkPositions x)

/-- The marked history mass tends to one for every fixed window. -/
private theorem tendsto_markedStrictAboveHistoryMass {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    Tendsto (fun L : ℝ => (criticalPositiveMarkedFieldLaw x
      (markedStrictAboveHistoryEvent L x K)).toReal) atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure (criticalPositiveMarkedFieldLaw x) :=
    criticalPositiveMarkedFieldLaw_probability hx
  exact binaryReverseExit_tendsto_historyMass _ K (criticalMarkedPath x)

/-- Ordinary history mass is eventually strictly positive. -/
private theorem eventually_strictAboveHistoryMass_pos_ordinary {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, 0 < (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)
      (strictAboveHistoryEvent L x K)).toReal := by
  filter_upwards [(tendsto_order.1
    (tendsto_strictAboveHistoryMass_ordinary hx K)).1 0 zero_lt_one] with L hL
  exact hL

/-- Positive-walk history mass is eventually strictly positive. -/
private theorem eventually_strictAboveHistoryMass_pos_positive {x : ℝ} (hx : 0 ≤ x)
    (Q : Measure (ℕ → ℝ)) (hQ : IsCriticalPositiveWalkTransform Q x) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, 0 < (Q (strictAboveHistoryEvent L x K)).toReal := by
  filter_upwards [(tendsto_order.1
    (tendsto_strictAboveHistoryMass_positive hx Q hQ K)).1 0 zero_lt_one] with L hL
  exact hL

/-- Marked history mass is eventually strictly positive. -/
private theorem eventually_markedStrictAboveHistoryMass_pos {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, 0 < (criticalPositiveMarkedFieldLaw x
      (markedStrictAboveHistoryEvent L x K)).toReal := by
  filter_upwards [(tendsto_order.1
    (tendsto_markedStrictAboveHistoryMass hx K)).1 0 zero_lt_one] with L hL
  exact hL

/-- Conditional reverse expectation for an ordinary or positive walk. -/
private abbrev strictAboveReverseExitConditionalExpectation (Q : Measure (ℕ → ℝ))
    (L x : ℝ) (K : ℕ) (F : ℝ × (Fin K → ℝ) → ℝ) : ℝ :=
  (∫ ξ in strictAboveHistoryEvent L x K, F (strictAboveReverseExit L x K ξ) ∂Q) /
    (Q (strictAboveHistoryEvent L x K)).toReal

/-- Conditional reverse expectation under the marked positive law, with `(L x)` order. -/
private abbrev criticalMarkedReverseExitConditionalExpectation (L x : ℝ) (K : ℕ)
    (F : ℝ × (Fin K → ℝ) → ℝ) : ℝ :=
  (∫ m in markedStrictAboveHistoryEvent L x K,
    F (markedStrictAboveReverseExit L x K m) ∂criticalPositiveMarkedFieldLaw x) /
    (criticalPositiveMarkedFieldLaw x (markedStrictAboveHistoryEvent L x K)).toReal

/-- `_hfin` and `_hint` preserve the finite-mass conditioning domain with an integrable
observation; the algebraic identity needs neither premise. -/
@[nolint unusedArguments]
private theorem integral_eq_strictAboveConditionalExpectation_mul {Q : Measure (ℕ → ℝ)}
    {L x : ℝ} {K : ℕ} {F : ℝ × (Fin K → ℝ) → ℝ}
    (hmass : 0 < (Q (strictAboveHistoryEvent L x K)).toReal)
    (_hfin : Q (strictAboveHistoryEvent L x K) ≠ ⊤)
    (_hint : IntegrableOn (fun ξ => F (strictAboveReverseExit L x K ξ))
      (strictAboveHistoryEvent L x K) Q) :
    ∫ ξ in strictAboveHistoryEvent L x K, F (strictAboveReverseExit L x K ξ) ∂Q =
      strictAboveReverseExitConditionalExpectation Q L x K F *
        (Q (strictAboveHistoryEvent L x K)).toReal := by
  have hmass0 : (Q (strictAboveHistoryEvent L x K)).toReal ≠ 0 := ne_of_gt hmass
  simp only [strictAboveReverseExitConditionalExpectation]
  exact (div_mul_cancel₀ _ hmass0).symm

/-- `_hfin` and `_hint` preserve the finite-mass conditioning domain with an integrable
observation; the algebraic identity needs neither premise. -/
@[nolint unusedArguments]
private theorem integral_eq_markedStrictAboveConditionalExpectation_mul
    {L x : ℝ} {K : ℕ} {F : ℝ × (Fin K → ℝ) → ℝ}
    (hmass : 0 < (criticalPositiveMarkedFieldLaw x
      (markedStrictAboveHistoryEvent L x K)).toReal)
    (_hfin : criticalPositiveMarkedFieldLaw x
      (markedStrictAboveHistoryEvent L x K) ≠ ⊤)
    (_hint : IntegrableOn (fun m => F (markedStrictAboveReverseExit L x K m))
      (markedStrictAboveHistoryEvent L x K) (criticalPositiveMarkedFieldLaw x)) :
    ∫ m in markedStrictAboveHistoryEvent L x K,
        F (markedStrictAboveReverseExit L x K m) ∂criticalPositiveMarkedFieldLaw x =
      criticalMarkedReverseExitConditionalExpectation L x K F *
        (criticalPositiveMarkedFieldLaw x
          (markedStrictAboveHistoryEvent L x K)).toReal := by
  have hmass0 : (criticalPositiveMarkedFieldLaw x
      (markedStrictAboveHistoryEvent L x K)).toReal ≠ 0 := ne_of_gt hmass
  simp only [criticalMarkedReverseExitConditionalExpectation]
  exact (div_mul_cancel₀ _ hmass0).symm

/-! ## Renewal identification and the fixed-window joint limit -/

/-- The last weak new-minimum time, totalized by `Nat.sSup` outside the finite case. -/
private abbrev lastNewMinimumTime (S : ℕ → ℝ) : ℕ :=
  sSup {n : ℕ | 1 ≤ n ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → S n ≤ S i}

/-- The last-minimum time is measurable. -/
private theorem measurable_lastNewMinimumTime : Measurable lastNewMinimumTime := by
  let A : (ℕ → ℝ) → Set ℕ := fun S =>
    {n : ℕ | 1 ≤ n ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → S n ≤ S i}
  change Measurable (fun S => sSup (A S))
  have hqual (m : ℕ) : MeasurableSet {S : ℕ → ℝ | 1 ≤ m ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ m → S m ≤ S i} := by
    by_cases hm : 1 ≤ m
    · rw [show {S : ℕ → ℝ | 1 ≤ m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ m → S m ≤ S i} =
          ⋂ i : ℕ, ⋂ (_ : 1 ≤ i), ⋂ (_ : i ≤ m), {S : ℕ → ℝ | S m ≤ S i} by
        ext S
        simp [hm]]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => measurableSet_le
          (measurable_pi_apply m) (measurable_pi_apply i)
    · simp [hm]
  have hbounded (n : ℕ) : MeasurableSet {S : ℕ → ℝ | ∀ m ∈ A S, m ≤ n} := by
    rw [show {S : ℕ → ℝ | ∀ m ∈ A S, m ≤ n} =
        ⋂ m : ℕ, if m ≤ n then Set.univ else {S : ℕ → ℝ | 1 ≤ m ∧
          ∀ i : ℕ, 1 ≤ i → i ≤ m → S m ≤ S i}ᶜ by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      change (∀ m, (1 ≤ m ∧ ∀ i, 1 ≤ i → i ≤ m → S m ≤ S i) → m ≤ n) ↔ _
      apply forall_congr'
      intro m
      by_cases hmn : m ≤ n <;> simp [hmn]]
    apply MeasurableSet.iInter
    intro m
    by_cases hmn : m ≤ n
    · simp [hmn]
    · simpa [hmn] using (hqual m).compl
  have hbdd : MeasurableSet {S : ℕ → ℝ | BddAbove (A S)} := by
    rw [show {S : ℕ → ℝ | BddAbove (A S)} =
        ⋃ n : ℕ, {S : ℕ → ℝ | ∀ m ∈ A S, m ≤ n} by
      ext S
      simp [bddAbove_def]]
    exact MeasurableSet.iUnion hbounded
  have hzero : MeasurableSet {S : ℕ → ℝ | ∀ m ∈ A S, m = 0} := by
    simpa only [Nat.le_zero] using hbounded 0
  apply measurable_to_nat
  intro S0
  generalize sSup (A S0) = n
  cases n with
  | zero =>
      change MeasurableSet {S : ℕ → ℝ | sSup (A S) = 0}
      rw [show {S : ℕ → ℝ | sSup (A S) = 0} =
          {S : ℕ → ℝ | ¬BddAbove (A S)} ∪ {S : ℕ → ℝ | ∀ m ∈ A S, m = 0} by
        ext S
        constructor
        · intro hs
          by_cases hb : BddAbove (A S)
          · right
            intro m hm
            have hle := le_csSup hb hm
            rw [hs] at hle
            exact Nat.eq_zero_of_le_zero hle
          · exact Or.inl hb
        · rintro (hb | hz)
          · exact Nat.sSup_of_not_bddAbove hb
          · by_cases hne : (A S).Nonempty
            · apply le_antisymm ?_ (Nat.zero_le _)
              exact csSup_le hne (fun m hm => Nat.le_of_eq (hz m hm))
            · simp [Set.not_nonempty_iff_eq_empty.mp hne]]
      exact hbdd.compl.union hzero
  | succ n =>
      change MeasurableSet {S : ℕ → ℝ | sSup (A S) = n + 1}
      rw [show {S : ℕ → ℝ | sSup (A S) = n + 1} =
          {S : ℕ → ℝ | 1 ≤ n + 1 ∧
            ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → S (n + 1) ≤ S i} ∩
          {S : ℕ → ℝ | ∀ m ∈ A S, m ≤ n + 1} by
        ext S
        constructor
        · intro hs
          change sSup (A S) = n + 1 at hs
          have hb : BddAbove (A S) := by
            by_contra hu
            rw [Nat.sSup_of_not_bddAbove hu] at hs
            omega
          have hne : (A S).Nonempty := by
            apply Set.nonempty_iff_ne_empty.mpr
            intro he
            rw [he] at hs
            simp at hs
          have hmem : n + 1 ∈ A S := by
            rw [← hs]
            exact Nat.sSup_mem hne hb
          refine ⟨hmem, ?_⟩
          intro m hm
          have hle := le_csSup hb hm
          rwa [hs] at hle
        · rintro ⟨hmem, hub⟩
          change n + 1 ∈ A S at hmem
          change ∀ m ∈ A S, m ≤ n + 1 at hub
          apply le_antisymm
          · exact csSup_le ⟨n + 1, hmem⟩ hub
          · exact le_csSup ⟨n + 1, hub⟩ hmem]
      exact (hqual (n + 1)).inter (hbounded (n + 1))

/-- The `K`-window of the reverse limit. -/
private abbrev reverseExitLimitObservation
    (K : ℕ) (p : ℝ × (ℕ → ℝ)) : ℝ × (Fin K → ℝ) :=
  (p.1 * p.2 (lastNewMinimumTime p.2), fun j => p.2 (j.val + 1))

/-- The reverse-limit observation is measurable. -/
private theorem binaryReverseExit_measurable_reverseExitLimitObservation (K : ℕ) :
    Measurable (reverseExitLimitObservation K) := by
  have hlast : Measurable (fun p : ℝ × (ℕ → ℝ) => p.2 (lastNewMinimumTime p.2)) := by
    intro s hs
    rw [show (fun p : ℝ × (ℕ → ℝ) => p.2 (lastNewMinimumTime p.2)) ⁻¹' s =
        ⋃ n : ℕ, {p : ℝ × (ℕ → ℝ) | lastNewMinimumTime p.2 = n} ∩
          (fun p : ℝ × (ℕ → ℝ) => p.2 n) ⁻¹' s by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hp
        exact ⟨lastNewMinimumTime p.2, ⟨rfl, hp⟩⟩
      · rintro ⟨n, hn, hp⟩
        rw [hn]
        exact hp]
    apply MeasurableSet.iUnion
    intro n
    exact ((measurable_lastNewMinimumTime.comp measurable_snd)
      (measurableSet_singleton n)).inter (((measurable_pi_apply n).comp measurable_snd) hs)
  exact (measurable_fst.mul hlast).prodMk (Measurable.of_eval fun j =>
    (measurable_pi_apply (j.val + 1)).comp measurable_snd)

/-- Bounded measurable tests with countable discontinuities only on the source domain. -/
private abbrev ReverseExitTest (K : ℕ) (F : ℝ × (Fin K → ℝ) → ℝ) : Prop :=
  Measurable F ∧ (∃ C : ℝ, ∀ z, |F z| ≤ C) ∧
    ∀ z : Fin K → ℝ, (∀ j, 0 ≤ z j) →
      {t : ℝ | 0 < t ∧ ¬ContinuousAt (fun t => F (t, z)) t}.Countable

/-- The first strict ascending ladder height of the ordinary zero-start walk. -/
private abbrev criticalFirstStrictAscendingLadderHeight (ξ : ℕ → ℝ) : ℝ :=
  pathStrictAboveOvershoot 0 (walkPositions 0 ξ)

/-- The first strict ascending ladder height is integrable. -/
private theorem binaryReverseExit_integrable_firstStrictAscendingLadderHeight :
    Integrable criticalFirstStrictAscendingLadderHeight
      (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) := by
  exact binaryReverseExit_integrable_pathStrictAboveOvershoot

/-- The first strict ascending ladder height is integrable. -/
private theorem integrable_criticalFirstStrictAscendingLadderHeight :
    Integrable criticalFirstStrictAscendingLadderHeight
      (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) := by
  exact binaryReverseExit_integrable_firstStrictAscendingLadderHeight

/-- The mean first strict ascending ladder height of the ordinary critical walk. -/
private abbrev criticalFirstLadderHeightMean : ℝ :=
  ∫ ξ, criticalFirstStrictAscendingLadderHeight ξ
    ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)

/-- The mean first strict ascending ladder height is finite and strictly positive. -/
private theorem criticalFirstLadderHeightMean_pos : 0 < criticalFirstLadderHeightMean := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  have hpos : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw),
      0 < criticalFirstStrictAscendingLadderHeight ξ := by
    filter_upwards [ae_firstStrictAbove_ne_top_ordinary (le_refl 0) 0] with ξ hfin
    unfold criticalFirstStrictAscendingLadderHeight pathStrictAboveOvershoot
    rw [ite_eq_right hfin, sub_zero]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top hfin
    change walkPositions 0 ξ (firstStrictAbove 0 (walkPositions 0 ξ)).untopA ∈
      Set.Ioi 0 at hmem
    rw [← hn] at hmem ⊢
    have hnat : (↑n : ℕ∞).untopA = n := by
      have hcoe : ((↑n : ℕ∞).untopA : ℕ∞) = ↑n := by
        rw [WithTop.untopA_eq_untop (ENat.natCast_ne_top n)]
        exact WithTop.coe_untop (α := ℕ) (↑n) (ENat.natCast_ne_top n)
      exact ENat.natCast_inj.mp hcoe
    have hmem' : walkPositions 0 ξ n ∈ Set.Ioi 0 := hnat ▸ hmem
    change 0 < walkPositions 0 ξ n
    simp only [Set.mem_Ioi] at hmem'
    linarith [hmem']
  have hnonneg := hpos.mono fun ξ hξ => hξ.le
  apply (integral_pos_iff_support_of_nonneg_ae hnonneg
    integrable_criticalFirstStrictAscendingLadderHeight).2
  have hsupport : Function.support criticalFirstStrictAscendingLadderHeight =ᵐ[
      Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)] Set.univ := by
    filter_upwards [hpos] with ξ hξ
    simp only [Function.mem_support, Set.mem_univ]
    exact eq_true (ne_of_gt hξ)
  rw [measure_congr hsupport, measure_univ]
  exact zero_lt_one

/-- The height at the last weak new minimum. -/
private abbrev criticalLastNewMinimumHeight (S : ℕ → ℝ) : ℝ :=
  S (lastNewMinimumTime S)

private theorem binaryReverseExit_measurable_lastNewMinimumHeight :
    Measurable criticalLastNewMinimumHeight := by
  intro s hs
  rw [show criticalLastNewMinimumHeight ⁻¹' s =
      ⋃ n : ℕ, {S : ℕ → ℝ | lastNewMinimumTime S = n} ∩
        (fun S : ℕ → ℝ => S n) ⁻¹' s by
    ext S
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hS
      exact ⟨lastNewMinimumTime S, ⟨rfl, hS⟩⟩
    · rintro ⟨n, hn, hS⟩
      rw [show criticalLastNewMinimumHeight S = S n from hn ▸ rfl]
      exact hS]
  exact MeasurableSet.iUnion fun n =>
    (measurable_lastNewMinimumTime (measurableSet_singleton n)).inter
      ((measurable_pi_apply n) hs)

/-- The path law induced by the distinguished zero-start positive-walk transform. -/
private abbrev criticalZeroStartPositivePathLaw : Measure (ℕ → ℝ) :=
  criticalZeroStartPositiveWalkLaw.map (walkPositions 0)

/-- The distinguished zero-start marked law pushes forward to the zero-start positive path law. -/
private theorem binaryReverseExit_map_markedPath_zero :
    (criticalPositiveMarkedFieldLaw 0).map (criticalMarkedPath 0) =
      criticalZeroStartPositivePathLaw := by
  have hinc : Measurable (criticalMarkedIncrements 0) := by
    apply Measurable.of_eval
    intro n
    exact binaryReverseExit_measurable_markedPosition 0 (n + 1) |>.sub
      (binaryReverseExit_measurable_markedPosition 0 n)
  have hlaw : (criticalPositiveMarkedFieldLaw 0).map (criticalMarkedIncrements 0) =
      criticalZeroStartPositiveWalkLaw :=
    binaryReverseExit_transform_eq
      (isCriticalPositiveWalkTransform_criticalMarkedLaw_map_increments (le_refl 0))
      isCriticalPositiveWalkTransform_zeroStart
  unfold criticalZeroStartPositivePathLaw
  rw [← hlaw, Measure.map_map (Measurable.of_eval (measurable_walkPositions 0)) hinc]
  simp only [Function.comp_def, walkPositions_criticalMarkedIncrements]

/-- Tanaka's identity equates the last-minimum mean with the first ladder-height mean. -/
private theorem integral_criticalLastNewMinimumHeight :
    ∫ S, criticalLastNewMinimumHeight S ∂criticalZeroStartPositivePathLaw =
      criticalFirstLadderHeightMean := by
  exact binaryReverseExit_integral_lastMinimum (binaryReverseExit_measurable_pathStrictAboveOvershoot 0 |>.comp
    (Measurable.of_eval (measurable_walkPositions 0)))

private theorem binaryReverseExit_ae_lastNewMinimumHeight_nonneg :
    0 ≤ᵐ[criticalZeroStartPositivePathLaw] criticalLastNewMinimumHeight := by
  have hpath : Measurable (criticalMarkedPath 0) :=
    Measurable.of_eval (binaryReverseExit_measurable_markedPosition 0)
  have hset : MeasurableSet {S : ℕ → ℝ | 0 ≤ criticalLastNewMinimumHeight S} :=
    measurableSet_le measurable_const binaryReverseExit_measurable_lastNewMinimumHeight
  rw [← binaryReverseExit_map_markedPath_zero]
  change ∀ᵐ S ∂(criticalPositiveMarkedFieldLaw 0).map (criticalMarkedPath 0),
    0 ≤ criticalLastNewMinimumHeight S
  rw [ae_map_iff hpath.aemeasurable hset]
  filter_upwards [ae_criticalPositiveMarkedRay (le_refl 0)] with m hm
  exact hm.2 (lastNewMinimumTime (criticalMarkedPath 0 m))

/-- The last-minimum height is integrable under the zero-start positive path law. -/
private theorem integrable_criticalLastNewMinimumHeight :
    Integrable criticalLastNewMinimumHeight criticalZeroStartPositivePathLaw := by
  by_contra hnon
  have hzero := integral_undef hnon
  have hpos := criticalFirstLadderHeightMean_pos
  rw [integral_criticalLastNewMinimumHeight] at hzero
  exact (ne_of_gt hpos) hzero

/-- The path law biased by last-minimum height and normalized by the first ladder mean. -/
private abbrev criticalRenewalBiasedPathLaw : Measure (ℕ → ℝ) :=
  criticalZeroStartPositivePathLaw.withDensity (fun S =>
    ENNReal.ofReal (criticalLastNewMinimumHeight S / criticalFirstLadderHeightMean))

/-- The normalized renewal-biased path law has mass one. -/
private theorem binaryReverseExit_renewalBiasedPathLaw_probability :
    IsProbabilityMeasure criticalRenewalBiasedPathLaw := by
  have hnn := binaryReverseExit_ae_lastNewMinimumHeight_nonneg
  have hmean := criticalFirstLadderHeightMean_pos
  constructor
  unfold criticalRenewalBiasedPathLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun S => criticalLastNewMinimumHeight S /
      criticalFirstLadderHeightMean) criticalZeroStartPositivePathLaw :=
    integrable_criticalLastNewMinimumHeight.div_const _
  have hnonneg : 0 ≤ᵐ[criticalZeroStartPositivePathLaw] fun S =>
      criticalLastNewMinimumHeight S / criticalFirstLadderHeightMean :=
    hnn.mono fun S hS => div_nonneg hS hmean.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, integral_div,
    integral_criticalLastNewMinimumHeight, div_self hmean.ne']
  exact ENNReal.ofReal_one

/-- Integral form of the normalized `ζ_{\widetildeσ}`-bias characterization. `_hF` and `_hbound`
preserve the measurable bounded-test domain used to interchange the bias and integration;
the algebraic rewriting here does not invoke them. -/
private theorem binaryReverseExit_integral_renewalBiasedPathLaw {F : (ℕ → ℝ) → ℝ}
    (_hF : Measurable F) (_hbound : ∃ C : ℝ, ∀ S, |F S| ≤ C) :
    ∫ S, F S ∂criticalRenewalBiasedPathLaw =
      (∫ S, criticalLastNewMinimumHeight S * F S ∂criticalZeroStartPositivePathLaw) /
        criticalFirstLadderHeightMean := by
  have hnn : 0 ≤ᵐ[criticalZeroStartPositivePathLaw] criticalLastNewMinimumHeight := by
    have hpath : Measurable (criticalMarkedPath 0) :=
      Measurable.of_eval (binaryReverseExit_measurable_markedPosition 0)
    have hset : MeasurableSet {S : ℕ → ℝ | 0 ≤ criticalLastNewMinimumHeight S} :=
      measurableSet_le measurable_const binaryReverseExit_measurable_lastNewMinimumHeight
    rw [← binaryReverseExit_map_markedPath_zero]
    change ∀ᵐ S ∂(criticalPositiveMarkedFieldLaw 0).map (criticalMarkedPath 0),
      0 ≤ criticalLastNewMinimumHeight S
    rw [ae_map_iff hpath.aemeasurable hset]
    filter_upwards [ae_criticalPositiveMarkedRay (le_refl 0)] with m hm
    exact hm.2 (lastNewMinimumTime (criticalMarkedPath 0 m))
  have hmean := criticalFirstLadderHeightMean_pos
  have hd : Measurable (fun S => ENNReal.ofReal
      (criticalLastNewMinimumHeight S / criticalFirstLadderHeightMean)) :=
    ENNReal.measurable_ofReal.comp (binaryReverseExit_measurable_lastNewMinimumHeight.div measurable_const)
  rw [criticalRenewalBiasedPathLaw,
    integral_withDensity_eq_integral_toReal_smul hd
      (ae_of_all _ fun S => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ S, (criticalLastNewMinimumHeight S / criticalFirstLadderHeightMean) * F S
        ∂criticalZeroStartPositivePathLaw := by
      apply integral_congr_ae
      filter_upwards [hnn] with S hS
      rw [ENNReal.toReal_ofReal (div_nonneg hS hmean.le)]
      rfl
    _ = ∫ S, (criticalLastNewMinimumHeight S * F S) / criticalFirstLadderHeightMean
        ∂criticalZeroStartPositivePathLaw := by
      congr 1
      funext S
      ring
    _ = _ := by rw [integral_div]

/-- The degenerate `K = 0` limit follows by projecting the `K = 1` statement. -/
private theorem tendsto_strictAboveReverseExitConditionalExpectation_zero_of_one
    (Q : Measure (ℕ → ℝ)) (hq : IsProbabilityMeasure Q) (x : ℝ)
    (Λ : Measure (ℝ × (ℕ → ℝ)))
    (hmass0 : Tendsto (fun L : ℝ => (Q (strictAboveHistoryEvent L x 0)).toReal)
      atTop (𝓝 1))
    (hmass1 : Tendsto (fun L : ℝ => (Q (strictAboveHistoryEvent L x 1)).toReal)
      atTop (𝓝 1))
    (hone : ∀ F : ℝ × (Fin 1 → ℝ) → ℝ, ReverseExitTest 1 F →
      Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation Q L x 1 F)
        atTop (𝓝 (∫ p, F (reverseExitLimitObservation 1 p) ∂Λ)))
    (F : ℝ × (Fin 0 → ℝ) → ℝ) (hF : ReverseExitTest 0 F) :
    Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation Q L x 0 F)
      atTop (𝓝 (∫ p, F (reverseExitLimitObservation 0 p) ∂Λ)) := by

  let _ : IsProbabilityMeasure Q := hq
  let z0 : Fin 0 → ℝ := fun j => Fin.elim0 j
  let G : ℝ × (Fin 1 → ℝ) → ℝ := fun p => F (p.1, z0)
  have hG : ReverseExitTest 1 G := by
    refine ⟨hF.1.comp (measurable_fst.prodMk measurable_const), ?_, ?_⟩
    · obtain ⟨C, hC⟩ := hF.2.1
      exact ⟨C, fun z => hC _⟩
    · intro z hz
      have hz0 : ∀ j, 0 ≤ z0 j := fun j => Fin.elim0 j
      simpa only [G, z0] using hF.2.2 z0 hz0
  have hlimrel (p : ℝ × (ℕ → ℝ)) :
      G (reverseExitLimitObservation 1 p) = F (reverseExitLimitObservation 0 p) := by
    exact congrArg F (Prod.ext rfl (Subsingleton.elim _ _))
  have hobs (L : ℝ) (ξ : ℕ → ℝ) :
      G (strictAboveReverseExit L x 1 ξ) = F (strictAboveReverseExit L x 0 ξ) := by
    exact congrArg F (Prod.ext rfl (Subsingleton.elim _ _))
  have hE0 (L : ℝ) : MeasurableSet (strictAboveHistoryEvent L x 0) :=
    measurableSet_strictAboveHistoryEvent L x 0
  have hE1 (L : ℝ) : MeasurableSet (strictAboveHistoryEvent L x 1) :=
    measurableSet_strictAboveHistoryEvent L x 1
  have hsubset (L : ℝ) : strictAboveHistoryEvent L x 1 ⊆ strictAboveHistoryEvent L x 0 := by
    intro ξ hξ
    change (0 : ℕ∞) < firstStrictAbove L (walkPositions x ξ)
    change (1 : ℕ∞) < firstStrictAbove L (walkPositions x ξ) at hξ
    have h01 : (0 : ℕ∞) < 1 := by exact_mod_cast Nat.zero_lt_one
    exact h01.trans hξ
  obtain ⟨C, hC⟩ := hF.2.1
  have hmeas (L : ℝ) : Measurable (fun ξ => F (strictAboveReverseExit L x 0 ξ)) :=
    hF.1.comp (measurable_strictAboveReverseExit L x 0)
  have hint (L : ℝ) : IntegrableOn (fun ξ => F (strictAboveReverseExit L x 0 ξ))
      (strictAboveHistoryEvent L x 0) Q :=
    IntegrableOn.of_bound (measure_lt_top _ _) (hmeas L).aestronglyMeasurable.restrict C
      (ae_of_all _ fun ξ => by simpa [Real.norm_eq_abs] using hC _)
  have hdiff (L : ℝ) :
      (∫ ξ in strictAboveHistoryEvent L x 0, F (strictAboveReverseExit L x 0 ξ) ∂Q) -
        (∫ ξ in strictAboveHistoryEvent L x 1, G (strictAboveReverseExit L x 1 ξ) ∂Q) =
      ∫ ξ in strictAboveHistoryEvent L x 0 \ strictAboveHistoryEvent L x 1,
        F (strictAboveReverseExit L x 0 ξ) ∂Q := by
    rw [show (∫ ξ in strictAboveHistoryEvent L x 1, G (strictAboveReverseExit L x 1 ξ) ∂Q) =
        ∫ ξ in strictAboveHistoryEvent L x 1, F (strictAboveReverseExit L x 0 ξ) ∂Q from
      setIntegral_congr_fun (hE1 L) (fun ξ hξ => hobs L ξ),
      setIntegral_sdiff (hE1 L) (hint L) (hsubset L)]
  have hmeasure (L : ℝ) :
      (Q (strictAboveHistoryEvent L x 0 \ strictAboveHistoryEvent L x 1)).toReal =
        (Q (strictAboveHistoryEvent L x 0)).toReal -
          (Q (strictAboveHistoryEvent L x 1)).toReal := by
    rw [measure_sdiff (hsubset L) (hE1 L).nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono (hsubset L)) (measure_ne_top _ _)]
  have hRbound (L : ℝ) :
      |∫ ξ in strictAboveHistoryEvent L x 0 \ strictAboveHistoryEvent L x 1,
          F (strictAboveReverseExit L x 0 ξ) ∂Q| ≤
        C * ((Q (strictAboveHistoryEvent L x 0)).toReal -
          (Q (strictAboveHistoryEvent L x 1)).toReal) := by
    let μ := Q.restrict (strictAboveHistoryEvent L x 0 \ strictAboveHistoryEvent L x 1)
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := C)
      (f := fun ξ => F (strictAboveReverseExit L x 0 ξ))
      (ae_of_all _ fun ξ => by simpa [Real.norm_eq_abs] using hC _)
    simpa only [Real.norm_eq_abs, μ, Measure.real, Measure.restrict_apply_univ, hmeasure] using h
  have hR : Tendsto (fun L : ℝ =>
      ∫ ξ in strictAboveHistoryEvent L x 0 \ strictAboveHistoryEvent L x 1,
        F (strictAboveReverseExit L x 0 ξ) ∂Q) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    apply squeeze_zero (fun L => abs_nonneg _) hRbound
    simpa using tendsto_const_nhds.mul (hmass0.sub hmass1)
  have hN1 : Tendsto (fun L : ℝ =>
      ∫ ξ in strictAboveHistoryEvent L x 1, G (strictAboveReverseExit L x 1 ξ) ∂Q)
      atTop (𝓝 (∫ p, G (reverseExitLimitObservation 1 p) ∂Λ)) := by
    have hmul := (hone G hG).mul hmass1
    simp only [mul_one] at hmul
    apply hmul.congr'
    filter_upwards [(tendsto_order.1 hmass1).1 0 zero_lt_one] with L hL
    rw [strictAboveReverseExitConditionalExpectation]
    exact div_mul_cancel₀ _ (ne_of_gt hL)
  have hN0 : Tendsto (fun L : ℝ =>
      ∫ ξ in strictAboveHistoryEvent L x 0, F (strictAboveReverseExit L x 0 ξ) ∂Q)
      atTop (𝓝 (∫ p, G (reverseExitLimitObservation 1 p) ∂Λ)) := by
    have hadd := hN1.add hR
    simp only [add_zero] at hadd
    apply hadd.congr'
    filter_upwards with L
    have h := hdiff L
    linarith
  have hfinal := hN0.div hmass0 (by simp)
  simp only [div_one] at hfinal
  rw [show (∫ p, G (reverseExitLimitObservation 1 p) ∂Λ) =
      ∫ p, F (reverseExitLimitObservation 0 p) ∂Λ from
    integral_congr_ae (ae_of_all _ hlimrel)] at hfinal
  exact hfinal

/-- A root already above the barrier gives exit time zero. -/
private theorem firstStrictAbove_of_root {L x : ℝ} (hLx : L < x) (ξ : ℕ → ℝ) :
    firstStrictAbove L (walkPositions x ξ) = 0 := by
  apply le_antisymm
  · apply MeasureTheory.hittingAfter_le_of_mem (i := 0) (by simp)
    simpa only [walkPositions_zero, Set.mem_Ioi] using hLx
  · exact bot_le

/-- A root already above the barrier gives the exact root overshoot. -/
private theorem strictAboveOvershoot_of_root {L x : ℝ} (hLx : L < x) (ξ : ℕ → ℝ) :
    strictAboveOvershoot L x ξ = x - L := by
  simp [strictAboveOvershoot, pathStrictAboveOvershoot,
    firstStrictAbove_of_root hLx]

/-- At exit time zero every reversed increment uses its zero fallback. -/
private theorem reversedStrictAboveIncrements_of_root {L x : ℝ} (hLx : L < x)
    (K : ℕ) (ξ : ℕ → ℝ) :
    reversedStrictAboveIncrements L x K ξ = 0 := by
  funext j
  simp [reversedStrictAboveIncrements, pathReversedStrictAboveIncrements,
    firstStrictAbove_of_root hLx]

/-- With at least one step of history, the sole `K = 1` coordinate is the final increment. -/
private theorem pathReversedStrictAboveIncrements_one (L : ℝ) (S : ℕ → ℝ)
    (hτ : firstStrictAbove L S ≠ ⊤) (hone : 1 ≤ (firstStrictAbove L S).toNat) :
    pathReversedStrictAboveIncrements L 1 S 0 =
      S (firstStrictAbove L S).toNat - S ((firstStrictAbove L S).toNat - 1) := by
  simp [pathReversedStrictAboveIncrements, hτ, hone]

end BGW.BranchingRandomWalk
