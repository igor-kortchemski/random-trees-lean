/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxTrajectoryLaw
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxTrajectoryLaw
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxFoundation

/-!
# Finite source-path law identification

The independent address clocks push forward to the competing-clock source. On the positive and
strict-winner event, the exact source path is the competing-clock jump path, hence has the finite
rate law. The nonpositive branch instead uses the recovery-only path and its unit-clock law.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxFiniteLaw

open Filter MeasureTheory ProbabilityTheory Preorder
open BGW.BranchingRandomWalk BGW.LocallyFinite BGW.Probability
open ChaseEscapeCTMCAuxClockSpec ChaseEscapeCTMCAuxSource ChaseEscapeCTMCAuxRates
open ChaseEscapeCTMCAuxCoupling ChaseEscapeCTMCAuxRateIdentity ChaseEscapeCTMCAuxPath
open ChaseEscapeCTMCAuxTrajectoryLaw
open ChaseEscapeCTMCAuxNonpositiveSpec ChaseEscapeCTMCAuxNonpositiveCoupling
open ChaseEscapeCTMCAuxNonpositiveRate
open scoped BigOperators Classical ENNReal NNReal Topology

variable {T : Tree}

private noncomputable local instance (U : Finset Address) :
    LinearOrder (ChaseEscapeClockLabel U) := chaseEscapeClockLabelLinearOrder U

private noncomputable local instance (U : Finset Address) :
    DecidableEq (ChaseEscapeClockLabel U) := chaseEscapeClockLabelDecEq U

private theorem measurable_sourceClock (U : Finset Address) :
    Measurable (fun c : Address → ℝ × ℝ => sourceClock (U := U) c) := by
  apply measurable_pi_iff.mpr
  intro l
  cases l <;> fun_prop [sourceClock]

private theorem measurable_sourceClock_apply {U : Finset Address}
    (l : ChaseEscapeClockLabel U) :
    Measurable (fun c : Address → ℝ × ℝ => sourceClock (U := U) c l) := by
  cases l with
  | inl u =>
      have heval : Measurable (fun c : Address → ℝ × ℝ => c u.1) :=
        measurable_pi_apply u.1
      exact measurable_snd.comp heval
  | inr u =>
      have heval : Measurable (fun c : Address → ℝ × ℝ => c u.1) :=
        measurable_pi_apply u.1
      exact measurable_fst.comp heval

private def splitCoord (b : Bool) (p : ℝ × ℝ) : ℝ :=
  if b then p.1 else p.2

private theorem measurable_splitCoord (b : Bool) : Measurable (splitCoord b) := by
  cases b <;> fun_prop [splitCoord]

private theorem map_sourceClock {lam : ℝ} (hlam : 0 < lam) (U : Finset Address) :
    (chaseEscapeClockFieldLaw lam).map (fun c => sourceClock (U := U) c) =
      competingClockSourceLaw (chaseEscapeClockSpec lam hlam U) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let ν : Address → Measure (ℝ × ℝ) := fun _ => (expMeasure 1).prod (expMeasure lam)
  rw [chaseEscapeClockFieldLaw, dite_eq_left hlam]
  change (Measure.infinitePi ν).map (fun c => sourceClock (U := U) c) = _
  have heval (u : Address) :
      (Measure.infinitePi ν).map (fun c => c u) = ν u :=
    Measure.infinitePi_map_eval ν u
  have hmarg (u : Address) (b : Bool) :
      (Measure.infinitePi ν).map (fun c => splitCoord b (c u)) = (ν u).map (splitCoord b) := by
    rw [show (fun c : Address → ℝ × ℝ => splitCoord b (c u)) =
      splitCoord b ∘ (fun c => c u) from rfl,
      ← Measure.map_map (measurable_splitCoord b) (measurable_pi_apply u), heval]
  have hbase (u : Address) : iIndepFun (fun b p => splitCoord b p) (ν u) := by
    have hprod (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
        (ν u) (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B) =
          (ν u) (Prod.fst ⁻¹' A) * (ν u) (Prod.snd ⁻¹' B) := by
      exact IndepFun.measure_inter_preimage_eq_mul (s := A) (t := B)
        (indepFun_prod (X := id) (Y := id) measurable_id measurable_id) hA hB
    apply (iIndepFun_iff_measure_inter_preimage_eq_mul).2
    intro S t ht
    fin_cases S
    · simp [splitCoord]
    · have hset : (⋂ i ∈ ({true} : Finset Bool), (fun p => splitCoord i p) ⁻¹' t i) =
          Prod.fst ⁻¹' t true := by
        ext p
        simp [splitCoord]
      convert hprod (t true) Set.univ (ht _ (by simp)) MeasurableSet.univ using 1 <;>
        simp [splitCoord]
      exact congrArg (ν u) hset
    · have hset : (⋂ i ∈ ({false} : Finset Bool), (fun p => splitCoord i p) ⁻¹' t i) =
          Prod.snd ⁻¹' t false := by
        ext p
        simp [splitCoord]
      convert hprod Set.univ (t false) MeasurableSet.univ (ht _ (by simp)) using 1 <;>
        simp [splitCoord]
      exact congrArg (ν u) hset
    · have hset : (⋂ i ∈ ({true, false} : Finset Bool),
          (fun p => splitCoord i p) ⁻¹' t i) =
          Prod.fst ⁻¹' t true ∩ Prod.snd ⁻¹' t false := by
        ext p
        simp [splitCoord, and_comm]
      convert hprod (t true) (t false) (ht _ (by simp)) (ht _ (by simp)) using 1
      exact congrArg (ν u) hset
      simp [splitCoord]
  have htwo (u : Address) :
      iIndepFun (fun (b : Bool) (c : Address → ℝ × ℝ) => splitCoord b (c u))
        (Measure.infinitePi ν) := by
    apply (iIndepFun_iff_measure_inter_preimage_eq_mul).2
    intro S t ht
    have hmeas : MeasurableSet (⋂ b ∈ S, (splitCoord b) ⁻¹' t b) :=
      S.measurableSet_biInter fun b hb =>
        (measurable_splitCoord b) (ht b hb)
    calc
      (Measure.infinitePi ν) (⋂ b ∈ S, (fun c : Address → ℝ × ℝ =>
          splitCoord b (c u)) ⁻¹' t b) = (ν u) (⋂ b ∈ S, (splitCoord b) ⁻¹' t b) := by
        rw [show (⋂ b ∈ S, (fun c : Address → ℝ × ℝ => splitCoord b (c u)) ⁻¹' t b) =
          (fun c : Address → ℝ × ℝ => c u) ⁻¹' (⋂ b ∈ S, (splitCoord b) ⁻¹' t b) by
            ext c
            simp]
        rw [← Measure.map_apply (measurable_pi_apply u) hmeas, heval]
      _ = ∏ b ∈ S, (ν u) ((splitCoord b) ⁻¹' t b) :=
        (hbase u).measure_inter_preimage_eq_mul S ht
      _ = _ := by
        apply Finset.prod_congr rfl
        intro b hb
        have hF : Measurable (fun c : Address → ℝ × ℝ => splitCoord b (c u)) :=
          (measurable_splitCoord b).comp (measurable_pi_apply u)
        calc
          (ν u) ((splitCoord b) ⁻¹' t b) = ((ν u).map (splitCoord b)) (t b) :=
            (Measure.map_apply (measurable_splitCoord b) (ht b hb)).symm
          _ = ((Measure.infinitePi ν).map (fun c : Address → ℝ × ℝ =>
              splitCoord b (c u))) (t b) := by rw [hmarg]
          _ = (Measure.infinitePi ν) ((fun c : Address → ℝ × ℝ =>
              splitCoord b (c u)) ⁻¹' t b) := Measure.map_apply hF (ht b hb)
  have haddr : iIndepFun (fun (u : Address) (c : Address → ℝ × ℝ) => c u)
      (Measure.infinitePi ν) := by
    exact iIndepFun_infinitePi (P := ν) (X := fun _ p => p) (fun _ => measurable_id)
  let φ (u : Address) : (ℝ × ℝ) → (Bool → ℝ) := fun p b => splitCoord b p
  have hφ : ∀ u, Measurable (φ u) := by
    intro u
    apply measurable_pi_iff.mpr
    intro b
    exact measurable_splitCoord b
  have hfamily : iIndepFun (fun (u : Address) (c : Address → ℝ × ℝ) (b : Bool) =>
      splitCoord b (c u)) (Measure.infinitePi ν) := by
    have hcomp := haddr.comp (fun u p b => splitCoord b p) hφ
    simpa only [Function.comp_def] using hcomp
  have hall := iIndepFun_uncurry' (fun u b => (measurable_splitCoord b).comp
    (measurable_pi_apply u)) hfamily htwo
  let e : ChaseEscapeClockLabel U → Address × Bool := fun l =>
    match l with
    | .inl u => (u.1, false)
    | .inr u => (u.1, true)
  have he : Function.Injective e := by
    intro a b hab
    cases a <;> cases b <;> simp_all [e]
  have hlabels : iIndepFun (fun (l : ChaseEscapeClockLabel U)
      (c : Address → ℝ × ℝ) => sourceClock c l) (Measure.infinitePi ν) := by
    have hrestrict := hall.precomp he
    have hfun : (fun (l : ChaseEscapeClockLabel U) (c : Address → ℝ × ℝ) =>
        sourceClock c l) = (fun i ω => (splitCoord (e i).2 ∘ fun f => f (e i).1) ω) := by
      funext l c
      cases l <;> rfl
    rw [hfun]
    exact hrestrict
  have hout := hlabels.map_fun_eq_pi_map (fun l => (measurable_sourceClock_apply l).aemeasurable)
  rw [show (fun c : Address → ℝ × ℝ => sourceClock (U := U) c) =
    fun c l => sourceClock c l from rfl, hout]
  unfold competingClockSourceLaw
  congr 1
  funext l
  cases l with
  | inl u =>
      change (Measure.infinitePi ν).map (fun c => (c u.1).2) = expMeasure lam
      rw [show (fun c : Address → ℝ × ℝ => (c u.1).2) =
        splitCoord false ∘ (fun c => c u.1) from rfl,
        ← Measure.map_map (measurable_splitCoord false) (measurable_pi_apply u.1), heval]
      change ((expMeasure (1 : ℝ)).prod (expMeasure lam)).map Prod.snd = _
      rw [Measure.map_snd_prod]
      simp
  | inr u =>
      change (Measure.infinitePi ν).map (fun c => (c u.1).1) = expMeasure 1
      rw [show (fun c : Address → ℝ × ℝ => (c u.1).1) =
        splitCoord true ∘ (fun c => c u.1) from rfl,
        ← Measure.map_map (measurable_splitCoord true) (measurable_pi_apply u.1), heval]
      change ((expMeasure (1 : ℝ)).prod (expMeasure lam)).map Prod.fst = _
      rw [Measure.map_fst_prod]
      simp

private theorem ae_positiveClockPath_law {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ c ∂chaseEscapeClockFieldLaw lam, PositiveClocks c := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  rw [chaseEscapeClockFieldLaw, dite_eq_left hlam]
  have hrec : ∀ᵐ c : Address → ℝ × ℝ ∂Measure.infinitePi
      (fun _ : Address => (expMeasure 1).prod (expMeasure lam)), ∀ u, 0 < (c u).1 := by
    refine ae_forall_pos_of_exponential _ (fun (u : Address) (c : Address → ℝ × ℝ) =>
        (c u).1) (fun _ => 1)
      (fun u => measurable_fst.comp (measurable_pi_apply u)) ?_
    intro u
    rw [show (fun c : Address → ℝ × ℝ => (c u).1) = Prod.fst ∘ (fun c => c u) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply u),
      Measure.infinitePi_map_eval, Measure.map_fst_prod]
    simp
  have hinf : ∀ᵐ c : Address → ℝ × ℝ ∂Measure.infinitePi
      (fun _ : Address => (expMeasure 1).prod (expMeasure lam)), ∀ u, 0 < (c u).2 := by
    refine ae_forall_pos_of_exponential _ (fun (u : Address) (c : Address → ℝ × ℝ) =>
        (c u).2) (fun _ => lam)
      (fun u => measurable_snd.comp (measurable_pi_apply u)) ?_
    intro u
    rw [show (fun c : Address → ℝ × ℝ => (c u).2) = Prod.snd ∘ (fun c => c u) from rfl,
      ← Measure.map_map measurable_snd (measurable_pi_apply u),
      Measure.infinitePi_map_eval, Measure.map_snd_prod]
    simp
  filter_upwards [hrec, hinf] with c hr hi
  exact fun u => ⟨hr u, hi u⟩

private theorem finite_source_path_eq_rateLaw {lam : ℝ} (hlam : 0 < lam)
    {A U : Finset Address} (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A)
    (hU : IsChaseEscapeSubtree T U) :
    (chaseEscapeClockFieldLaw lam).map
      (fun c => chaseEscapeRestrictPath U (chaseEscapeClockPath T A 0 c)) =
        chaseEscapeFiniteRateLaw T lam A U := by
  let S := chaseEscapeClockSpec lam hlam U
  let cI := chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)
  have hsource := map_sourceClock hlam U
  have hmp : MeasurePreserving (fun c : Address → ℝ × ℝ => sourceClock (U := U) c)
      (chaseEscapeClockFieldLaw lam) (competingClockSourceLaw S) :=
    ⟨measurable_sourceClock U, hsource⟩
  have hgood : ∀ᵐ c ∂chaseEscapeClockFieldLaw lam,
      StrictWinners (lam := lam) (hlam := hlam) cI (sourceClock c) := by
    have hg := (ae_goodTrajectory (A := A) (lam := lam) (hlam := hlam) (U := U) T)
    exact hmp.quasiMeasurePreserving.ae (hg.mono fun ξ hξ => hξ.2)
  have hpos := ae_positiveClockPath_law hlam
  have hpath : ∀ᵐ c ∂chaseEscapeClockFieldLaw lam,
      chaseEscapeRestrictPath U (chaseEscapeClockPath T A 0 c) =
        ChaseEscapeCTMCAuxLaw.jumpPath
          (competingClockTrajectory S cI (sourceClock c)) := by
    filter_upwards [hpos, hgood] with c hc hg
    funext t u
    exact source_eq_jumpPath T hA hU hc (ξ := sourceClock c) rfl hg t u
  have hjump : Measurable (fun ξ => ChaseEscapeCTMCAuxLaw.jumpPath
      (competingClockTrajectory S cI ξ)) :=
    (ChaseEscapeCTMCAuxLaw.measurable_jumpPath U).comp
      (measurable_competingClockTrajectory S cI)
  calc
    (chaseEscapeClockFieldLaw lam).map
        (fun c => chaseEscapeRestrictPath U (chaseEscapeClockPath T A 0 c)) =
      (chaseEscapeClockFieldLaw lam).map (fun c => ChaseEscapeCTMCAuxLaw.jumpPath
        (competingClockTrajectory S cI (sourceClock c))) := Measure.map_congr hpath
    _ = ((chaseEscapeClockFieldLaw lam).map (fun c => sourceClock (U := U) c)).map
        (fun ξ => ChaseEscapeCTMCAuxLaw.jumpPath (competingClockTrajectory S cI ξ)) :=
      (Measure.map_map hjump (measurable_sourceClock U)).symm
    _ = (competingClockSourceLaw S).map (fun ξ => ChaseEscapeCTMCAuxLaw.jumpPath
        (competingClockTrajectory S cI ξ)) := by rw [hsource]
    _ = (competingClockLaw S cI).map ChaseEscapeCTMCAuxLaw.jumpPath :=
      (Measure.map_map (ChaseEscapeCTMCAuxLaw.measurable_jumpPath U)
        (measurable_competingClockTrajectory S cI)).symm
    _ = (chaseEscapeRateClockLaw T lam A U).map ChaseEscapeCTMCAuxLaw.jumpPath := by
      rw [competingClockLaw_eq_chaseRateClockLaw hlam T hA hU]
    _ = chaseEscapeFiniteRateLaw T lam A U := by
      rw [chaseEscapeFiniteRateLaw, chaseEscapeJumpPath_eq_jumpPath]

private theorem finite_recovery_source_path_eq_rateLaw {lam : ℝ} (hlam : ¬0 < lam)
    {A U : Finset Address} (T : Tree) (hA : IsChaseEscapeInitialConfiguration T A)
    (hU : IsChaseEscapeSubtree T U) :
    (chaseEscapeClockFieldLaw 1).map
      (fun c => chaseEscapeRestrictPath U
        (ChaseEscapeCTMCAuxRecovery.recoveryOnlyPath .S .I .R T A (fun u => (c u).1))) =
      chaseEscapeFiniteRateLaw T lam A U := by
  let S := recoveryClockSpec U
  let cI := chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)
  have hsource : (chaseEscapeClockFieldLaw 1).map (fun c => sourceClock (U := U) c) =
      competingClockSourceLaw S := by
    rw [map_sourceClock zero_lt_one U]
    unfold competingClockSourceLaw
    congr 1
    funext l
    cases l <;> rfl
  have hmp : MeasurePreserving (fun c : Address → ℝ × ℝ => sourceClock (U := U) c)
      (chaseEscapeClockFieldLaw 1) (competingClockSourceLaw S) :=
    ⟨measurable_sourceClock U, hsource⟩
  have hgood : ∀ᵐ c ∂chaseEscapeClockFieldLaw 1,
      RecoveryStrictWinners cI (sourceClock c) := by
    have hg := (ae_recoveryGoodTrajectory (A := A) (U := U) T)
    exact hmp.quasiMeasurePreserving.ae (hg.mono fun ξ hξ => hξ.2)
  have hpos := ae_positiveClockPath_law zero_lt_one
  have hpath : ∀ᵐ c ∂chaseEscapeClockFieldLaw 1,
      chaseEscapeRestrictPath U
        (ChaseEscapeCTMCAuxRecovery.recoveryOnlyPath .S .I .R T A (fun u => (c u).1)) =
        ChaseEscapeCTMCAuxLaw.jumpPath (competingClockTrajectory S cI (sourceClock c)) := by
    filter_upwards [hpos, hgood] with c hc hg
    rw [restrict_recoveryOnlyPath T hU]
    funext t u
    exact recovery_eq_jumpPath T hA hU hc (ξ := sourceClock c) rfl hg t u
  have hjump : Measurable (fun ξ => ChaseEscapeCTMCAuxLaw.jumpPath
      (competingClockTrajectory S cI ξ)) :=
    (ChaseEscapeCTMCAuxLaw.measurable_jumpPath U).comp
      (measurable_competingClockTrajectory S cI)
  calc
    (chaseEscapeClockFieldLaw 1).map
        (fun c => chaseEscapeRestrictPath U
          (ChaseEscapeCTMCAuxRecovery.recoveryOnlyPath .S .I .R T A (fun u => (c u).1))) =
      (chaseEscapeClockFieldLaw 1).map (fun c => ChaseEscapeCTMCAuxLaw.jumpPath
        (competingClockTrajectory S cI (sourceClock c))) := Measure.map_congr hpath
    _ = ((chaseEscapeClockFieldLaw 1).map (fun c => sourceClock (U := U) c)).map
        (fun ξ => ChaseEscapeCTMCAuxLaw.jumpPath (competingClockTrajectory S cI ξ)) :=
      (Measure.map_map hjump (measurable_sourceClock U)).symm
    _ = (competingClockSourceLaw S).map (fun ξ => ChaseEscapeCTMCAuxLaw.jumpPath
        (competingClockTrajectory S cI ξ)) := by rw [hsource]
    _ = (competingClockLaw S cI).map ChaseEscapeCTMCAuxLaw.jumpPath :=
      (Measure.map_map (ChaseEscapeCTMCAuxLaw.measurable_jumpPath U)
        (measurable_competingClockTrajectory S cI)).symm
    _ = (chaseEscapeRateClockLaw T lam A U).map ChaseEscapeCTMCAuxLaw.jumpPath := by
      rw [recoveryClockLaw_eq_chaseRateClockLaw hlam T hA hU]
    _ = chaseEscapeFiniteRateLaw T lam A U := by
      rw [chaseEscapeFiniteRateLaw, chaseEscapeJumpPath_eq_jumpPath]

end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxFiniteLaw
