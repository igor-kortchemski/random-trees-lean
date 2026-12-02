/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.ExcursionHeightJumpClassesAuxGeometry
public import BGW.Skorokhod.UnitWindowInf
public import BGW.Skorokhod.JumpMatching
public import BGW.StableTrees.JointExcursion
import BGW.StableTrees.ExcursionHeightJumpClassesAuxLeftDrop
import BGW.StableTrees.StraddlingHeight
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# First-return geometry under excursion normalization

The increasing affine clock maps the normalized excursion into its host
interval. Positive spatial and height scaling preserve the return, the
record test, all class points, and the two strict drops.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees.ExcursionHeightJumpClasses

/-- Return, record, infinitude and exterior drops in local path coordinates. -/
private def HostJumpGeometry (θ : ℝ) (f : DLoc) (s : ℝ≥0) : Prop :=
  ∃ b : ℝ≥0, s < b ∧ f.1 b = Function.leftLim f.1 s ∧
    (∀ v ∈ Ioo s b, Function.leftLim f.1 s < f.1 v) ∧
    (∀ v ∈ Icc s b, heightLoc θ f s ≤ heightLoc θ f v ∧
      (heightLoc θ f v = heightLoc θ f s ↔ f.1 v = futureInf f v s)) ∧
    Set.Infinite {v | v ∈ Icc s b ∧ heightLoc θ f v = heightLoc θ f s} ∧
    (∀ l < s, ∃ v ∈ Icc l s, heightLoc θ f v < heightLoc θ f s) ∧
    (∀ r > b, ∃ v ∈ Icc b r, heightLoc θ f v < heightLoc θ f s)

private theorem exists_rat_largeJumpTime (f : DLoc) {s : ℝ≥0}
    (hj : Function.leftLim f.1 s < f.1 s) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ ∃ n : ℕ, largeJumpTime f q (n + 1) = (s : ℝ≥0∞) := by
  have hs : 0 < s := by
    by_contra! h
    have he : s = 0 := le_antisymm h zero_le
    rw [he, leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => zero_le)] at hj
    exact (lt_irrefl _) hj
  obtain ⟨q, hq, hqj⟩ := exists_rat_btwn (sub_pos.mpr hj : 0 < physicalJumpSize f s)
  let A := largeJumpTimeSet f (q : ℝ) s
  have hA : A.Finite := largeJumpTimeSet_finite hq f s
  have hmem : s ∈ A := ⟨⟨hs, le_rfl⟩, hqj⟩
  let e := hA.toFinset.orderEmbOfFin (Set.ncard_eq_toFinset_card _ hA).symm
  have hse : s ∈ range e := by
    rw [Finset.range_orderEmbOfFin]
    exact hA.mem_toFinset.mpr hmem
  obtain ⟨i, hi⟩ := hse
  have he (j : Fin (largeJumpCount f (q : ℝ) s)) :
      largeJumpPartition f (q : ℝ) s j.castSucc.succ = e j := by
    classical
    revert j
    unfold largeJumpCount
    intro j
    rw [largeJumpPartition]
    unfold largeJumpCount
    rw [dite_eq_left hA, Fin.cases_succ, Fin.lastCases_castSucc]
  refine ⟨q, hq, i, (largeJumpPartition_interior_eq hq f s i).symm.trans ?_⟩
  exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) ((he i).trans hi)

/-- Record geometry and both exterior drops hold simultaneously at all host upward jumps. -/
private theorem ae_hostJumpGeometry {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hrestart : ∀ (u : ℝ), 0 < u → ∀ n : ℕ,
      let S : DLoc → ℝ≥0∞ := fun f => largeJumpTime f u (n + 1)
      ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), S f < ⊤ →
        let s := (S f).toNNReal
        let g := DLoc.shiftAt S f
        ∀ r : ℝ≥0, exploration θ f (s + r) =
          concatAbove (eraseMass (ENNReal.ofReal (-(futureInf g r 0))) (exploration θ f s))
            (exploration θ g r)) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ s : ℝ≥0,
      Function.leftLim f.1 s < f.1 s → HostJumpGeometry θ f s := by
  have hrat (q : ℚ) : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), 0 < (q : ℝ) →
      ∀ n : ℕ, ∀ s : ℝ≥0, largeJumpTime f q (n + 1) = (s : ℝ≥0∞) →
        Function.leftLim f.1 s < f.1 s → HostJumpGeometry θ f s := by
    by_cases hq : 0 < (q : ℝ)
    · have hN (n : ℕ) : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
          ∀ s : ℝ≥0, largeJumpTime f q (n + 1) = (s : ℝ≥0∞) →
            Function.leftLim f.1 s < f.1 s → HostJumpGeometry θ f s := by
        let S : DLoc → ℝ≥0∞ := fun f => largeJumpTime f q (n + 1)
        filter_upwards [ae_largeJumpTime_record_window hθ hq n,
          ae_largeJumpTime_right_drop hθ hq n, hrestart q hq n, ae_left_drop_at_jumps hθ]
            with f hrecord hright hrestart' hleft
        intro s hs hj
        have hfin : S f < ⊤ := by
          rw [show S f = (s : ℝ≥0∞) from hs]
          exact ENNReal.coe_lt_top
        have htime : (S f).toNNReal = s := by
          rw [show S f = (s : ℝ≥0∞) from hs, ENNReal.toNNReal_coe]
        let g := DLoc.shiftAt S f
        let J := (physicalJumpSize f s).toNNReal
        have hJ : (J : ℝ) = f.1 s - Function.leftLim f.1 s :=
          Real.coe_toNNReal _ (sub_nonneg.mpr hj.le)
        have hg : g = DLoc.shift s f := congrArg (fun t => DLoc.shift t f) htime
        have hrec := hrecord hfin
        dsimp only at hrec
        change ∃ d : ℝ≥0, 0 < d ∧
          firstHitBelow (physicalJumpSize f (S f).toNNReal).toNNReal g = (d : WithTop ℝ≥0) ∧
          f.1 ((S f).toNNReal + d) = Function.leftLim f.1 (S f).toNNReal ∧
          _ at hrec
        rw [htime] at hrec
        obtain ⟨d, hd, hhit, hdval, hw, hinf⟩ := hrec
        have hdrop := hright hfin (hrestart' hfin)
        change ∀ d : ℝ≥0,
          firstHitBelow (physicalJumpSize f (S f).toNNReal).toNNReal g = (d : WithTop ℝ≥0) →
            ∀ r > d, ∃ v ∈ Icc d r, heightLoc θ f ((S f).toNNReal + v) <
              heightLoc θ f (S f).toNNReal at hdrop
        rw [htime] at hdrop
        let b := s + d
        have hsb : s < b := lt_add_of_pos_right _ hd
        refine ⟨b, hsb, hdval, ?_, ?_, ?_, hleft s hj, ?_⟩
        · intro v hv
          have hsum : s + (v - s) = v := add_tsub_cancel_of_le hv.1.le
          by_contra! hlow
          have hgval : g.1 (v - s) ≤ -(J : ℝ) := by
            rw [hg]
            change f.1 (s + (v - s)) - f.1 s ≤ _
            rw [hsum, hJ]
            linarith only [hlow]
          have hh : firstHitBelow J g ≤ ((v - s : ℝ≥0) : WithTop ℝ≥0) :=
            sInf_le ⟨v - s, rfl, hgval⟩
          rw [hhit] at hh
          exact hv.2.not_ge (hsum ▸ add_le_add_right (WithTop.coe_le_coe.mp hh) s)
        · intro v hv
          have hsum : s + (v - s) = v := add_tsub_cancel_of_le hv.1
          have hage : v - s ≤ d := by
            have hl := tsub_le_tsub_right hv.2 s
            simpa only [b, add_tsub_cancel_left] using hl
          have hh := hw (v - s) ⟨zero_le, hage⟩
          have he := futureInf_shift_window f s (v - s) (u := 0) zero_le
          rw [add_zero, hsum, ← hg, futureInf_zero_eq_runningInf] at he
          have hgv : g.1 (v - s) = f.1 v - f.1 s := by
            rw [hg]
            change f.1 (s + (v - s)) - f.1 s = _
            rw [hsum]
          rw [hsum, hgv] at hh
          refine ⟨hh.1, hh.2.trans ?_⟩
          rw [he]
          constructor <;> intro h <;> linarith only [h]
        · have hinj : Function.Injective (fun v : ℝ≥0 => s + v) :=
            fun _ _ he => add_left_cancel he
          apply (hinf.image hinj.injOn).mono
          rintro _ ⟨v, hv, rfl⟩
          exact ⟨⟨le_add_right le_rfl, add_le_add_right hv.1.2.le _⟩, hv.2.2⟩
        · intro r hr
          have hsR : s ≤ r := hsb.le.trans hr.le
          have hsum : s + (r - s) = r := add_tsub_cancel_of_le hsR
          have hrd : d < r - s := by
            have hh := tsub_lt_tsub_right_of_le hsb.le hr
            simpa only [b, add_tsub_cancel_left] using hh
          obtain ⟨v, hv, he⟩ := hdrop d hhit (r - s) hrd
          exact ⟨s + v, ⟨add_le_add_right hv.1 _, hsum ▸ add_le_add_right hv.2 _⟩, he⟩
      exact (ae_all_iff.mpr hN).mono fun _ hf _ => hf
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [ae_all_iff.mpr hrat] with f hf
  intro s hj
  obtain ⟨q, hq, n, hn⟩ := exists_rat_largeJumpTime f hj
  exact hf q hq n s hn hj


private theorem ae_map_of_ae_preimage {β : Type*} [MeasurableSpace β]
    [MeasurableEq β] {μ : Measure DLoc} [IsFiniteMeasure μ] {g : DLoc → β}
    (hg : AEMeasurable g μ) {P : β → Prop} (h : ∀ᵐ f ∂μ, P (g f)) :
    ∀ᵐ z ∂μ.map g, P z := by
  let : Nonempty DLoc := ⟨DLoc.zero⟩
  let k := hg.mk g
  have hk : Measurable k := hg.measurable_mk
  have he := hg.ae_eq_mk
  have h' : ∀ᵐ f ∂μ, P (k f) := by
    filter_upwards [h, he] with f hf hef
    change g f = k f at hef
    rwa [← hef]
  rw [Measure.map_congr he]
  let K := condDistrib id k μ
  have hj : (μ.map k) ⊗ₘ K = μ.map (fun f => (k f, f)) :=
    compProd_map_condDistrib hk.aemeasurable measurable_id.aemeasurable
  have hgraph : ∀ᵐ z : β × DLoc ∂((μ.map k) ⊗ₘ K), z.1 = k z.2 := by
    rw [hj]
    exact (ae_map_iff (hk.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst (hk.comp measurable_snd))).mpr
      (Eventually.of_forall fun _ => rfl)
  have hgood : ∀ᵐ z : β × DLoc ∂((μ.map k) ⊗ₘ K), P (k z.2) := by
    apply ae_of_ae_map measurable_snd.aemeasurable (p := fun f => P (k f))
    change ∀ᵐ f ∂((μ.map k) ⊗ₘ K).snd, P (k f)
    rw [hj]
    change ∀ᵐ f ∂(μ.map (fun f => (k f, id f))).snd, P (k f)
    rwa [Measure.snd_map_prodMk hk measurable_id, Measure.map_id]
  filter_upwards [Measure.ae_ae_of_ae_compProd (hgraph.and hgood)] with z hz
  obtain ⟨f, hzf, hf⟩ := hz.exists
  exact hzf.symm ▸ hf

private theorem unitWindowInf_eq_eval_iff (Z : D 1 ℝ) {a r : unitInterval} (har : a ≤ r) :
    Z r = unitWindowInf Z a r ↔ ∀ w ∈ Icc a r, Z r ≤ Z w := by
  let U := Z '' {w : unitInterval | (w : ℝ) ∈ Icc (a : ℝ) (r : ℝ)}
  have hB : BddBelow U := (isBounded_range Z).bddBelow.mono (image_subset_range _ _)
  have hmem : Z r ∈ U := ⟨r, ⟨har, le_rfl⟩, rfl⟩
  change Z r = sInf U ↔ _
  constructor
  · intro he w hw
    rw [he]
    exact csInf_le hB ⟨w, hw, rfl⟩
  · intro he
    exact le_antisymm (le_csInf ⟨_, hmem⟩ (by
      rintro x ⟨w, hw, rfl⟩
      exact he w hw)) (csInf_le hB hmem)

private theorem futureInf_eq_eval_iff (f : DLoc) {s r : ℝ≥0} (hsr : s ≤ r) :
    f.1 r = futureInf f r s ↔ ∀ v ∈ Icc s r, f.1 r ≤ f.1 v := by
  constructor
  · intro he v hv
    rw [he]
    exact futureInf_le_eval f r s v ⟨(min_le_left _ _).trans hv.1, hv.2⟩
  · intro he
    apply le_antisymm _ (futureInf_le_eval f r s r ⟨min_le_right _ _, le_rfl⟩)
    let : Nonempty (Icc (min s r) r) := ⟨⟨r, min_le_right _ _, le_rfl⟩⟩
    apply le_ciInf
    intro v
    have hv : s ≤ (v : ℝ≥0) := by
      simpa only [min_eq_left hsr] using v.2.1
    exact he v ⟨hv, v.2.2⟩

private theorem normalize_jump_geometry (θ : ℝ) (f : DLoc) {G D' : ℝ≥0}
    (hcut : cutValid G D' f) (Z : D 1 ℝ) (H : C(unitInterval, ℝ))
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hZ : ∀ u : unitInterval,
      Z u = A * (f.1 (G + (D' - G) * (u : ℝ).toNNReal) - f.1 G))
    (hH : ∀ u : unitInterval,
      H u = B * heightLoc θ f (G + (D' - G) * (u : ℝ).toNNReal))
    (hgeom : ∀ s : ℝ≥0, Function.leftLim f.1 s < f.1 s → HostJumpGeometry θ f s) :
    ∀ a : unitInterval, 0 < pathJump Z a →
      ∃ b : unitInterval, IsUnitFirstReturn Z a b ∧
        Set.Infinite {v | H v = H a ∧ ∀ w ∈ uIcc a v, H a ≤ H w} ∧
        (∀ r ∈ Icc a b, H a ≤ H r ∧ (H r = H a ↔ Z r = unitWindowInf Z a r)) ∧
        (∀ l < a, ∃ v ∈ Icc l a, H v < H a) ∧
        (∀ r > b, ∃ v ∈ Icc b r, H v < H a) := by
  let L := D' - G
  have hL : 0 < L := tsub_pos_iff_lt.mpr hcut.1
  let clock := fun u : unitInterval => G + L * (u : ℝ).toNNReal
  have hclock (u : unitInterval) : (clock u : ℝ) = (G : ℝ) + (L : ℝ) * (u : ℝ) := by
    simp only [clock, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ u.2.1]
  have hm : StrictMono clock := by
    intro u v huv
    apply NNReal.coe_lt_coe.mp
    rw [hclock, hclock]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (show (u : ℝ) < v from huv)
      (NNReal.coe_pos.mpr hL)) _
  have hbound (u : unitInterval) : clock u ∈ Icc G D' := by
    refine ⟨le_add_right le_rfl, ?_⟩
    calc
      clock u ≤ G + L * 1 := by
        have hu : (u : ℝ).toNNReal ≤ 1 :=
          (Real.toNNReal_le_iff_le_coe).mpr u.2.2
        exact add_le_add_right (mul_le_mul_of_nonneg_left hu zero_le) _
      _ = D' := by rw [mul_one, add_tsub_cancel_of_le hcut.1.le]
  have hsurj (v : ℝ≥0) (hv : v ∈ Icc G D') : ∃ w : unitInterval, clock w = v := by
    let x := ((v : ℝ) - G) / (L : ℝ)
    have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hv.1)) L.2
    have hx1 : x ≤ 1 := by
      apply (div_le_iff₀ (NNReal.coe_pos.mpr hL)).mpr
      rw [one_mul, NNReal.coe_sub hcut.1.le]
      exact sub_le_sub_right (NNReal.coe_le_coe.mpr hv.2) _
    let w : unitInterval := ⟨x, hx0, hx1⟩
    refine ⟨w, NNReal.coe_injective ?_⟩
    rw [hclock]
    change (G : ℝ) + (L : ℝ) * x = (v : ℝ)
    dsimp only [x]
    rw [mul_comm (L : ℝ), div_mul_cancel₀ _ (NNReal.coe_pos.mpr hL).ne']
    ring
  have heval (u v : unitInterval) : Z u ≤ Z v ↔ f.1 (clock u) ≤ f.1 (clock v) := by
    rw [hZ, hZ, mul_le_mul_iff_of_pos_left hA, sub_le_sub_iff_right]
  have hHle (u v : unitInterval) :
      H u ≤ H v ↔ heightLoc θ f (clock u) ≤ heightLoc θ f (clock v) := by
    rw [hH, hH, mul_le_mul_iff_of_pos_left hB]
  have hHeq (u v : unitInterval) :
      H u = H v ↔ heightLoc θ f (clock u) = heightLoc θ f (clock v) := by
    rw [le_antisymm_iff, le_antisymm_iff, hHle, hHle]
  intro a ha
  let s := clock a
  have ha0 : 0 < a := by
    by_contra! hn
    have ha' : a = 0 := le_antisymm hn bot_le
    change 0 < Z a - Function.leftLim Z a at ha
    rw [ha', leftLim_eq_of_isBot (show IsBot (0 : unitInterval) from isBot_bot), sub_self] at ha
    exact (lt_irrefl _) ha
  have hsG : G < s := by
    apply NNReal.coe_lt_coe.mp
    change (G : ℝ) < (clock a : ℝ)
    rw [hclock]
    exact lt_add_of_pos_right _ (mul_pos (NNReal.coe_pos.mpr hL) (show 0 < (a : ℝ) from ha0))
  have hleft : Function.leftLim Z a = A * (Function.leftLim f.1 s - f.1 G) := by
    have hc : Continuous clock := by dsimp only [clock]; fun_prop
    have hlim : Tendsto clock (𝓝[<] a) (𝓝[<] s) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu using hm (show u < a from hu)
    have : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ha0⟩
    apply leftLim_eq_of_tendsto
    exact (((f.2.tendsto_nhdsLT_leftLim s).comp hlim).sub_const (f.1 G) |>.const_mul A).congr'
      (Eventually.of_forall fun u => (hZ u).symm)
  have hj : Function.leftLim f.1 s < f.1 s := by
    change 0 < Z a - Function.leftLim Z a at ha
    rw [hleft, hZ, ← mul_sub] at ha
    have ht := (mul_pos_iff_of_pos_left hA).mp ha
    change 0 < f.1 s - f.1 G - (Function.leftLim f.1 s - f.1 G) at ht
    linarith only [ht]
  have hG : f.1 G ≤ Function.leftLim f.1 s := by
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨G, hsG⟩
    apply ge_of_tendsto (f.2.tendsto_nhdsLT_leftLim s)
    filter_upwards [Ioo_mem_nhdsLT hsG] with v hv
    exact hcut.2.2 v hv.1.le (hv.2.le.trans (hbound a).2)
  have hsD : s < D' := lt_of_le_of_ne (hbound a).2 (by
    intro he
    rw [he, hcut.2.1] at hj
    exact hj.not_ge (he ▸ hG))
  obtain ⟨d, hsd, hd, hbefore, hw, hinf, hl, hr⟩ := hgeom s hj
  have hdD : d ≤ D' := by
    by_contra! h
    exact (hbefore D' ⟨hsD, h⟩).not_ge (hcut.2.1.trans_le hG)
  obtain ⟨b, hb⟩ := hsurj d ⟨hsG.le.trans hsd.le, hdD⟩
  have hab : a < b := hm.lt_iff_lt.mp (hb ▸ hsd)
  have hxle (v : unitInterval) :
      Z v ≤ Function.leftLim Z a ↔ f.1 (clock v) ≤ Function.leftLim f.1 s := by
    rw [hZ, hleft, mul_le_mul_iff_of_pos_left hA, sub_le_sub_iff_right]
  have hfirst : IsUnitFirstReturn Z a b := by
    let W := Subtype.val '' {u : unitInterval | a < u ∧ Z u ≤ Function.leftLim Z a}
    have hbW : (b : ℝ) ∈ W := ⟨b, ⟨hab, (hxle b).mpr (hb ▸ hd.le)⟩, rfl⟩
    refine ⟨hab, le_antisymm (le_csInf ⟨_, hbW⟩ ?_) (csInf_le ⟨0, ?_⟩ hbW)⟩
    · rintro _ ⟨v, ⟨hav, hv⟩, rfl⟩
      by_contra! h
      have hvb : v < b := h
      exact (hbefore (clock v) ⟨hm hav, hb ▸ hm hvb⟩).not_ge ((hxle v).mp hv)
    · rintro _ ⟨v, _, rfl⟩
      exact v.2.1
  have hrecord : ∀ r ∈ Icc a b, H a ≤ H r ∧
      (H r = H a ↔ Z r = unitWindowInf Z a r) := by
    intro r har
    have hsr : s ≤ clock r := hm.monotone har.1
    have hrd : clock r ≤ d := hb ▸ hm.monotone har.2
    have hh := hw (clock r) ⟨hsr, hrd⟩
    refine ⟨(hHle a r).mpr hh.1, (hHeq r a).trans (hh.2.trans ?_)⟩
    rw [futureInf_eq_eval_iff f hsr, unitWindowInf_eq_eval_iff Z har.1]
    constructor
    · intro hv w hw'
      exact (heval r w).mpr (hv _ ⟨hm.monotone hw'.1, hm.monotone hw'.2⟩)
    · intro hv v hv'
      obtain ⟨w, hww⟩ := hsurj v ⟨hsG.le.trans hv'.1, hv'.2.trans (hbound r).2⟩
      have hw' : w ∈ Icc a r :=
        ⟨hm.le_iff_le.mp (hww ▸ hv'.1), hm.le_iff_le.mp (hww ▸ hv'.2)⟩
      exact hww ▸ (heval r w).mp (hv w hw')
  refine ⟨b, hfirst, ?_, hrecord, ?_, ?_⟩
  · apply Set.Infinite.of_image clock
    apply hinf.mono
    rintro v ⟨hv, hve⟩
    obtain ⟨w, hww⟩ := hsurj v ⟨hsG.le.trans hv.1, hv.2.trans hdD⟩
    have haw : a ≤ w := hm.le_iff_le.mp (hww ▸ hv.1)
    have hbw : w ≤ b := hm.le_iff_le.mp (hww ▸ hb ▸ hv.2)
    refine ⟨w, ⟨(hHeq w a).mpr (hww ▸ hve), ?_⟩, hww⟩
    rw [uIcc_of_le haw]
    intro z hz
    exact (hrecord z ⟨hz.1, hz.2.trans hbw⟩).1
  · intro l hla
    obtain ⟨v, hv, hvh⟩ := hl (clock l) (hm hla)
    obtain ⟨w, hww⟩ := hsurj v
      ⟨(hbound l).1.trans hv.1, hv.2.trans (hbound a).2⟩
    exact ⟨w, ⟨hm.le_iff_le.mp (hww ▸ hv.1), hm.le_iff_le.mp (hww ▸ hv.2)⟩,
      lt_of_not_ge fun hn => hvh.not_ge (hww ▸ (hHle a w).mp hn)⟩
  · intro r hbr
    obtain ⟨v, hv, hvh⟩ := hr (clock r) (hb ▸ hm hbr)
    obtain ⟨w, hww⟩ := hsurj v ⟨hsG.le.trans (hsd.le.trans hv.1), hv.2.trans (hbound r).2⟩
    exact ⟨w, ⟨hm.le_iff_le.mp (hww ▸ hb ▸ hv.1), hm.le_iff_le.mp (hww ▸ hv.2)⟩,
      lt_of_not_ge fun hn => hvh.not_ge (hww ▸ (hHle a w).mp hn)⟩

/-- The first-return geometry on the host transfers to the normalized joint excursion law. -/
theorem ae_normalized_jump_geometry {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hrestart : ∀ (u : ℝ), 0 < u → ∀ n : ℕ,
      let S : DLoc → ℝ≥0∞ := fun f => largeJumpTime f u (n + 1)
      ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), S f < ⊤ →
        let s := (S f).toNNReal
        let g := DLoc.shiftAt S f
        ∀ r : ℝ≥0, exploration θ f (s + r) =
          concatAbove (eraseMass (ENNReal.ofReal (-(futureInf g r 0))) (exploration θ f s))
            (exploration θ g r)) :
    ∀ᵐ p : D 1 ℝ × C(unitInterval, ℝ) ∂(excLaw θ).toMeasure,
      ∀ a : unitInterval, 0 < pathJump p.1 a →
        ∃ b : unitInterval, IsUnitFirstReturn p.1 a b ∧
          Set.Infinite {v | p.2 v = p.2 a ∧ ∀ w ∈ uIcc a v, p.2 a ≤ p.2 w} ∧
          (∀ r ∈ Icc a b, p.2 a ≤ p.2 r ∧
            (p.2 r = p.2 a ↔ p.1 r = unitWindowInf p.1 a r)) ∧
          (∀ l < a, ∃ v ∈ Icc l a, p.2 v < p.2 a) ∧
          (∀ r > b, ∃ v ∈ Icc b r, p.2 v < p.2 a) := by
  have hθle : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  rw [← map_straddleHeight_eq_excLaw hθle (t := 1) zero_lt_one]
  have hp : AEMeasurable
      (fun f => excursionPair θ 1 (normalizeExc θ (straddlingExcursion 1 f)))
      (stableLocalLaw θ : Measure DLoc) :=
    (measurable_excursionPair θ 1).comp_aemeasurable (aemeasurable_straddleData hθle 1).snd
  have hmap := hp.congr (ae_excursionPair_normalize_straddling hθle (t := 1) zero_lt_one)
  let X := D 1 ℝ
  let Y := C(unitInterval, ℝ)
  let : MeasurableEq (X × Y) := ⟨by
    change MeasurableSet {p : (X × Y) × (X × Y) | p.1 = p.2}
    have he :
        {p : (X × Y) × (X × Y) | p.1 = p.2} =
          {p : (X × Y) × (X × Y) | p.1.1 = p.2.1} ∩
          {p : (X × Y) × (X × Y) | p.1.2 = p.2.2} := by
      ext p
      exact Prod.ext_iff
    rw [he]
    exact (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst).inter
      (measurableSet_eq_fun measurable_fst.snd measurable_snd.snd)⟩
  apply ae_map_of_ae_preimage hmap
  filter_upwards [ae_straddle_spec hθle (t := 1) zero_lt_one,
    ae_normalize_straddling_path hθle (t := 1) zero_lt_one,
    ae_hostJumpGeometry hθ hrestart] with f hf hpath hJ
  let G := straddleStart 1 f
  let D' := straddleEnd 1 f
  let L := D' - G
  have hcut : cutValid G D' f := hf.2.2.2.2.1
  have hL : 0 < straddleLife 1 f := sub_pos.mpr (NNReal.coe_lt_coe.mpr hcut.1)
  refine normalize_jump_geometry θ f hcut _ _
    (Real.rpow_pos_of_pos hL (-(1 / θ))) (Real.rpow_pos_of_pos hL (1 / θ - 1)) ?_ ?_ hJ
  · intro u
    have hu : (u : ℝ).toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr u.2.2
    have hle : G + L * (u : ℝ).toNNReal ≤ D' := by
      calc
        _ ≤ G + L * 1 := add_le_add_right (mul_le_mul_of_nonneg_left hu zero_le) _
        _ = D' := by rw [mul_one, add_tsub_cancel_of_le hcut.1.le]
    have he := hpath (u : ℝ).toNNReal
    change _ = _ * (f.1 (min (G + L * (u : ℝ).toNNReal) D') - f.1 G) at he
    rw [min_eq_left hle] at he
    have hU : (⟨(u : ℝ), u.2.1⟩ : ℝ≥0) = (u : ℝ).toNNReal :=
      NNReal.coe_injective (Real.coe_toNNReal _ u.2.1).symm
    change (normalizeExc θ (straddlingExcursion 1 f)).path.1 ⟨(u : ℝ), u.2.1⟩ = _
    rw [hU]
    exact he
  · intro u
    let u' : ℝ≥0 := ⟨(u : ℝ), u.2.1⟩
    have he : u' = (u : ℝ).toNNReal :=
      NNReal.coe_injective (Real.coe_toNNReal _ u.2.1).symm
    change _ * heightLoc θ f (G + L * u') = _
    rw [he]

end BGW.StableTrees.ExcursionHeightJumpClasses
