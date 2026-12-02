/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.RecordRangeDimensionAuxPotential
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Data.Finset.Sort
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-!
# First crossings on deterministic grids

Under independent increments, the pair of values bracketing a grid crossing is independent
of the increment after the crossing grid time.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal ENNReal Function

namespace BGW.StableTrees.RecordRangeDimensionAux

/-- A first crossing on a deterministic grid is independent of the increment after
the crossing grid time. For an increasing path only the two bracketing values are needed. -/
theorem measure_crossing_and_increment {P : Measure DLoc}
    (hzero : ∀ᵐ f : DLoc ∂P, f.1 0 = 0)
    (hind : HasIndepIncrements (fun t (f : DLoc) => f.1 t) P)
    {r s u : ℝ≥0} (hrs : r ≤ s) (hsu : s ≤ u) (a b c : ℝ) :
    P {f : DLoc | f.1 r < a ∧ f.1 s ∈ Icc a b ∧ f.1 u - f.1 s ≤ c} =
      P {f : DLoc | f.1 r < a ∧ f.1 s ∈ Icc a b} *
        P {f : DLoc | f.1 u - f.1 s ≤ c} := by
  let grid : ℕ → ℝ≥0
    | 0 => 0
    | 1 => r
    | 2 => s
    | _ => u
  have hg : Monotone grid := by
    apply monotone_nat_of_le_succ
    intro k
    rcases k with _ | _ | _ | k <;> simp [grid, hrs, hsu]
  let X (k : ℕ) (f : DLoc) := f.1 (grid (k + 1)) - f.1 (grid k)
  have hX (k : ℕ) : Measurable (X k) :=
    (DLoc.measurable_eval _).sub (DLoc.measurable_eval _)
  have hi := (hind.nat hg).indepFun_prodMk hX 0 1 2 (by decide) (by decide)
  let sumPair (x : ℝ × ℝ) := (x.1, x.1 + x.2)
  have hsum : Measurable sumPair := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have hind' : IndepFun (fun f : DLoc => (f.1 r, f.1 s))
      (fun f : DLoc => f.1 u - f.1 s) P := by
    apply (hi.comp hsum measurable_id).congr _ .rfl
    filter_upwards [hzero] with f hf
    simp [sumPair, grid, hf]
  have h := hind'.measure_inter_preimage_eq_mul
    (Iio a ×ˢ Icc a b) (Iic c) (measurableSet_Iio.prod measurableSet_Icc) measurableSet_Iic
  have hset :
      ((fun f : DLoc => (f.1 r, f.1 s)) ⁻¹' (Iio a ×ˢ Icc a b)) ∩
        ((fun f : DLoc => f.1 u - f.1 s) ⁻¹' Iic c) =
          {f : DLoc | f.1 r < a ∧ f.1 s ∈ Icc a b ∧ f.1 u - f.1 s ≤ c} := by
    ext f
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Iio, mem_Iic, mem_ofPred_eq, and_assoc]
  rw [hset] at h
  exact h

/-- Occupation near a crossing, restricted to its grid event. The offset integral is taken
over the same deterministic window for every crossing time. -/
theorem lintegral_restart_le_occupation {P : Measure DLoc} [IsProbabilityMeasure P]
    (hmono : ∀ᵐ f : DLoc ∂P, Monotone f.1)
    {A : Set DLoc} {s T h : ℝ≥0} (hsT : s ≤ T) {a b ε : ℝ}
    (hmem : ∀ f ∈ A, f.1 s ∈ Icc a b) :
    (∫⁻ v in Ioc (0 : ℝ) (h : ℝ),
        P {f : DLoc | f ∈ A ∧ f.1 (s + v.toNNReal) - f.1 s ≤ ε}) ≤
      ∫⁻ f in A, occupation f (T + h) (Icc a (b + ε)) ∂P := by
  let B := Icc a (b + ε)
  let S := volume.restrict (Icc (0 : ℝ) ((T + h : ℝ≥0) : ℝ))
  let E := (fun p : ℝ × DLoc => p.2.1 p.1.toNNReal) ⁻¹' B
  have hB : MeasurableSet B := measurableSet_Icc
  have hE : MeasurableSet E := measurable_realTimeEval hB
  have heval (f : DLoc) : Measurable (fun u : ℝ => f.1 u.toNNReal) :=
    measurable_realTimeEval.comp (measurable_id.prodMk measurable_const)
  have hFub :
      (∫⁻ f in A, occupation f (T + h) B ∂P) =
        ∫⁻ u, (P.restrict A) (Prod.mk u ⁻¹' E) ∂S := by
    rw [← Measure.prod_apply hE, Measure.prod_apply_symm hE]
    apply lintegral_congr
    intro f
    exact Measure.map_apply (heval f) hB
  rw [hFub]
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addLeft (s : ℝ)
  have he : MeasurePreserving e (volume : Measure ℝ) volume :=
    measurePreserving_add_left volume _
  have him : e '' Ioc (0 : ℝ) (h : ℝ) = Ioc (s : ℝ) ((s + h : ℝ≥0) : ℝ) := by
    change (fun v : ℝ => (s : ℝ) + v) '' Ioc 0 (h : ℝ) = _
    rw [image_const_add_Ioc, add_zero, NNReal.coe_add]
  have hsub : Ioc (s : ℝ) ((s + h : ℝ≥0) : ℝ) ⊆
      Icc 0 ((T + h : ℝ≥0) : ℝ) := by
    intro x hx
    exact ⟨s.2.trans hx.1.le, hx.2.trans (by exact_mod_cast add_le_add_left hsT h)⟩
  apply le_trans _ (lintegral_mono_set hsub)
  rw [← him, ← he.setLIntegral_comp_emb e.measurableEmbedding]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
  have hv0 : 0 ≤ v := (show 0 < v from hv.1).le
  have htime : (e v).toNNReal = s + v.toNNReal := by
    apply NNReal.eq
    change (((s : ℝ) + v).toNNReal : ℝ) = ((s + v.toNNReal : ℝ≥0) : ℝ)
    calc
      _ = (s : ℝ) + v := Real.coe_toNNReal _ (add_nonneg s.2 hv0)
      _ = _ := by rw [NNReal.coe_add, Real.coe_toNNReal _ hv0]
  rw [Measure.restrict_apply (measurable_prodMk_left hE)]
  apply measure_mono_ae
  filter_upwards [hmono] with f hf
  intro hwin
  change f.1 (e v).toNNReal ∈ B ∧ f ∈ A
  rw [htime]
  have hs := hmem f hwin.1
  exact ⟨⟨hs.1.trans (hf (by simp)), by linarith [hs.2, hwin.2]⟩, hwin.1⟩

/-- A finite time grid hitting a positive interval forces a lower bound on the expected
occupation in the enlarged interval. The deterministic window starts at the first grid crossing. -/
theorem measure_grid_hit_mul_le_occupation {P : Measure DLoc} [IsProbabilityMeasure P]
    {ρ κ : ℝ} (hzero : ∀ᵐ f : DLoc ∂P, f.1 0 = 0)
    (hmono : ∀ᵐ f : DLoc ∂P, Monotone f.1)
    (hind : HasIndepIncrements (fun t (f : DLoc) => f.1 t) P)
    (hL : ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q →
      ∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂P =
        Real.exp (-κ * ((t - s : ℝ≥0) : ℝ) * q ^ ρ))
    {n : ℕ} {z : ℕ → ℝ≥0} (hz : Monotone z) (hz0 : z 0 = 0)
    {T h : ℝ≥0} (hzT : z n ≤ T) {a b ε : ℝ} (ha : 0 < a) :
    P {f : DLoc | ∃ j ≤ n, f.1 (z j) ∈ Icc a b} *
        (∫⁻ v in Ioc (0 : ℝ) (h : ℝ), P {f : DLoc | f.1 v.toNNReal ≤ ε}) ≤
      ∫⁻ f, occupation f (T + h) (Icc a (b + ε)) ∂P := by
  let A (i : Fin n) : Set DLoc :=
    {f | f.1 (z i) < a ∧ f.1 (z (i + 1)) ∈ Icc a b}
  have hA (i : Fin n) : MeasurableSet (A i) :=
    (measurableSet_lt (DLoc.measurable_eval _) measurable_const).inter
      ((DLoc.measurable_eval _) measurableSet_Icc)
  have hAord (i j : Fin n) (hij : i < j) : P (A i ∩ A j) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hmono] with f hf
    rintro ⟨hi, hj⟩
    have hle : (i : ℕ) + 1 ≤ (j : ℕ) := hij
    exact (not_lt_of_ge (hi.2.1.trans (hf (hz hle)))) hj.1
  have hdisj : Pairwise (AEDisjoint P on A) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hAord i j h
    · simpa only [AEDisjoint, inter_comm] using hAord j i h
  have hhits : {f : DLoc | ∃ j ≤ n, f.1 (z j) ∈ Icc a b} =ᵐ[P] ⋃ i, A i := by
    filter_upwards [hzero, hmono] with f hstart hf
    simp only [mem_iUnion, eq_iff_iff]
    constructor
    · rintro ⟨j, hj, hm⟩
      have hex : ∃ j, a ≤ f.1 (z j) := ⟨j, hm.1⟩
      let k := Nat.find hex
      have hk : a ≤ f.1 (z k) := Nat.find_spec hex
      have hkj : k ≤ j := Nat.find_min' hex hm.1
      have hk0 : k ≠ 0 := by
        intro he
        rw [he, hz0, hstart] at hk
        exact (not_le_of_gt ha) hk
      have hprev : ¬ a ≤ f.1 (z (k - 1)) :=
        Nat.find_min hex (by change k - 1 < k; omega)
      have hkn : k - 1 < n := by omega
      let i : Fin n := ⟨k - 1, hkn⟩
      have hik : (i : ℕ) + 1 = k := by dsimp [i]; omega
      refine ⟨i, ?_⟩
      change f.1 (z (k - 1)) < a ∧ f.1 (z ((i : ℕ) + 1)) ∈ Icc a b
      rw [hik]
      exact ⟨lt_of_not_ge hprev, hk, (hf (hz hkj)).trans hm.2⟩
    · rintro ⟨i, hi⟩
      exact ⟨(i : ℕ) + 1, i.isLt, hi.2⟩
  let J := ∫⁻ v in Ioc (0 : ℝ) (h : ℝ), P {f : DLoc | f.1 v.toNNReal ≤ ε}
  have hatom (i : Fin n) :
      P (A i) * J ≤ ∫⁻ f in A i, occupation f (T + h) (Icc a (b + ε)) ∂P := by
    let s := z ((i : ℕ) + 1)
    have hT : s ≤ T := (hz (show (i : ℕ) + 1 ≤ n from i.isLt)).trans hzT
    have h := lintegral_restart_le_occupation (P := P) hmono hT (h := h) (ε := ε)
      (fun f (hf : f ∈ A i) => hf.2)
    apply le_trans _ h
    rw [← lintegral_const_mul' _ _ (measure_ne_top P _)]
    apply lintegral_mono
    intro v
    have hf := measure_crossing_and_increment hzero hind (hz (Nat.le_succ (i : ℕ)))
      (show s ≤ s + v.toNNReal by simp) a b ε
    change P (A i) * P {f : DLoc | f.1 v.toNNReal ≤ ε} ≤
      P {f : DLoc | f ∈ A i ∧ f.1 (s + v.toNNReal) - f.1 s ≤ ε}
    have he :
        {f : DLoc | f ∈ A i ∧ f.1 (s + v.toNNReal) - f.1 s ≤ ε} =
          {f : DLoc | f.1 (z i) < a ∧ f.1 s ∈ Icc a b ∧
            f.1 (s + v.toNNReal) - f.1 s ≤ ε} := by
      ext f
      simp only [A, s, mem_ofPred_eq, and_assoc]
    rw [he, hf]
    have hs : s ≤ s + v.toNNReal := by simp
    have hi := congrArg (fun m : Measure ℝ => m (Iic ε)) (map_increment_eq hzero hmono hL hs)
    have hX : Measurable (fun f : DLoc => f.1 (s + v.toNNReal) - f.1 s) :=
      (DLoc.measurable_eval _).sub (DLoc.measurable_eval _)
    have hY : Measurable (fun f : DLoc => f.1 v.toNNReal) := DLoc.measurable_eval _
    rw [add_tsub_cancel_left, Measure.map_apply hX measurableSet_Iic,
      Measure.map_apply hY measurableSet_Iic] at hi
    change P (A i) * P {f : DLoc | f.1 v.toNNReal ≤ ε} ≤
      P (A i) * P {f : DLoc | f.1 (s + v.toNNReal) - f.1 s ≤ ε}
    exact (congrArg (P (A i) * ·) hi.symm).le
  change P {f : DLoc | ∃ j ≤ n, f.1 (z j) ∈ Icc a b} * J ≤ _
  rw [measure_congr hhits, measure_iUnion₀ hdisj (fun i => (hA i).nullMeasurableSet),
    ← ENNReal.tsum_mul_right]
  exact (ENNReal.tsum_le_tsum hatom).trans
    ((lintegral_iUnion₀ (fun i => (hA i).nullMeasurableSet) hdisj _).ge.trans
      (lintegral_mono' Measure.restrict_le_self le_rfl))

private theorem exists_sample_of_open_hit (f : DLoc) {T : ℝ≥0} {a b : ℝ}
    (hh : ∃ s ≤ T, f.1 s ∈ Ioo a b) :
    ∃ q : Option ℚ, f.1 (q.elim T fun q => min T (q : ℝ).toNNReal) ∈ Ioo a b := by
  obtain ⟨s, hsT, hs⟩ := hh
  obtain h | rfl := hsT.lt_or_eq
  · have hmem : {u : ℝ≥0 | f.1 u ∈ Ioo a b} ∈ 𝓝[Set.Ioi s] s :=
      (f.2.isRightContinuous s).eventually (isOpen_Ioo.mem_nhds hs)
    obtain ⟨u, hsu, hu⟩ := (nhdsGT_basis s).mem_iff.mp hmem
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn
      (show (s : ℝ) < min (T : ℝ) (u : ℝ) from lt_min h hsu)
    have hq0 := s.2.trans hq₁.le
    have hs' : s < (q : ℝ).toNNReal := by
      exact NNReal.coe_lt_coe.mp (by rwa [Real.coe_toNNReal _ hq0])
    have hu' : (q : ℝ).toNNReal < u := by
      exact NNReal.coe_lt_coe.mp (by
        rw [Real.coe_toNNReal _ hq0]
        exact hq₂.trans_le (min_le_right _ _))
    have hT' : (q : ℝ).toNNReal ≤ T := by
      exact NNReal.coe_le_coe.mp (by
        rw [Real.coe_toNNReal _ hq0]
        exact hq₂.le.trans (min_le_left _ _))
    have hhit : f.1 (q : ℝ).toNNReal ∈ Ioo a b := hu ⟨hs', hu'⟩
    exact ⟨some q, by simpa only [Option.elim_some, min_eq_right hT'] using hhit⟩
  · exact ⟨none, hs⟩

/-- Hitting an open interval by the closed range is measurable. -/
theorem measurableSet_range_hit_Ioo (T : ℝ≥0) (a b : ℝ) :
    MeasurableSet {f : DLoc | (closure (f.1 '' Icc 0 T) ∩ Ioo a b).Nonempty} := by
  let g (q : Option ℚ) := q.elim T fun q => min T (q : ℝ).toNNReal
  have hg (q : Option ℚ) : g q ≤ T := by cases q <;> simp [g]
  have he : {f : DLoc | (closure (f.1 '' Icc 0 T) ∩ Ioo a b).Nonempty} =
      ⋃ q, {f : DLoc | f.1 (g q) ∈ Ioo a b} := by
    ext f
    simp only [mem_ofPred_eq, mem_iUnion]
    rw [closure_inter_open_nonempty_iff isOpen_Ioo]
    constructor
    · rintro ⟨_, ⟨s, hsT, rfl⟩, hs⟩
      exact exists_sample_of_open_hit f ⟨s, hsT.2, hs⟩
    · rintro ⟨q, hq⟩
      exact ⟨f.1 (g q), ⟨g q, ⟨zero_le, hg q⟩, rfl⟩, hq⟩
  rw [he]
  exact MeasurableSet.iUnion fun q => (DLoc.measurable_eval (g q)) measurableSet_Ioo

/-- An open interval meets the closed range only if there is enough expected occupation in the
enlarged interval. Countably many sample times suffice by right continuity. -/
theorem measure_range_hit_mul_le_occupation {P : Measure DLoc} [IsProbabilityMeasure P]
    {ρ κ : ℝ} (hzero : ∀ᵐ f : DLoc ∂P, f.1 0 = 0)
    (hmono : ∀ᵐ f : DLoc ∂P, Monotone f.1)
    (hind : HasIndepIncrements (fun t (f : DLoc) => f.1 t) P)
    (hL : ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q →
      ∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂P =
        Real.exp (-κ * ((t - s : ℝ≥0) : ℝ) * q ^ ρ))
    (T h : ℝ≥0) {a b ε : ℝ} (ha : 0 < a) :
    P {f : DLoc | (closure (f.1 '' Icc 0 T) ∩ Ioo a b).Nonempty} *
        (∫⁻ v in Ioc (0 : ℝ) (h : ℝ), P {f : DLoc | f.1 v.toNNReal ≤ ε}) ≤
      ∫⁻ f, occupation f (T + h) (Icc a (b + ε)) ∂P := by
  classical
  let g (q : Option ℚ) := q.elim T fun q => min T (q : ℝ).toNNReal
  have hg (q : Option ℚ) : g q ≤ T := by cases q <;> simp [g]
  let E (F : Finset (Option ℚ)) := {f : DLoc | ∃ q ∈ F, f.1 (g q) ∈ Ioo a b}
  have hE : Monotone E := by
    intro F G h f hf
    obtain ⟨q, hq, hq'⟩ := hf
    exact ⟨q, h hq, hq'⟩
  have hsub : {f : DLoc | (closure (f.1 '' Icc 0 T) ∩ Ioo a b).Nonempty} ⊆ ⋃ F, E F := by
    intro f hf
    obtain ⟨_, ⟨s, hsT, rfl⟩, hs⟩ := (closure_inter_open_nonempty_iff isOpen_Ioo).mp hf
    obtain ⟨q, hq⟩ := exists_sample_of_open_hit f ⟨s, hsT.2, hs⟩
    exact mem_iUnion.mpr ⟨{q}, q, Finset.mem_singleton_self q, hq⟩
  apply le_trans (mul_le_mul' (measure_mono hsub) le_rfl)
  rw [hE.measure_iUnion, ENNReal.iSup_mul]
  apply iSup_le
  intro F
  let S := insert 0 (F.image g)
  have hSn : 0 < S.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  let n := S.card - 1
  have hn : S.card = n + 1 := by dsimp [n]; omega
  let e := S.orderEmbOfFin hn
  let z (j : ℕ) := e ⟨min j n, (min_le_right j n).trans_lt (Nat.lt_succ_self n)⟩
  have hz : Monotone z := by
    intro i j hij
    exact e.monotone (min_le_min_right n hij)
  have hz0 : z 0 = 0 := by
    have hmin : S.min' ⟨0, Finset.mem_insert_self _ _⟩ = 0 := by
      exact le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) zero_le
    change e ⟨0, Nat.succ_pos n⟩ = 0
    rw [Finset.orderEmbOfFin_zero hn (Nat.succ_pos n), hmin]
  have hzT : z n ≤ T := by
    have hm : z n ∈ S := Finset.orderEmbOfFin_mem _ hn _
    rcases Finset.mem_insert.mp hm with hh | hh
    · rw [hh]; exact zero_le
    · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hh
      rw [← hq]
      exact hg q
  apply le_trans (mul_le_mul' (measure_mono ?_) le_rfl)
    (measure_grid_hit_mul_le_occupation hzero hmono hind hL hz hz0 hzT (h := h) ha)
  intro f hf
  obtain ⟨q, hq, hf⟩ := hf
  have hmem : g q ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq)
  obtain ⟨i, hi⟩ : g q ∈ range e := by rwa [Finset.range_orderEmbOfFin _ hn]
  have hin : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.2
  refine ⟨i, hin, ?_⟩
  have heq : z i = g q := by
    dsimp [z]
    rw [← hi]
    congr 1
    exact Fin.ext (min_eq_left hin)
  rw [heq]
  exact ⟨hf.1.le, hf.2.le⟩

/-- For a time interval of length proportional to `ε ^ ρ`, the expected occupation below
`ε` is at least a fixed positive fraction of the interval length. -/
theorem truncated_smallIncrementMass_lower {P : Measure DLoc} [IsProbabilityMeasure P]
    {ρ κ : ℝ} (hκ : 0 < κ)
    (hzero : ∀ᵐ f : DLoc ∂P, f.1 0 = 0)
    (hmono : ∀ᵐ f : DLoc ∂P, Monotone f.1)
    (hL : ∀ t : ℝ≥0, ∀ q : ℝ, 0 ≤ q →
      ∫ f, Real.exp (-q * (f.1 t - f.1 0)) ∂P = Real.exp (-κ * (t : ℝ) * q ^ ρ))
    {ε : ℝ} (hε : 0 < ε) {h : ℝ≥0} (hh : (h : ℝ) ≤ ε ^ ρ / (2 * κ)) :
    ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ)) - Real.exp (-1)) * (h : ℝ≥0∞) ≤
      ∫⁻ v in Ioc (0 : ℝ) (h : ℝ), P {f : DLoc | f.1 v.toNNReal ≤ ε} := by
  let c := Real.exp (-(1 / 2 : ℝ)) - Real.exp (-1)
  have hscale : 0 < ε ^ ρ := Real.rpow_pos_of_pos hε _
  have hC : 0 ≤ c := sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))
  calc
    _ = ∫⁻ _ in Ioc (0 : ℝ) (h : ℝ), ENNReal.ofReal c := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
      let A := {f : DLoc | f.1 v.toNNReal ≤ ε}
      have hA : MeasurableSet A :=
        measurableSet_le (DLoc.measurable_eval _) measurable_const
      let q := ε⁻¹
      have hq : 0 ≤ q := (inv_pos.mpr hε).le
      have hv0 : 0 ≤ v := (show 0 < v from hv.1).le
      have hv' : v ≤ ε ^ ρ / (2 * κ) := hv.2.trans hh
      have hpower : q ^ ρ = (ε ^ ρ)⁻¹ := Real.inv_rpow hε.le _
      have hle : -(1 / 2 : ℝ) ≤ -κ * v * q ^ ρ := by
        rw [hpower, ← div_eq_mul_inv]
        apply (le_div_iff₀ hscale).mpr
        have h := (le_div_iff₀ (show 0 < 2 * κ by positivity)).mp hv'
        nlinarith
      have hLap := lintegral_exp_neg_increment hmono
        (s := 0) (t := v.toNNReal) zero_le hq
        (hL v.toNNReal q hq)
      rw [Real.coe_toNNReal _ hv0] at hLap
      have hbound :
          ENNReal.ofReal (Real.exp (-κ * v * q ^ ρ)) ≤
            P A + ENNReal.ofReal (Real.exp (-1)) := by
        rw [← hLap]
        calc
          _ ≤ ∫⁻ f, A.indicator (fun _ => (1 : ℝ≥0∞)) f +
              ENNReal.ofReal (Real.exp (-1)) ∂P := by
            apply lintegral_mono_ae
            filter_upwards [hzero, hmono] with f hf hm
            rw [hf, sub_zero]
            by_cases ha : f ∈ A
            · rw [indicator_of_mem ha]
              refine le_trans ?_ (le_add_right le_rfl)
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq)
                  (hf ▸ hm (zero_le (a := v.toNNReal)))))
            · rw [indicator_of_notMem ha, zero_add]
              apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
              have hgt : ε ≤ f.1 v.toNNReal := (lt_of_not_ge ha).le
              change -(ε⁻¹) * f.1 v.toNNReal ≤ -1
              rw [neg_mul, neg_le_neg_iff, inv_mul_eq_div]
              exact (le_div_iff₀ hε).mpr (by simpa using hgt)
          _ = _ := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
            congr 1
            exact lintegral_indicator_one hA
      have hsum : P A + ENNReal.ofReal (Real.exp (-1)) ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨measure_ne_top P A, ENNReal.ofReal_ne_top⟩
      have hreal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hsum).mpr hbound
      rw [ENNReal.toReal_add (measure_ne_top P A) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (Real.exp_pos _).le,
        ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
      apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top P A)).mp
      rw [ENNReal.toReal_ofReal hC]
      exact sub_le_iff_le_add.mpr ((Real.exp_le_exp.mpr hle).trans hreal)

/-- Each disjoint family of enlarged intervals has a bounded expected number of range hits. -/
theorem sum_measure_range_hit_mul_le {P : Measure DLoc} [IsProbabilityMeasure P]
    {ρ κ : ℝ} (hzero : ∀ᵐ f : DLoc ∂P, f.1 0 = 0)
    (hmono : ∀ᵐ f : DLoc ∂P, Monotone f.1)
    (hind : HasIndepIncrements (fun t (f : DLoc) => f.1 t) P)
    (hL : ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q →
      ∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂P =
        Real.exp (-κ * ((t - s : ℝ≥0) : ℝ) * q ^ ρ))
    (T h : ℝ≥0) {ε : ℝ} (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hdisj : Pairwise (Disjoint on fun n => Icc (a n) (b n + ε))) :
    (∑' n, P {f : DLoc | (closure (f.1 '' Icc 0 T) ∩ Ioo (a n) (b n)).Nonempty}) *
        (∫⁻ v in Ioc (0 : ℝ) (h : ℝ), P {f : DLoc | f.1 v.toNNReal ≤ ε}) ≤
      ((T + h : ℝ≥0) : ℝ≥0∞) := by
  let B (n : ℕ) := Icc (a n) (b n + ε)
  have hm (n : ℕ) : Measurable (fun f : DLoc => occupation f (T + h) (B n)) := by
    let E := (fun p : ℝ × DLoc => p.2.1 p.1.toNNReal) ⁻¹' B n
    have hE : MeasurableSet E := measurable_realTimeEval measurableSet_Icc
    have hEq (f : DLoc) :
        occupation f (T + h) (B n) =
          (volume.restrict (Icc 0 ((T + h : ℝ≥0) : ℝ)))
            (Prod.mk f ⁻¹' Prod.swap ⁻¹' E) := by
      rw [occupation, Measure.map_apply _ measurableSet_Icc]
      · rfl
      · exact measurable_realTimeEval.comp (measurable_id.prodMk measurable_const)
    simp_rw [hEq]
    exact measurable_measure_prodMk_left (measurable_swap hE)
  rw [← ENNReal.tsum_mul_right]
  calc
    _ ≤ ∑' n, ∫⁻ f, occupation f (T + h) (B n) ∂P :=
      ENNReal.tsum_le_tsum fun n =>
        measure_range_hit_mul_le_occupation hzero hmono hind hL T h (ha n)
    _ = ∫⁻ f, ∑' n, occupation f (T + h) (B n) ∂P := by
      rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
    _ ≤ ∫⁻ f, occupation f (T + h) univ ∂P := by
      apply lintegral_mono
      intro f
      change (∑' n, occupation f (T + h) (Icc (a n) (b n + ε))) ≤ _
      rw [← measure_iUnion (μ := occupation f (T + h)) hdisj (fun _ => measurableSet_Icc)]
      exact measure_mono (subset_univ _)
    _ = _ := by
      have he (f : DLoc) : occupation f (T + h) univ = ((T + h : ℝ≥0) : ℝ≥0∞) := by
        have hf : Measurable (fun u : ℝ => f.1 u.toNNReal) :=
          measurable_realTimeEval.comp (measurable_id.prodMk measurable_const)
        rw [occupation, Measure.map_apply hf MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply_univ, Real.volume_Icc,
          sub_zero, ENNReal.ofReal_coe_nnreal]
      simp_rw [he, lintegral_const, measure_univ, mul_one]

end BGW.StableTrees.RecordRangeDimensionAux
