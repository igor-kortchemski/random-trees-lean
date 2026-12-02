/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeSize
public import BGW.StableTrees.JointExcursion
public import BGW.StableTrees.RealAttractionInteger
public import BGW.Skorokhod.ScalingContinuous
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeEvents
import BGW.StableTrees.LeafConditioning.ClassicalLimits.Perturbation
import BGW.StableTrees.RealAttractionBounds
import BGW.Skorokhod.OptionalGaps

/-!
# Random-time transport over a deterministic marked clock

Moving deterministic pair prefixes to the diverging random tree size, with the amplitude and time
changes controlled in probability.
-/

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning
open BGW.Skorokhod BGW.StableTrees.TailPair
open scoped ENNReal NNReal Topology

noncomputable section
theorem probability_continuous_pair {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, ProbabilityMeasure (Ω n)) {X Y : ∀ n, Ω n → ℝ} {c d : ℝ}
    (hX : ∀ ε > 0, Tendsto
      (fun n => (P n).toMeasure.real {ω | ε < dist (X n ω) c}) atTop (𝓝 0))
    (hY : ∀ ε > 0, Tendsto
      (fun n => (P n).toMeasure.real {ω | ε < dist (Y n ω) d}) atTop (𝓝 0))
    {G : ℝ × ℝ → ℝ} (hG : ContinuousAt G (c, d)) :
    ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real
      {ω | ε < dist (G (X n ω, Y n ω)) (G (c, d))}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hG ε hε
  have hlim := (hX (δ / 2) (half_pos hδ)).add (hY (δ / 2) (half_pos hδ))
  simp only [zero_add] at hlim
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hlim
  apply (measureReal_mono (s₂ := {ω | δ / 2 < dist (X n ω) c} ∪
    {ω | δ / 2 < dist (Y n ω) d}) ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_contra hout
  have hx : dist (X n ω) c ≤ δ / 2 := le_of_not_gt (fun h => hout (Or.inl h))
  have hy : dist (Y n ω) d ≤ δ / 2 := le_of_not_gt (fun h => hout (Or.inr h))
  have hp : dist (X n ω, Y n ω) (c, d) < δ := by
    rw [Prod.dist_eq]
    exact max_lt (hx.trans_lt (half_lt_self hδ)) (hy.trans_lt (half_lt_self hδ))
  exact (not_lt_of_ge (hclose hp).le) hω

theorem probability_const {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, ProbabilityMeasure (Ω n)) {x : ℕ → ℝ} {c : ℝ}
    (hx : Tendsto x atTop (𝓝 c)) :
    ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real {_ω | ε < dist (x n) c})
      atTop (𝓝 0) := by
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [(tendsto_iff_dist_tendsto_zero.mp hx).eventually (gt_mem_nhds hε)] with n hn
  simp [not_lt_of_gt hn]

theorem probability_continuous {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, ProbabilityMeasure (Ω n)) {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : ∀ ε > 0, Tendsto
      (fun n => (P n).toMeasure.real {ω | ε < dist (X n ω) c}) atTop (𝓝 0))
    {G : ℝ → ℝ} (hG : ContinuousAt G c) :
    ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real
      {ω | ε < dist (G (X n ω)) (G c)}) atTop (𝓝 0) :=
  probability_continuous_pair P (X := X) (Y := fun _ _ => (0 : ℝ))
    (c := c) (d := 0) (G := fun p : ℝ × ℝ => G p.1) hX
    (probability_const P (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    (hG.comp continuous_fst.continuousAt)

theorem probability_max_index {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, ProbabilityMeasure (Ω n)) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    {m : ∀ n, Ω n → ℕ} {c : ℝ} (hc : 0 < c)
    (hm : ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real
      {ω | ε < dist ((m n ω : ℝ) / q n) c}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real
      {ω | ε < dist ((max (m n ω) 1 : ℕ) / (q n : ℝ)) c}) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun n => 1 / (q n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hqtop
  have ht := probability_continuous_pair P hm (probability_const P hsmall)
    (continuous_fst.max continuous_snd).continuousAt
  simp only [max_eq_left hc.le] at ht
  intro ε hε
  apply (ht ε hε).congr'
  filter_upwards [hqtop.eventually_ge_atTop 1] with n hn
  congr 1
  ext ω
  have hnR : (0 : ℝ) < q n := by exact_mod_cast hn
  have heq : (max (m n ω) 1 : ℕ) / (q n : ℝ) =
      max ((m n ω : ℝ) / q n) (1 / (q n : ℝ)) := by
    by_cases hm0 : m n ω = 0
    · simp [hm0]
    · have hm1 : 1 ≤ m n ω := by omega
      rw [max_eq_left hm1, max_eq_left]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hm1) hnR.le
  change (ε < dist (max ((m n ω : ℝ) / q n) (1 / (q n : ℝ))) c) ↔
    (ε < dist ((max (m n ω) 1 : ℕ) / (q n : ℝ)) c)
  rw [heq]


theorem probability_index_ratio {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, ProbabilityMeasure (Ω n)) {q r : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    {m : ∀ n, Ω n → ℕ} {c : ℝ} (hc : 0 < c)
    (hr : Tendsto (fun n => (r n : ℝ) / q n) atTop (𝓝 c))
    (hm : ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real
      {ω | ε < dist ((m n ω : ℝ) / q n) c}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real
      {ω | ε < dist ((m n ω : ℝ) / r n) 1}) atTop (𝓝 0) := by
  have ht := probability_continuous_pair P
    (G := fun p : ℝ × ℝ => p.1 / p.2) hm (probability_const P hr)
    (continuous_fst.continuousAt.div continuous_snd.continuousAt hc.ne')
  simp only [div_self hc.ne'] at ht
  intro ε hε
  apply (ht ε hε).congr'
  filter_upwards [hqtop.eventually (eventually_ne_atTop (0 : ℕ))] with n hn
  congr 1
  ext ω
  change (ε < dist (((m n ω : ℝ) / q n) / ((r n : ℝ) / q n)) 1) ↔
    (ε < dist ((m n ω : ℝ) / r n) 1)
  rw [div_div_div_cancel_right₀ (show (q n : ℝ) ≠ 0 by exact_mod_cast hn)]

theorem probability_norming_ratio {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, ProbabilityMeasure (Ω n)) {ν : ProbabilityMeasure ℝ} {θ : ℝ}
    {B : ℕ → ℝ}
    (hB : IsRealStableAttracted ν θ B) {r : ℕ → ℕ} (hrtop : Tendsto r atTop atTop)
    {m : ∀ n, Ω n → ℕ}
    (hm : ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real
      {ω | ε < dist ((m n ω : ℝ) / r n) 1}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real
      {ω | ε < dist (B (m n ω) / B (r n)) 1}) atTop (𝓝 0) := by
  intro ε hε
  have hp : ContinuousAt (fun x : ℝ => x ^ (1 / θ)) 1 :=
    Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
  obtain ⟨η, hη, hpη⟩ := Metric.continuousAt_iff.mp hp (ε / 2) (half_pos hε)
  let δ := min (η / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (half_pos hη) (by norm_num)
  have hδη : δ < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨N, hN⟩ := hB.uniform_ratio (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 2) (ε / 2) (half_pos hε)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (hm δ hδ)
  filter_upwards [hrtop.eventually_ge_atTop N, hrtop.eventually_ge_atTop 1] with n hn hn1
  apply measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  by_contra hnot
  have hrat : |(m n ω : ℝ) / r n - 1| ≤ δ := by
    simpa only [Real.dist_eq] using le_of_not_gt hnot
  have hrpos : (0 : ℝ) < r n := by exact_mod_cast hn1
  have hbds := abs_le.mp hrat
  have hlo : (1 / 2 : ℝ) * r n ≤ m n ω :=
    (le_div_iff₀ hrpos).mp (by linarith [hbds.1])
  have hhi : (m n ω : ℝ) ≤ 2 * r n :=
    (div_le_iff₀ hrpos).mp (by linarith [hbds.2])
  have happrox := hN (r n) hn (m n ω) hlo hhi
  have hpclose : |((m n ω : ℝ) / r n) ^ (1 / θ) - 1| < ε / 2 := by
    have hdist : dist ((m n ω : ℝ) / r n) 1 < η := by
      rw [Real.dist_eq]
      exact hrat.trans_lt hδη
    simpa only [Real.dist_eq, Real.one_rpow] using hpη hdist
  have htri := abs_sub_le (B (m n ω) / B (r n))
    (((m n ω : ℝ) / r n) ^ (1 / θ)) 1
  change ε < dist (B (m n ω) / B (r n)) 1 at hω
  rw [Real.dist_eq] at hω
  linarith



theorem ae_continuousAt_exc_prefix {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {a b : ℝ≥0} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∀ᵐ z ∂((excLaw θ).map (restrictPair hb.le)).toMeasure,
      ContinuousAt (z.1 : Set.Icc (0 : ℝ) b → ℝ)
        ⟨(a : ℝ), a.coe_nonneg, NNReal.coe_le_coe.mpr hab⟩ := by
  let t : Set.Icc (0 : ℝ) b := ⟨a, a.coe_nonneg, NNReal.coe_le_coe.mpr hab⟩
  have hleft : ∀ᵐ z ∂((excLaw θ).map (restrictPair hb.le)).toMeasure,
      Function.leftLim (z.1 : Set.Icc (0 : ℝ) b → ℝ) t = z.1 t := by
    change ∀ᵐ z ∂(((unitExcursionLaw θ : Measure Excursion).map (excursionPair θ 1)).map
      (restrictPair hb.le)), _
    rw [Measure.map_map (measurable_restrictPair hb.le) (measurable_excursionPair θ 1)]
    apply (ae_map_iff ((measurable_restrictPair hb.le).comp
      (measurable_excursionPair θ 1)).aemeasurable
      (measurableSet_eq_fun ((Skorokhod.measurable_leftLim_eval t).comp measurable_fst)
        ((Skorokhod.measurable_eval t).comp measurable_fst))).mpr
    filter_upwards [levyExcLaw_noFixedJump hθ a ⟨ha, hab.trans_lt hb⟩] with e he
    change Function.leftLim (excursionRestrict b e) t = excursionRestrict b e t
    rw [leftLim_excursionRestrict b a ha hab e]
    exact he
  filter_upwards [hleft] with z hz
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, (Skorokhod.isCadlag z.1).isRightContinuous _⟩
  change Tendsto z.1 (𝓝[<] t) (𝓝 (z.1 t))
  simpa only [hz] using (Skorokhod.isCadlag z.1).tendsto_nhdsLT_leftLim t




noncomputable def clockScale (r : ℕ) (τ : LocallyFinite.Tree) : Ioi (0 : ℝ) :=
  ⟨(max (treeSize τ) 1 : ℕ) / (max r 1 : ℕ),
    div_pos (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
      (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))⟩

theorem measurable_clockScale (r : ℕ) : Measurable (fun τ => (clockScale r τ : ℝ)) :=
  (((measurable_from_nat (f := fun z : ℕ => ((max z 1 : ℕ) : ℝ))).comp
    measurable_treeSize)).div_const _

theorem scale_treePair_eq_sizePair (B B' : ℕ → ℝ) {r : ℕ}
    (hr : 0 < r) (hBr : B' r ≠ 0) (a b : ℝ≥0)
    (τ : LocallyFinite.Tree) (hz : 0 < treeSize τ) (S : Ioi (0 : ℝ))
    (hS : (S : ℝ) = treeSize τ / (r : ℝ)) (hSa : (S : ℝ) * a ≤ b) :
    (timeSpaceScale (a : ℝ) b.coe_nonneg
        ((treePairPath B' r b τ).1, B' r / B (treeSize τ), S),
      timeSpaceScaleC (a : ℝ) b.coe_nonneg
        ((treePairPath B' r b τ).2, (B (treeSize τ) / B' r) * (r / (treeSize τ : ℝ)), S)) =
      GeneralAFunctional.sizePair B a τ := by
  let z := treeSize τ
  have hzR : (z : ℝ) ≠ 0 := by exact_mod_cast hz.ne'
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have htime (u : Icc (0 : ℝ) a) : (S : ℝ) * u ≤ b :=
    (mul_le_mul_of_nonneg_left u.2.2 S.2.le).trans hSa
  have harg (u : Icc (0 : ℝ) a) : (r : ℝ) * ((S : ℝ) * u) = (z : ℝ) * u := by
    rw [hS]
    dsimp only [z]
    field_simp
  apply Prod.ext
  · apply Skorokhod.ext
    intro u
    change B' r / B z *
      (BGW.Probability.RealWalk.partialSum (PathTail.treeIncrementSeq τ)
        ⌊(r : ℝ) * min ((S : ℝ) * u) b⌋₊ / B' r) =
      BGW.Probability.RealWalk.partialSum (PathTail.treeIncrementSeq τ)
        ⌊(z : ℝ) * u⌋₊ / B z
    rw [min_eq_left (htime u), harg u]
    exact div_mul_div_cancel₀' hBr _ _
  · apply ContinuousMap.ext
    intro u
    simp only [timeSpaceScaleC, treePairPath, treeHeightPath,
      dite_eq_left (continuous_treeHeightLin τ), ContinuousMap.coe_mk, GeneralAFunctional.sizePair]
    change (B z / B' r * (r / (z : ℝ))) *
        (B' r / r * treeHeightLin τ ((r : ℝ) * min ((S : ℝ) * u) b)) =
      B z / z * treeHeightLin τ ((z : ℝ) * u)
    rw [min_eq_left (htime u), harg u]
    field_simp [hBr, hrR, hzR]



theorem tendsto_sizePair_of_deterministic {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    (B' : ℕ → ℝ) (hdom : StableDomain μ θ B')
    (hnorm : Tendsto (fun n => B n / B' n) atTop (𝓝 1)) {A : Set ℕ}
    {a : ℝ≥0} (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k))
    (hsize : ∀ ε > 0, Tendsto (fun k => (zetaATreeLaw μ A (q k)).toMeasure.real
      {τ | ε < dist ((treeSize τ : ℝ) / q k) (1 / (μ.toMeasure A).toReal)}) atTop (𝓝 0))
    (hfixed : ∀ (C : ℕ → ℝ), StableDomain μ θ C → ∀ (b : ℝ≥0),
      (hb : b ∈ Set.Ioo (0 : ℝ≥0) 1) →
      Tendsto (fun k => (zetaATreeLaw μ A (q k)).map
        (TailPair.treePairPath C ⌊(q k : ℝ) / (μ.toMeasure A).toReal⌋₊ b)) atTop
        (𝓝 ((excLaw θ).map (restrictPair hb.2.le)))) :
    Tendsto (fun k => (zetaATreeLaw μ A (q k)).map (GeneralAFunctional.sizePair B a)) atTop
      (𝓝 ((excLaw θ).map (restrictPair ha.2.le))) := by
  change 0 < a ∧ a < 1 at ha
  let b : ℝ≥0 := (a + 1) / 2
  have hab : a < b := by
    change (a : ℝ) < (b : ℝ)
    dsimp [b]
    linarith [show (a : ℝ) < 1 from ha.2]
  have hb : b ∈ Set.Ioo (0 : ℝ≥0) 1 := by
    refine ⟨ha.1.trans hab, ?_⟩
    change (b : ℝ) < 1
    dsimp [b]
    linarith [show (a : ℝ) < 1 from ha.2]
  have ha0 : (0 : ℝ) < a := NNReal.coe_pos.mpr ha.1
  have hb0 : (0 : ℝ) < b := NNReal.coe_pos.mpr hb.1
  have habR : (a : ℝ) < b := NNReal.coe_lt_coe.mpr hab
  have hA := measure_ne_zero_of_sequence hc hne hqtop hq
  have hp : 0 < (μ.toMeasure A).toReal := ENNReal.toReal_pos hA (measure_ne_top _ _)
  let P := fun k => zetaATreeLaw μ A (q k)
  let r := fun k => ⌊(q k : ℝ) / (μ.toMeasure A).toReal⌋₊
  let Z := fun k => treePairPath B' (r k) b
  let K := fun k τ => (B' (r k) / B (treeSize τ),
    B (treeSize τ) / B' (r k) * ((r k : ℝ) / treeSize τ))
  let S := fun k => clockScale (r k)
  let G := fun k τ =>
    (Skorokhod.timeSpaceScale (a : ℝ) b.coe_nonneg ((Z k τ).1, (K k τ).1, S k τ),
      Skorokhod.timeSpaceScaleC (a : ℝ) b.coe_nonneg ((Z k τ).2, (K k τ).2, S k τ))
  have hscale : Tendsto (fun k => (q k : ℝ) / (μ.toMeasure A).toReal) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hqtop).atTop_div_const hp
  have hrtop : Tendsto r atTop atTop := tendsto_nat_floor_atTop.comp hscale
  have hrdet : Tendsto (fun k => (r k : ℝ) / q k) atTop
      (𝓝 (1 / (μ.toMeasure A).toReal)) := by
    have ht := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hscale).mul_const
      (1 / (μ.toMeasure A).toReal)
    convert ht using 1
    · funext k
      dsimp only [r, Function.comp_apply]
      field_simp [hp.ne']
    · simp
  have hratio := probability_index_ratio P hqtop (one_div_pos.mpr hp) hrdet hsize
  have hBNraw := probability_norming_ratio P hB hrtop hratio
  have hBN := probability_continuous_pair P (G := fun p : ℝ × ℝ => p.1 * p.2)
    hBNraw (probability_const P (hnorm.comp hrtop))
    (continuous_fst.mul continuous_snd).continuousAt
  simp only [one_mul] at hBN
  have hBN' : ∀ ε > 0, Tendsto (fun k => (P k).toMeasure.real
      {τ | ε < dist (B (treeSize τ) / B' (r k)) 1}) atTop (𝓝 0) := by
    intro ε hε
    apply (hBN ε hε).congr'
    filter_upwards [hrtop.eventually hB.pos] with k hk
    congr 1
    ext τ
    change (ε < dist (B (treeSize τ) / B (r k) * (B (r k) / B' (r k))) 1) ↔ _
    rw [div_mul_div_cancel₀ hk.ne']
    rfl
  have hK₁ := probability_continuous P (G := fun x : ℝ => 1 / x) hBN'
    (continuousAt_const.div continuousAt_id one_ne_zero)
  simp only [one_div_div, div_one] at hK₁
  have hRinv := probability_continuous P (G := fun x : ℝ => 1 / x) hratio
    (continuousAt_const.div continuousAt_id one_ne_zero)
  simp only [one_div_div, div_one] at hRinv
  have hK₂ := probability_continuous_pair P (G := fun p : ℝ × ℝ => p.1 * p.2) hBN' hRinv
    (continuous_fst.mul continuous_snd).continuousAt
  simp only [one_mul] at hK₂
  have hKerr : ∀ ε > 0, Tendsto (fun k => (P k).toMeasure.real
      {τ | ε < dist (K k τ) 1}) atTop (𝓝 0) := by
    intro ε hε
    have hlim := (hK₁ ε hε).add (hK₂ ε hε)
    simp only [zero_add] at hlim
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) hlim
    have heq : {τ | ε < dist (K k τ) 1} =
        {τ | ε < dist (B' (r k) / B (treeSize τ)) 1} ∪
          {τ | ε < dist (B (treeSize τ) / B' (r k) * ((r k : ℝ) / treeSize τ)) 1} := by
      ext τ
      change ε < max _ _ ↔ (_ ∨ _)
      exact lt_max_iff
    rw [heq]
    exact measureReal_union_le _ _
  have hmaxsize := probability_max_index P hqtop (one_div_pos.mpr hp) hsize
  have hSratio := probability_index_ratio P hqtop (one_div_pos.mpr hp) hrdet hmaxsize
  have hSerr : ∀ ε > 0, Tendsto (fun k => (P k).toMeasure.real
      {τ | ε < dist (S k τ : ℝ) 1}) atTop (𝓝 0) := by
    intro ε hε
    apply (hSratio ε hε).congr'
    filter_upwards [hrtop.eventually_ge_atTop 1] with k hk
    congr 1
    ext τ
    change (ε < dist ((max (treeSize τ) 1 : ℕ) / (r k : ℝ)) 1) ↔ _
    simp only [S, clockScale, max_eq_left hk]
    rfl
  have hZm : ∀ k, Measurable (Z k) := fun k => measurable_treePairPath B' (r k) b
  have hBz : Measurable (fun τ => B (treeSize τ)) :=
    (measurable_from_nat (f := B)).comp measurable_treeSize
  have hzr : Measurable (fun τ => (treeSize τ : ℝ)) :=
    (measurable_from_nat (f := fun z : ℕ => (z : ℝ))).comp measurable_treeSize
  have hKm : ∀ k, Measurable (K k) := fun k =>
    (measurable_const.div hBz).prodMk ((hBz.div measurable_const).mul (measurable_const.div hzr))
  have hSm : ∀ k, Measurable (fun τ => (S k τ : ℝ)) := fun k => measurable_clockScale _
  have hGm : ∀ k, Measurable (G k) := fun k =>
    ((measurable_timeSpaceScale (a : ℝ) b.coe_nonneg).comp
      ((hZm k).fst.prodMk ((hKm k).fst.prodMk (hSm k).subtype_mk))).prodMk
    ((measurable_timeSpaceScaleC (a : ℝ) b.coe_nonneg).comp
      ((hZm k).snd.prodMk ((hKm k).snd.prodMk (hSm k).subtype_mk)))
  have hlim :=
    ClassicalLimits.Perturbation.tendsto_map_timeSpaceScale_pair_of_scales_tendsto_one
      ha.1 hab P Z K S hZm hKm hSm
    ((excLaw θ).map (restrictPair hb.2.le))
    (hfixed B' hdom b hb)
    (ae_continuousAt_exc_prefix hB.index_mem ha.1 hab.le hb.2) hKerr hSerr
  have hlimlaw : ((excLaw θ).map (restrictPair hb.2.le)).map (restrictPair hab.le) =
      (excLaw θ).map (restrictPair ha.2.le) := by
    apply Subtype.ext
    change ((excLaw θ).toMeasure.map (restrictPair hb.2.le)).map (restrictPair hab.le) =
      (excLaw θ).toMeasure.map (restrictPair ha.2.le)
    erw [Measure.map_map (measurable_restrictPair hab.le) (measurable_restrictPair hb.2.le)]
    rfl
  rw [hlimlaw] at hlim
  have herr : ∀ ε > 0, Tendsto (fun k => (P k).toMeasure.real
      {τ | ε < dist (GeneralAFunctional.sizePair B a τ) (G k τ)}) atTop (𝓝 0) := by
    intro ε hε
    let η := ((b : ℝ) - a) / (2 * a)
    have hη : 0 < η := div_pos (sub_pos.mpr habR) (mul_pos (by norm_num) ha0)
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (hSerr η hη)
    filter_upwards [hqtop.eventually_ge_atTop 1, hrtop.eventually_ge_atTop 1,
      hrtop.eventually_ge_atTop 1] with k hqk hrk _
    have hmem := ae_finite_marks (hq k)
    have hsub : {τ | ε < dist (GeneralAFunctional.sizePair B a τ) (G k τ)} ≤ᵐ[
        (P k).toMeasure]
        {τ | η < dist (S k τ : ℝ) 1} := by
      filter_upwards [hmem] with τ hτ hbadτ
      by_contra hout
      have hsg : dist (S k τ : ℝ) 1 ≤ η := le_of_not_gt hout
      have hz : 0 < treeSize τ := by
        obtain ⟨t, rfl, _⟩ := hτ
        rw [treeSize_toLocallyFinite]
        exact t.size_pos
      have hSeq : (S k τ : ℝ) = treeSize τ / (r k : ℝ) := by
        change ((max (treeSize τ) 1 : ℕ) : ℝ) / (max (r k) 1 : ℕ) = _
        rw [max_eq_left (Nat.succ_le_iff.mpr hz), max_eq_left hrk]
      have hSa : (S k τ : ℝ) * a ≤ b := by
        rw [Real.dist_eq] at hsg
        have hsupper := (abs_le.mp hsg).2
        have heq : η * (a : ℝ) = ((b : ℝ) - a) / 2 := by
          dsimp [η]
          field_simp [ha0.ne']
        have hmul := mul_le_mul_of_nonneg_right
          (show (S k τ : ℝ) ≤ 1 + η by linarith) a.coe_nonneg
        nlinarith
      have hid : G k τ = GeneralAFunctional.sizePair B a τ :=
        scale_treePair_eq_sizePair B B' (by omega : 0 < r k)
          (hdom.pos _ (by omega)).ne' a b τ hz (S k τ) hSeq hSa
      change ε < dist (GeneralAFunctional.sizePair B a τ) (G k τ) at hbadτ
      rw [hid, dist_self] at hbadτ
      exact (not_lt.mpr hε.le) hbadτ
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  exact BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P
    (fun _ => GeneralAFunctional.measurable_sizePair B a) hGm herr hlim



end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux
