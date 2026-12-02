/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxWeightRow
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxOldCharacteristic
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxMarkedMean
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRenewal

/-!
# Nerman's relative characteristic limit on a grid

A cut at an earlier grid time decomposes the population sum into the past and the
daughter rows. The old-characteristic bound controls the past and the far frontier
bound controls the means of the daughters that are too young for the renewal estimate.
-/

noncomputable section

open BGW.LocallyFinite Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

variable {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)
variable [IsProbabilityMeasure M.law]

private theorem exists_characteristicMean_bound
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hp : M.PositiveBirths) (hone : M.MalthusianOne)
    {l : ℝ} (hlim : Tendsto (discountedCharacteristicMean M χ) atTop (𝓝 l)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, |discountedCharacteristicMean M χ a| ≤ C := by
  obtain ⟨E₀, hE₀, hE₀n, hEval₀⟩ := exists_measurable_characteristic_eval M χ hχ
  obtain ⟨V, hV, hVn, hVi, hVb⟩ := exists_measurable_markEnvelope M χ hχ
  let E (p : ℝ × (ℝ → ℝ)) := min (E₀ p) (V p.2)
  have hEm : Measurable E := hE₀.min (hV.comp measurable_snd)
  have hE (p) : 0 ≤ E p := le_min (hE₀n p) (hVn _)
  have hEV (p) : E p ≤ V p.2 := min_le_right _ _
  have hEval (u : Address) (A : Ω → ℝ) (hA : Measurable A)
      (hi : IndepFun A (fun ω => χ ω u) M.law) :
      ∀ᵐ ω ∂M.law, E (A ω, χ ω u) = χ ω u (A ω) := by
    filter_upwards [hEval₀ u A hA hi, hVb] with ω hω hv
    simp [E, hω, min_eq_left (hv u (A ω))]
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds l zero_lt_one))
  let P := M.law.map (characteristicField M χ)
  let B (x : CharacteristicField) := (fieldCharacteristicEnvelope V T x).toReal
  have hfinite := lintegral_fieldCharacteristicEnvelope_ne_top M χ hχ hint hp hone hV hVn hVi T
  have hBi : Integrable B P :=
    integrable_toReal_of_lintegral_ne_top
      (measurable_fieldCharacteristicEnvelope hV T).aemeasurable hfinite
  refine ⟨max (∫ x, B x ∂P) (|l| + 1), le_trans (by positivity) (le_max_right _ _), fun a => ?_⟩
  by_cases ha : T ≤ a
  · have h := hT a ha
    rw [Real.dist_eq] at h
    have habs := abs_add_le (discountedCharacteristicMean M χ a - l) l
    rw [sub_add_cancel] at habs
    exact (habs.trans (by linarith)).trans (le_max_right _ _)
  have hscore := (ae_lt_top (measurable_fieldCharacteristicEnvelope hV T) hfinite).mono
    fun x hx => fieldCharacteristicScore_le_envelope hE hEV (le_of_not_ge ha) hx.ne
  rw [← integral_fieldCharacteristicScore M χ hχ hp E hEm hEval,
    abs_of_nonneg (integral_nonneg_of_ae (hscore.mono fun _ h => h.1))]
  refine (integral_mono_ae ?_ hBi (hscore.mono fun _ h => h.2)).trans (le_max_left _ _)
  exact hBi.mono' ((measurable_fieldCharacteristicScore hEm).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (hscore.mono fun _ h => by simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2)

omit [IsProbabilityMeasure M.law] in
private theorem pastCharacteristic_le_old (χ : AddressedReproduction.Characteristic Ω)
    (ω : Ω) (t s A : ℝ) (hA : A < s - t)
    (hf : ∀ t, M.totalBirths t ω ≠ ⊤) (hpos : ∀ u x, 0 ≤ χ ω u x) :
    (∑' u : bornBy M t ω, χ ω u (s - M.birthTime ω u)) ≤
      M.characteristicSum (oldCharacteristic χ A) s ω := by
  let P := bornBy M t ω
  let f (u : Address) := χ ω u (s - M.birthTime ω u)
  let g (u : Address) := if Present (M.tree ω) u then
    oldCharacteristic χ A ω u (s - M.birthTime ω u) else 0
  let D := bornBy M (s - A) ω
  have hsub : Function.support g ⊆ D := by
    intro u hu
    by_cases hp : Present (M.tree ω) u
    · by_cases ha : A < s - M.birthTime ω u
      · exact ⟨hp, by linarith⟩
      · exact (hu (by simp [g, oldCharacteristic, hp, ha])).elim
    · exact (hu (by simp [g, hp])).elim
  rw [tsum_subtype P f, M.characteristicSum_eq]
  apply (summable_of_hasFiniteSupport ((finite_bornBy M t ω (hf t)).subset
    (support_indicator_subset ..))).tsum_le_tsum
  · intro u
    by_cases hu : u ∈ P
    · have ha : A < s - M.birthTime ω u :=
        hA.trans_le (sub_le_sub_left hu.2 _)
      rw [indicator_of_mem hu]
      simp [oldCharacteristic, hu.1, ha, f]
    · rw [indicator_of_notMem hu]
      by_cases hp : Present (M.tree ω) u <;>
        simp [oldCharacteristic, hp, apply_ite (LE.le (0 : ℝ)), hpos]
  · apply summable_of_hasFiniteSupport
    exact (finite_bornBy M (s - A) ω (hf _)).subset hsub

omit [IsProbabilityMeasure M.law] in
private theorem frontierMean_error_le
    (χ : AddressedReproduction.Characteristic Ω) (ω : Ω) (t L A l C η : ℝ)
    (hfin : M.totalBirths t ω ≠ ⊤) (hη : 0 ≤ η)
    (hC : ∀ a, |discountedCharacteristicMean M χ a| ≤ C)
    (hclose : ∀ a, L - A ≤ a → |discountedCharacteristicMean M χ a - l| ≤ η) :
    let D := comingGeneration M t ω
    let w (u : D) := Real.exp (-M.birthTime ω u)
    |(∑' u : D, w u * discountedCharacteristicMean M χ (t + L - M.birthTime ω u)) -
      l * comingGenerationWeight M t ω| ≤
      η * comingGenerationWeight M t ω + (C + |l|) * farGenerationWeight M t A ω := by
  intro D w
  let _ := (finite_comingGeneration M t ω hfin).fintype
  have hY : comingGenerationWeight M t ω = ∑' u : D, w u := by
    exact (tsum_subtype D (fun u => Real.exp (-M.birthTime ω u))).symm
  rw [hY, farGenerationWeight]
  simp only [tsum_fintype, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [show w u * discountedCharacteristicMean M χ (t + L - M.birthTime ω u) - l * w u =
    w u * (discountedCharacteristicMean M χ (t + L - M.birthTime ω u) - l) by ring,
    abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  by_cases h : t + A < M.birthTime ω u
  · rw [ite_eq_left h]
    have hbound : |discountedCharacteristicMean M χ (t + L - M.birthTime ω u) - l| ≤ C + |l| := by
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      exact add_le_add (hC _) le_rfl
    calc
      _ ≤ w u * (C + |l|) := mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg _)
      _ = (C + |l|) * w u := mul_comm _ _
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hη (Real.exp_nonneg _))
  · rw [ite_eq_right h, mul_zero, add_zero, mul_comm η]
    have hAge : L - A ≤ t + L - M.birthTime ω u := by linarith
    exact mul_le_mul_of_nonneg_left (hclose _ hAge) (Real.exp_nonneg _)

omit [IsProbabilityMeasure M.law] in
private theorem grid_population_decomposition (χ : AddressedReproduction.Characteristic Ω)
    (ω : Ω) (t L : ℝ) (ht : 0 ≤ t) (hpGlob : M.PositiveBirths)
    (hzGlob : ∀ ξ u x, x < 0 → χ ξ u x = 0)
    (hp : ∀ u i, i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i)
    (hz : ∀ u x, x < 0 → χ ω u x = 0)
    (hf : ∀ t, M.totalBirths t ω ≠ ⊤) :
    Real.exp (-(t + L)) * M.characteristicSum χ (t + L) ω =
      Real.exp (-(t + L)) * (∑' u : bornBy M t ω, χ ω u (t + L - M.birthTime ω u)) +
      Real.exp (-t) * nearDaughterCharacteristicError M χ t L L ω +
      ∑' u : comingGeneration M t ω, Real.exp (-M.birthTime ω u) *
        discountedCharacteristicMean M χ (t + L - M.birthTime ω u) := by
  rw [characteristicSum_eq_past_add_daughters M χ ht hp hz (hf _), mul_add, add_assoc]
  congr 1
  let D := comingGeneration M t ω
  let _ := (finite_comingGeneration M t ω (hf t)).fintype
  let N := (Finset.univ : Finset D).filter fun (u : D) => M.birthTime ω u ≤ t + L
  let e : (N : Set D) ≃ nearGeneration M t L ω :=
    { toFun := fun u => ⟨u.val.val, u.val.2, (Finset.mem_filter.mp u.2).2⟩
      invFun := fun u => ⟨⟨u.val, u.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let m := discountedCharacteristicMean M χ
  let f (u : D) :=
    let σ := M.birthTime ω u
    Real.exp (t - σ) *
      (Real.exp (-(t + L - σ)) * daughterSum M χ u (t + L - σ) ω - m (t + L - σ))
  have hrow : nearDaughterCharacteristicError M χ t L L ω = ∑ u ∈ N, f u := by
    unfold nearDaughterCharacteristicError
    rw [← e.tsum_eq]
    exact Finset.tsum_subtype N f
  rw [hrow]
  simp only [tsum_fintype, Finset.mul_sum, N, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  let σ := M.birthTime ω u
  let a := t + L - σ
  change Real.exp (-(t + L)) * daughterSum M χ u a ω =
    Real.exp (-t) * (if σ ≤ t + L then f u else 0) + Real.exp (-σ) * m a
  by_cases hu : σ ≤ t + L
  · rw [ite_eq_left hu]
    have he : Real.exp (-t) * Real.exp (t - σ) = Real.exp (-σ) := by
      rw [← Real.exp_add]; congr 1; ring
    have he' : Real.exp (-σ) * Real.exp (-a) = Real.exp (-(t + L)) := by
      rw [← Real.exp_add]; congr 1; dsimp [a]; ring
    change _ = Real.exp (-t) * (Real.exp (t - σ) *
      (Real.exp (-a) * daughterSum M χ u a ω - m a)) + Real.exp (-σ) * m a
    rw [← mul_assoc, he, mul_sub, ← mul_assoc, he']
    ring
  · have ha : a < 0 := sub_neg.mpr (lt_of_not_ge hu)
    have hD : daughterSum M χ u a ω = 0 := by
      unfold daughterSum
      calc
        _ = ∑' _ : Address, (0 : ℝ) := by
          apply tsum_congr
          intro v
          split_ifs with hv
          · have hbirth := birthTime_nonneg_of_present (daughterReproduction M u)
              (fun v i => hp (u.val ++ v) i) ((daughterReproduction M u).tree_eq ω ▸ hv)
            rw [(daughterReproduction M u).birthTime_eq ω v] at hbirth
            exact hz _ _ (sub_neg_of_lt (ha.trans_le hbirth))
          · rfl
        _ = _ := tsum_zero
    have hmean : m a = 0 := by
      unfold m discountedCharacteristicMean
      have he : (fun ξ => M.characteristicSum χ a ξ) =ᵐ[M.law] 0 := by
        filter_upwards [(positiveBirths_iff M).mp hpGlob] with ξ hξ
        rw [M.characteristicSum_eq]
        calc
          _ = ∑' _ : Address, (0 : ℝ) := by
            apply tsum_congr
            intro v
            split_ifs with hv
            · exact hzGlob ξ _ _
                (sub_neg_of_lt (ha.trans_le (birthTime_nonneg_of_present M hξ hv)))
            · rfl
          _ = _ := tsum_zero
      rw [integral_congr_ae he]
      simp
    simp [hu, hD, hmean]

omit [IsProbabilityMeasure M.law] in
private theorem tendsto_row_relative_weight
    (χ : AddressedReproduction.Characteristic Ω) (ω : Ω) (g : ℕ → ℝ)
    (hg : ∀ k, 0 ≤ g k) (L : ℝ) (hf : ∀ t, M.totalBirths t ω ≠ ⊤)
    (hsurv : ω ∈ M.survival)
    (hr : Tendsto (fun k : ℕ => nearDaughterCharacteristicError M χ (g k) L L ω /
      (nearGeneration M (g k) L ω).ncard) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => Real.exp (-g k) * nearDaughterCharacteristicError M χ (g k) L L ω /
      comingGenerationWeight M (g k) ω) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have h := Metric.tendsto_nhds.1 hr (ε / Real.exp L) (div_pos hε (Real.exp_pos L))
  filter_upwards [h] with k hk
  let t := g k
  let S := nearGeneration M t L ω
  let N : ℝ := S.ncard
  let Y := comingGenerationWeight M t ω
  let R := nearDaughterCharacteristicError M χ t L L ω
  have hY : 0 < Y := comingGenerationWeight_pos M t ω (hg k) hsurv (hf _)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hb : N * Real.exp (-(t + L)) ≤ Y :=
    near_count_mul_discount_le_weight M t L ω (hf t)
  have he : Real.exp (-(t + L)) * Real.exp L = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hb' : Real.exp (-t) * N / Y ≤ Real.exp L := by
    rw [div_le_iff₀ hY, ← he]
    convert mul_le_mul_of_nonneg_right hb (Real.exp_nonneg L) using 1 <;> ring
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg hN] at hk
  change |R| / N < ε / Real.exp L at hk
  change dist (Real.exp (-t) * R / Y) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hY]
  by_cases hN₀ : N = 0
  · have hS : S.Finite := (finite_comingGeneration M t ω (hf t)).subset fun _ hu => hu.1
    have hcard : S.ncard = 0 := by
      change (S.ncard : ℝ) = 0 at hN₀
      exact_mod_cast hN₀
    have hEmpty : S = ∅ := (Set.ncard_eq_zero hS).mp hcard
    have hR : R = 0 := by
      change nearDaughterCharacteristicError M χ t L L ω = 0
      unfold nearDaughterCharacteristicError
      rw [show nearGeneration M t L ω = ∅ from hEmpty]
      exact tsum_empty
    simp [hR, hε]
  have hprod : Real.exp (-t) * |R| / Y =
      (|R| / N) * (Real.exp (-t) * N / Y) := by field_simp
  rw [hprod]
  exact (mul_le_mul_of_nonneg_left hb' (div_nonneg (abs_nonneg _) hN)).trans_lt
    ((lt_div_iff₀ (Real.exp_pos L)).mp hk)

private theorem shifted_error_le
    {Z P R μ Y W l : ℝ} (hW : 0 < W) (hY : 0 < Y) (hP : 0 ≤ P)
    (h : Z = P + R + μ) :
    |Z / W - l| ≤ P / W +
      (|R / Y| + |μ - l * Y| / Y + |l * (1 - W / Y)|) / (W / Y) := by
  have hratio : 0 < W / Y := div_pos hW hY
  have he : Z / W - l = P / W + (R / Y + (μ - l * Y) / Y +
      l * (1 - W / Y)) / (W / Y) := by rw [h]; field_simp; ring
  rw [he]
  calc
    _ ≤ |P / W| + |(R / Y + (μ - l * Y) / Y + l * (1 - W / Y)) / (W / Y)| :=
      abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (show 0 ≤ P / W from div_nonneg hP hW.le)]
      rw [abs_div, abs_of_pos hratio]
      gcongr
      have h₁ := abs_add_le (R / Y) ((μ - l * Y) / Y)
      have h₂ := abs_add_le (R / Y + (μ - l * Y) / Y) (l * (1 - W / Y))
      simp only [abs_div, abs_of_pos hY] at h₁ ⊢
      linarith

/-- The shifted daughter rows, relative tail bounds and renewal mean imply (6.31). -/
public theorem ae_characteristicGrid_of_rows
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hp : M.PositiveBirths) (hone : M.MalthusianOne)
    (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d)
    (j : ℕ → ℕ) (hj : Tendsto j atTop atTop)
    (l : ℝ) (hm : Tendsto (discountedCharacteristicMean M χ) atTop (𝓝 l))
    (K C : ℝ)
    (hfar : ∀ᵐ ω ∂M.law, ω ∈ M.survival → ∀ᶠ t in atTop, ∀ A,
      farGenerationWeight M t A ω ≤ K * Real.exp (-A) * comingGenerationWeight M t ω)
    (hold : ∀ q : ℕ, ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      ∀ᶠ k : ℕ in atTop,
        let A := (j q : ℝ) * d
        let s := a + (k : ℝ) * d + A
        Real.exp (-s) * M.characteristicSum (oldCharacteristic χ A) s ω /
          comingGenerationWeight M s ω ≤ C * Real.exp (-A))
    (hshift : ∀ q : ℕ, ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun k : ℕ => comingGenerationWeight M (a + (k : ℝ) * d + 2 * ((j q : ℝ) * d)) ω /
        comingGenerationWeight M (a + (k : ℝ) * d) ω) atTop (𝓝 1))
    (hrow : ∀ q : ℕ, ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun k : ℕ =>
        let L := 2 * ((j q : ℝ) * d)
        let t := a + (k : ℝ) * d
        nearDaughterCharacteristicError M χ t L L ω / (nearGeneration M t L ω).ncard)
        atTop (𝓝 0)) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun k : ℕ => Real.exp (-(a + (k : ℝ) * d)) *
        M.characteristicSum χ (a + (k : ℝ) * d) ω /
          comingGenerationWeight M (a + (k : ℝ) * d) ω) atTop (𝓝 l) := by
  obtain ⟨B, hB₀, hB⟩ := exists_characteristicMean_bound M χ hχ hint hp hone hm
  let g (k : ℕ) := a + (k : ℝ) * d
  have hg₀ (k : ℕ) : 0 ≤ g k := by dsimp [g]; positivity
  have hmul : Tendsto (fun k : ℕ => (k : ℝ) * d) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos hd).2 tendsto_natCast_atTop_atTop
  have hg : Tendsto g atTop atTop := by
    refine tendsto_atTop.2 fun r => ((tendsto_atTop.1 hmul) (r - a)).mono ?_
    intro k hk
    dsimp [g]
    linarith
  let A (q : ℕ) := (j q : ℝ) * d
  have hA : Tendsto A atTop atTop := hmul.comp hj
  have htail := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hA)
  let Z (t : ℝ) (ω : Ω) := Real.exp (-t) * M.characteristicSum χ t ω
  have hreg := (regularCharacteristic_iff M χ).mp hχ
  filter_upwards [ae_finite_births_of_regular M hint hp hone χ hχ, (positiveBirths_iff M).mp hp,
    hfar, ae_all_iff.2 hold, ae_all_iff.2 hshift, ae_all_iff.2 hrow] with
    ω hf hpos hfarω holdω hshiftω hrowω hsurv
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := ε / 10
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hm η hη)
  have hTailK : Tendsto (fun q => (B + |l|) * K * Real.exp (-A q)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (B + |l|) * K)).mul htail
  have hTailC : Tendsto (fun q => C * Real.exp (-A q)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := C)).mul htail
  obtain ⟨q, ⟨hq, hq₀⟩, hqt, hqc⟩ :=
    ((hA.eventually_ge_atTop T).and (hA.eventually_gt_atTop 0)).and
      ((hTailK.eventually (Iio_mem_nhds hη)).and (hTailC.eventually (Iio_mem_nhds hη)))
      |>.exists
  let L := 2 * A q
  have hG (k m : ℕ) : g (k + m) = g k + (m : ℝ) * d := by
    dsimp [g]; push_cast; ring
  let Y (k : ℕ) := comingGenerationWeight M (g k) ω
  let W (k : ℕ) := comingGenerationWeight M (g k + L) ω
  have hY (k : ℕ) : 0 < Y k := comingGenerationWeight_pos M _ ω (hg₀ k) hsurv (hf _)
  have hW (k : ℕ) : 0 < W k := comingGenerationWeight_pos M _ ω
    (add_nonneg (hg₀ k) (mul_nonneg (by norm_num) hq₀.le)) hsurv (hf _)
  have hw := hshiftω q hsurv
  have hr := tendsto_row_relative_weight M χ ω g hg₀ L hf hsurv (hrowω q hsurv)
  have hl := (tendsto_const_nhds (x := l)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hw)
  have hl' : Tendsto (fun k => l * (1 - W k / Y k)) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using hl
  have hOld : ∀ᶠ k : ℕ in atTop,
      Real.exp (-(g k + L)) * M.characteristicSum (oldCharacteristic χ (A q)) (g k + L) ω /
        W k ≤ C * Real.exp (-(A q)) := by
    filter_upwards [(tendsto_add_atTop_nat (j q)).eventually (holdω q hsurv)] with k hk
    change Real.exp (-(g (k + j q) + A q)) *
      M.characteristicSum (oldCharacteristic χ (A q)) (g (k + j q) + A q) ω /
        comingGenerationWeight M (g (k + j q) + A q) ω ≤ _ at hk
    rw [hG, ← show A q = (j q : ℝ) * d from rfl,
      show g k + A q + A q = g k + L by dsimp [L]; ring] at hk
    exact hk
  have hlast : ∀ᶠ k : ℕ in atTop, dist (Z (g k + L) ω / W k) l < ε := by
    filter_upwards [hg.eventually (hfarω hsurv), hOld,
      Metric.tendsto_nhds.1 hr η hη, Metric.tendsto_nhds.1 hl' η hη,
      hw.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hfk hok hrk hlk hwk
    have hdec := grid_population_decomposition M χ ω (g k) L (hg₀ k) hp hreg.2.1 hpos
      (hreg.2.1 ω) hf
    have hPast : 0 ≤ Real.exp (-(g k + L)) *
        (∑' u : bornBy M (g k) ω, χ ω u (g k + L - M.birthTime ω u)) :=
      mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun u : bornBy M (g k) ω => hreg.1 ω u _)
    have herr := shifted_error_le (l := l) (hW k) (hY k) hPast hdec
    have hP := pastCharacteristic_le_old M χ ω (g k) (g k + L) (A q)
      (by dsimp [L]; linarith) hf (hreg.1 ω)
    have hP' := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hP (Real.exp_nonneg _)) (hW k).le).trans hok
    have hem := frontierMean_error_le M χ ω (g k) L (A q) l B η (hf _) hη.le hB
      (fun x hx => (by
        have h := hT x (by dsimp [L] at hx; linarith)
        simpa only [Real.dist_eq] using h.le))
    have hem' := hem.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hfk (A q)) (add_nonneg hB₀ (abs_nonneg l))))
    have hm' : |(∑' u : comingGeneration M (g k) ω, Real.exp (-M.birthTime ω u) *
        discountedCharacteristicMean M χ (g k + L - M.birthTime ω u)) - l * Y k| / Y k ≤ 2 * η := by
      apply (div_le_iff₀ (hY k)).mpr
      refine hem'.trans ?_
      calc
        _ = (η + ((B + |l|) * K) * Real.exp (-(A q))) * Y k := by dsimp [Y]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hY k).le
    rw [Real.dist_eq, sub_zero] at hrk hlk
    rw [Real.dist_eq]
    refine herr.trans_lt ?_
    change 1 / 2 < W k / Y k at hwk
    have hsmall : (|Real.exp (-g k) * nearDaughterCharacteristicError M χ (g k) L L ω /
          Y k| + |(∑' u : comingGeneration M (g k) ω, Real.exp (-M.birthTime ω u) *
          discountedCharacteristicMean M χ (g k + L - M.birthTime ω u)) - l * Y k| / Y k +
          |l * (1 - W k / Y k)|) / (W k / Y k) ≤ 8 * η := by
      apply (div_le_iff₀ (div_pos (hW k) (hY k))).mpr
      have hw8 := mul_le_mul_of_nonneg_left hwk.le
        (by positivity : 0 ≤ 8 * η)
      linarith
    have hfinal := add_le_add hP' hsmall
    exact hfinal.trans_lt (by dsimp [η] at *; linarith)
  change ∀ᶠ k : ℕ in atTop, dist (Z (g k) ω / Y k) l < ε
  rw [← map_add_atTop_eq_nat (2 * j q), eventually_map]
  have hg' (k : ℕ) : g (k + 2 * j q) = g k + L := by
    rw [hG]; dsimp [L, A]; push_cast; ring
  simpa only [hg', Y, W] using hlast

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
