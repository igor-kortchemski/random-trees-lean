/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxCharacteristicEnvelope
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxFrontier

/-!
# Real-time squeeze for Nerman's ratio

The lower characteristic at the left grid point and the upper characteristic at the
right grid point bound the population at every intermediate time.
-/

noncomputable section

open BGW.LocallyFinite Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

variable {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)

private theorem characteristicSum_le_of_pointwise
    (χ ξ : AddressedReproduction.Characteristic Ω) (ω : Ω) (s t : ℝ)
    (hχ : ∀ u x, x < 0 → χ ω u x = 0) (hξ : ∀ u x, x < 0 → ξ ω u x = 0)
    (hs : M.totalBirths s ω ≠ ⊤) (ht : M.totalBirths t ω ≠ ⊤)
    (h : ∀ u, χ ω u (s - M.birthTime ω u) ≤ ξ ω u (t - M.birthTime ω u)) :
    M.characteristicSum χ s ω ≤ M.characteristicSum ξ t ω := by
  let F (η : AddressedReproduction.Characteristic Ω) (r : ℝ) (u : Address) :=
    if Present (M.tree ω) u then η ω u (r - M.birthTime ω u) else 0
  have hf (η : AddressedReproduction.Characteristic Ω) (r : ℝ)
      (hz : ∀ u x, x < 0 → η ω u x = 0) (hr : M.totalBirths r ω ≠ ⊤) :
      Summable (F η r) := by
    apply summable_of_hasFiniteSupport
    apply (finite_characteristic_support M η r ω hz hr).subset
    intro u hu
    by_cases hp : Present (M.tree ω) u
    · exact ⟨hp, by simpa [Function.mem_support, F, hp] using hu⟩
    · simp [Function.mem_support, F, hp] at hu
  rw [M.characteristicSum_eq, M.characteristicSum_eq]
  exact (hf χ s hχ hs).tsum_le_tsum (fun u => by
    by_cases hp : Present (M.tree ω) u <;> simp [hp, h]) (hf ξ t hξ ht)

private theorem cross_mul_inv_cancel (z a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    z * a * b * a⁻¹ * b⁻¹ = z := by
  calc
    _ = z * (a * a⁻¹) * (b * b⁻¹) := by ring
    _ = _ := by simp [ha, hb]

private theorem grid_cross_limits (Z₁ Z₂ Y : ℝ → ℝ) (d l₁ l₂ : ℝ)
    (hY : ∀ k : ℕ, 0 < Y ((k : ℝ) * d)) (hl₂ : 0 < l₂)
    (h₁ : Tendsto (fun k : ℕ => Real.exp (-((k : ℝ) * d)) *
      Z₁ ((k : ℝ) * d) / Y ((k : ℝ) * d)) atTop (𝓝 l₁))
    (h₂ : Tendsto (fun k : ℕ => Real.exp (-((k : ℝ) * d)) *
      Z₂ ((k : ℝ) * d) / Y ((k : ℝ) * d)) atTop (𝓝 l₂))
    (hshift : Tendsto (fun k : ℕ => Y (((k + 1 : ℕ) : ℝ) * d) /
      Y ((k : ℝ) * d)) atTop (𝓝 1)) :
    (∀ᶠ k : ℕ in atTop, 0 < Z₂ ((k : ℝ) * d)) ∧
    Tendsto (fun k : ℕ => Z₁ ((k : ℝ) * d) / Z₂ (((k + 1 : ℕ) : ℝ) * d))
      atTop (𝓝 (Real.exp (-d) * (l₁ / l₂))) ∧
    Tendsto (fun k : ℕ => Z₁ (((k + 1 : ℕ) : ℝ) * d) / Z₂ ((k : ℝ) * d))
      atTop (𝓝 (Real.exp d * (l₁ / l₂))) := by
  let g (k : ℕ) := (k : ℝ) * d
  let N (Z : ℝ → ℝ) (k : ℕ) := Real.exp (-g k) * Z (g k) / Y (g k)
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < Z₂ (g k) := by
    filter_upwards [h₂.eventually (Ioi_mem_nhds hl₂)] with k hk
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right (hY k)).mp hk) (Real.exp_nonneg _)
  have hstep (k : ℕ) : g (k + 1) = g k + d := by dsimp [g]; push_cast; ring
  have h₂' := h₂.comp (tendsto_add_atTop_nat 1)
  have h₁' := h₁.comp (tendsto_add_atTop_nat 1)
  have hlower : Tendsto (fun k : ℕ => Real.exp (-d) *
      (N Z₁ k / (N Z₂ (k + 1) * (Y (g (k + 1)) / Y (g k)))))
      atTop (𝓝 (Real.exp (-d) * (l₁ / l₂))) := by
    simpa only [mul_one, Function.comp_apply, Pi.div_apply, N, g] using tendsto_const_nhds.mul
      (h₁.div (h₂'.mul hshift) (mul_ne_zero hl₂.ne' one_ne_zero))
  have hupper : Tendsto (fun k : ℕ => Real.exp d *
      (N Z₁ (k + 1) / N Z₂ k * (Y (g (k + 1)) / Y (g k))))
      atTop (𝓝 (Real.exp d * (l₁ / l₂))) := by
    simpa only [mul_one, Function.comp_apply, Pi.div_apply, N, g] using
      tendsto_const_nhds.mul ((h₁'.div h₂ hl₂.ne').mul hshift)
  refine ⟨hpos, hlower.congr' ?_, hupper.congr' ?_⟩
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually hpos] with k hk
    change Real.exp (-d) * (N Z₁ k / (N Z₂ (k + 1) * (Y (g (k + 1)) / Y (g k)))) =
      Z₁ (g k) / Z₂ (g (k + 1))
    have he : Real.exp (-d) * Real.exp (-g k) = Real.exp (-g (k + 1)) := by
      rw [← Real.exp_add, hstep]; congr 1; ring
    dsimp [N]
    field_simp [(hY k).ne', (hY (k + 1)).ne', hk.ne', Real.exp_ne_zero]
    rw [← he]
    field_simp [(hY k).ne', (hY (k + 1)).ne', (hY (1 + k)).ne']
    ring_nf
    exact cross_mul_inv_cancel _ _ _ (hY k).ne' (hY (1 + k)).ne'
  · filter_upwards [hpos] with k hk
    change Real.exp d * (N Z₁ (k + 1) / N Z₂ k * (Y (g (k + 1)) / Y (g k))) =
      Z₁ (g (k + 1)) / Z₂ (g k)
    have he : Real.exp d * Real.exp (-g (k + 1)) = Real.exp (-g k) := by
      rw [← Real.exp_add, hstep]; congr 1; ring
    dsimp [N]
    field_simp [(hY k).ne', (hY (k + 1)).ne', hk.ne', Real.exp_ne_zero]
    rw [← he]
    field_simp [(hY k).ne', (hY (k + 1)).ne', (hY (1 + k)).ne']
    ring_nf
    exact cross_mul_inv_cancel _ _ _ (hY (1 + k)).ne' (hY k).ne'

private theorem tendsto_floor_div {d : ℝ} (hd : 0 < d) :
    Tendsto (fun t : ℝ => ⌊t / d⌋₊) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop ((n : ℝ) * d)] with t ht
  have ht₀ : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg n) hd.le).trans ht
  exact (Nat.le_floor_iff (div_nonneg ht₀ hd.le)).mpr ((le_div_iff₀ hd).mpr ht)

/-- Adjacent-grid weight ratios and limits for measurable path transforms imply the
unscaled characteristic ratio in real time. -/
public theorem ae_realTime_ratio_of_grids [IsProbabilityMeasure M.law]
    (φ ψ : AddressedReproduction.Characteristic Ω)
    (hφ : M.RegularCharacteristic φ) (hψ : M.RegularCharacteristic ψ)
    (hI : 0 < M.discountedExpectation ψ)
    (hfin : ∀ᵐ ω ∂M.law, ∀ t, M.totalBirths t ω ≠ ⊤)
    (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c)
    (hgrid : ∀ χ : AddressedReproduction.Characteristic Ω, (χ = φ ∨ χ = ψ) →
      ∀ H : (ℝ → ℝ) → ℝ → ℝ, Measurable H →
        M.RegularCharacteristic (fun ω u => H (χ ω u)) →
        ∀ n : ℕ, ∀ᵐ ω ∂M.law, ω ∈ M.survival →
          Tendsto (fun k : ℕ => Real.exp (-((k : ℝ) * d n)) *
            M.characteristicSum (fun ξ u => H (χ ξ u)) ((k : ℝ) * d n) ω /
              comingGenerationWeight M ((k : ℝ) * d n) ω) atTop
            (𝓝 (c * M.discountedExpectation (fun ω u => H (χ ω u)))))
    (hshift : ∀ n : ℕ, ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun k : ℕ => comingGenerationWeight M (((k + 1 : ℕ) : ℝ) * d n) ω /
        comingGenerationWeight M ((k : ℝ) * d n) ω) atTop (𝓝 1)) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun t : ℝ => M.characteristicSum φ t ω / M.characteristicSum ψ t ω)
        atTop (𝓝 (M.discountedExpectation φ / M.discountedExpectation ψ)) := by
  obtain ⟨F, hFm, hFr, hFl, hFb⟩ := exists_characteristic_time_envelopes M φ hφ d hd hd₀
  obtain ⟨G, hGm, hGr, hGl, hGb⟩ := exists_characteristic_time_envelopes M ψ hψ d hd hd₀
  let Φ (b : Bool) (n : ℕ) : AddressedReproduction.Characteristic Ω := fun ω u =>
    F b n (φ ω u)
  let Ψ (b : Bool) (n : ℕ) : AddressedReproduction.Characteristic Ω := fun ω u =>
    G b n (ψ ω u)
  let I := M.discountedExpectation φ / M.discountedExpectation ψ
  have hgridΦ := ae_all_iff.2 fun n => ae_all_iff.2 fun b =>
    hgrid φ (Or.inl rfl) (F b n) (hFm b n) (hFr b n) n
  have hgridΨ := ae_all_iff.2 fun n => ae_all_iff.2 fun b =>
    hgrid ψ (Or.inr rfl) (G b n) (hGm b n) (hGr b n) n
  have hregφ := (regularCharacteristic_iff M φ).mp hφ
  have hregψ := (regularCharacteristic_iff M ψ).mp hψ
  have hψpos (b : Bool) : ∀ᶠ n : ℕ in atTop, 0 < M.discountedExpectation (Ψ b n) :=
    (hGl b).eventually (Ioi_mem_nhds hI)
  have hlo : Tendsto (fun n => Real.exp (-d n) *
      (M.discountedExpectation (Φ false n) / M.discountedExpectation (Ψ true n)))
      atTop (𝓝 I) := by
    simpa only [I, neg_zero, Real.exp_zero, one_mul, Function.comp_apply, Pi.div_apply, Φ, Ψ] using
      (Real.continuous_exp.continuousAt.tendsto.comp hd₀.neg).mul
        ((hFl false).div (hGl true) hI.ne')
  have hhi : Tendsto (fun n => Real.exp (d n) *
      (M.discountedExpectation (Φ true n) / M.discountedExpectation (Ψ false n)))
      atTop (𝓝 I) := by
    simpa only [I, Real.exp_zero, one_mul, Function.comp_apply, Pi.div_apply, Φ, Ψ] using
      (Real.continuous_exp.continuousAt.tendsto.comp hd₀).mul
        ((hFl true).div (hGl false) hI.ne')
  filter_upwards [hfin, hgridΦ, hgridΨ, hFb, hGb, ae_all_iff.2 hshift]
    with ω hf hφω hψω hFω hGω hshiftω hsurv
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨n, ⟨⟨⟨hn₀, hn₁⟩, hnl⟩, hnu⟩⟩ :=
    (((hψpos false).and (hψpos true)).and
      (hlo.eventually (Ioi_mem_nhds (sub_lt_self I hε)))).and
      (hhi.eventually (Iio_mem_nhds (lt_add_of_pos_right I hε))) |>.exists
  let δ := d n
  let g (k : ℕ) := (k : ℝ) * δ
  let Y (t : ℝ) := comingGenerationWeight M t ω
  let Z (χ : AddressedReproduction.Characteristic Ω) (t : ℝ) :=
    M.characteristicSum χ t ω
  have hy (k : ℕ) : 0 < Y (g k) :=
    comingGenerationWeight_pos M _ ω (mul_nonneg (Nat.cast_nonneg _) (hd n).le) hsurv (hf _)
  have hcancel (b e : Bool) (he : 0 < M.discountedExpectation (Ψ e n)) :
      (c * M.discountedExpectation (Φ b n)) / (c * M.discountedExpectation (Ψ e n)) =
        M.discountedExpectation (Φ b n) / M.discountedExpectation (Ψ e n) := by
    field_simp [hc.ne', he.ne']
  obtain ⟨hupperpos, hlower, _⟩ := grid_cross_limits (Z (Φ false n)) (Z (Ψ true n)) Y δ
    _ _ hy (mul_pos hc hn₁) (hφω n false hsurv) (hψω n true hsurv) (hshiftω n hsurv)
  obtain ⟨hlowerpos, _, hupper⟩ := grid_cross_limits (Z (Φ true n)) (Z (Ψ false n)) Y δ
    _ _ hy (mul_pos hc hn₀) (hφω n true hsurv) (hψω n false hsurv) (hshiftω n hsurv)
  rw [hcancel false true hn₁] at hlower
  rw [hcancel true false hn₀] at hupper
  have he (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ) (t : ℝ) :
      0 ≤ Z χ t := by
    dsimp [Z]
    rw [M.characteristicSum_eq]
    exact tsum_nonneg fun u => by
      split_ifs <;> first | exact ((regularCharacteristic_iff M χ).mp hχ).1 ω u _ | exact le_rfl
  let k (t : ℝ) := ⌊t / δ⌋₊
  have hk := tendsto_floor_div (hd n)
  filter_upwards [eventually_ge_atTop 0, hk.eventually hlowerpos,
    hk.eventually ((tendsto_add_atTop_nat 1).eventually hupperpos),
    hk.eventually (hlower.eventually (Ioi_mem_nhds hnl)),
    hk.eventually (hupper.eventually (Iio_mem_nhds hnu))] with t ht hp hq hlow hhigh
  have hleft : g (k t) ≤ t :=
    (le_div_iff₀ (hd n)).mp (Nat.floor_le (div_nonneg ht (hd n).le))
  have hright : t ≤ g (k t + 1) := by
    have := (div_lt_iff₀ (hd n)).mp (Nat.lt_floor_add_one (t / δ))
    simpa only [g, Nat.cast_add, Nat.cast_one] using this.le
  have hstep : g (k t + 1) = g (k t) + δ := by dsimp [g]; push_cast; ring
  have hφl : Z (Φ false n) (g (k t)) ≤ Z φ t :=
    characteristicSum_le_of_pointwise M _ _ ω _ _
      (((regularCharacteristic_iff M _).mp (hFr false n)).2.1 ω) (hregφ.2.1 ω)
      (hf _) (hf _) (fun u => (hFω n u _ _ (abs_le.mpr ⟨by linarith, by linarith⟩)).1)
  have hφu : Z φ t ≤ Z (Φ true n) (g (k t + 1)) :=
    characteristicSum_le_of_pointwise M _ _ ω _ _ (hregφ.2.1 ω)
      (((regularCharacteristic_iff M _).mp (hFr true n)).2.1 ω) (hf _) (hf _)
      (fun u => (hFω n u _ _ (abs_le.mpr ⟨by linarith, by linarith⟩)).2 (by linarith))
  have hψl : Z (Ψ false n) (g (k t)) ≤ Z ψ t :=
    characteristicSum_le_of_pointwise M _ _ ω _ _
      (((regularCharacteristic_iff M _).mp (hGr false n)).2.1 ω) (hregψ.2.1 ω)
      (hf _) (hf _) (fun u => (hGω n u _ _ (abs_le.mpr ⟨by linarith, by linarith⟩)).1)
  have hψu : Z ψ t ≤ Z (Ψ true n) (g (k t + 1)) :=
    characteristicSum_le_of_pointwise M _ _ ω _ _ (hregψ.2.1 ω)
      (((regularCharacteristic_iff M _).mp (hGr true n)).2.1 ω) (hf _) (hf _)
      (fun u => (hGω n u _ _ (abs_le.mpr ⟨by linarith, by linarith⟩)).2 (by linarith))
  have hP : 0 < Z ψ t := hp.trans_le hψl
  have hlo' : Z (Φ false n) (g (k t)) / Z (Ψ true n) (g (k t + 1)) ≤ Z φ t / Z ψ t :=
    (div_le_div_of_nonneg_left (he _ (hFr false n) _) hP hψu).trans
      (div_le_div_of_nonneg_right hφl hP.le)
  have hhi' : Z φ t / Z ψ t ≤ Z (Φ true n) (g (k t + 1)) / Z (Ψ false n) (g (k t)) :=
    (div_le_div_of_nonneg_right hφu hP.le).trans
      (div_le_div_of_nonneg_left (he _ (hFr true n) _) hp hψl)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hlow.trans_le hlo'], by linarith [hhi'.trans_lt hhigh]⟩

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
