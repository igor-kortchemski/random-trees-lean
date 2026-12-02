/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxWeightShift

/-!
# The old-characteristic tail

Births contributing to the old tail at time `t + A` occurred by time `t`.
Once the envelope sums through the cut are controlled, the shifted weight
ratio gives an exponentially decreasing relative bound.
-/

@[expose] public section

noncomputable section

open BGW.LocallyFinite Filter MeasureTheory Set
open scoped Classical Topology

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

/-- The part of a characteristic supported on ages strictly above the cutoff. -/
def oldCharacteristic {Ω : Type*} (χ : AddressedReproduction.Characteristic Ω) (A : ℝ) :
    AddressedReproduction.Characteristic Ω :=
  fun ω u x => if A < x then χ ω u x else 0

variable {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)

/-- Every old contribution is bounded by the corresponding envelope term read by the cut. -/
theorem oldCharacteristicSum_le_past_envelope (χ : AddressedReproduction.Characteristic Ω)
    (V : Address → ℝ) (ω : Ω) (t A : ℝ) (hfin : M.totalBirths t ω ≠ ⊤)
    (hV : ∀ u, 0 ≤ V u) (hχV : ∀ u x, χ ω u x ≤ V u) :
    M.characteristicSum (oldCharacteristic χ A) (t + A) ω ≤ ∑' u : bornBy M t ω, V u := by
  let P := bornBy M t ω
  let f (u : Address) := if Present (M.tree ω) u then
    oldCharacteristic χ A ω u (t + A - M.birthTime ω u) else 0
  have hf : Summable f := summable_of_hasFiniteSupport
    ((finite_bornBy M t ω hfin).subset fun u hu => by
      change f u ≠ 0 at hu
      by_cases hp : Present (M.tree ω) u
      · by_cases hA : A < t + A - M.birthTime ω u
        · exact ⟨hp, by linarith⟩
        · exact (hu (by simp [f, hp, oldCharacteristic, hA])).elim
      · exact (hu (by simp [f, hp])).elim)
  have hP : Summable (P.indicator V) := summable_of_hasFiniteSupport
    ((finite_bornBy M t ω hfin).subset (support_indicator_subset ..))
  rw [M.characteristicSum_eq, tsum_subtype P V]
  change (∑' u, f u) ≤ _
  apply hf.tsum_le_tsum _ hP
  intro u
  by_cases hp : Present (M.tree ω) u
  · by_cases hA : A < t + A - M.birthTime ω u
    · have hu : u ∈ P := ⟨hp, by linarith⟩
      rw [indicator_of_mem hu]
      simpa [f, hp, oldCharacteristic, hA] using hχV u (t + A - M.birthTime ω u)
    · simpa [f, hp, oldCharacteristic, hA] using indicator_nonneg (fun _ _ => hV _) u
  · simpa [f, hp] using indicator_nonneg (fun _ _ => hV _) u

/-- A bound for the discounted cumulative envelope and the shifted weight ratio give the
relative old-characteristic bound on the shifted grid. -/
theorem eventually_oldCharacteristic_div_le (χ : AddressedReproduction.Characteristic Ω)
    (V : Address → ℝ) (ω : Ω) (grid : ℕ → ℝ) (hgrid : ∀ k, 0 ≤ grid k)
    (A : ℝ) (hA : 0 ≤ A) (C : ℝ) (hC : 0 ≤ C)
    (hV : ∀ u, 0 ≤ V u) (hχV : ∀ u x, χ ω u x ≤ V u)
    (hfin : ∀ t, M.totalBirths t ω ≠ ⊤) (hsurv : ω ∈ M.survival)
    (hcum : ∀ᶠ k : ℕ in atTop,
      Real.exp (-grid k) * (∑' u : bornBy M (grid k) ω, V u) ≤
        C * comingGenerationWeight M (grid k) ω)
    (hshift : Tendsto (fun k : ℕ => comingGenerationWeight M (grid k + A) ω /
      comingGenerationWeight M (grid k) ω) atTop (𝓝 1)) :
    ∀ᶠ k : ℕ in atTop,
      Real.exp (-(grid k + A)) * M.characteristicSum (oldCharacteristic χ A) (grid k + A) ω /
          comingGenerationWeight M (grid k + A) ω ≤
        2 * C * Real.exp (-A) := by
  have hhalf := hshift.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hcum, hhalf] with k hk hratio
  let t := grid k
  let Y := comingGenerationWeight M t ω
  let W := comingGenerationWeight M (t + A) ω
  have hY : 0 < Y := comingGenerationWeight_pos M t ω (hgrid k) hsurv (hfin t)
  have hW : 0 < W := comingGenerationWeight_pos M (t + A) ω
    (add_nonneg (hgrid k) hA) hsurv (hfin _)
  change 1 / 2 < W / Y at hratio
  have hle : Y ≤ 2 * W := by linarith [(lt_div_iff₀ hY).mp hratio]
  apply (div_le_iff₀ hW).mpr
  have h := oldCharacteristicSum_le_past_envelope M χ V ω t A (hfin t) hV hχV
  calc
    _ ≤ Real.exp (-(t + A)) * (∑' u : bornBy M t ω, V u) :=
      mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = Real.exp (-A) * (Real.exp (-t) * (∑' u : bornBy M t ω, V u)) := by
      rw [neg_add, Real.exp_add]
      ring
    _ ≤ Real.exp (-A) * (C * Y) := mul_le_mul_of_nonneg_left hk (Real.exp_nonneg _)
    _ ≤ Real.exp (-A) * (C * (2 * W)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hC) (Real.exp_nonneg _)
    _ = _ := by ring

/-- The envelope average and birth-count bound control the old characteristic on each
shifted grid with a single constant for all cutoff ages. -/
theorem ae_oldCharacteristic_le_of_markAverage
    (χ : AddressedReproduction.Characteristic Ω) (V : (ℝ → ℝ) → ℝ)
    (hV : ∀ f, 0 ≤ V f) (hVb : ∀ᵐ ω ∂M.law, ∀ u t, χ ω u t ≤ V (χ ω u))
    (K : ℝ) (hK : 0 ≤ K) (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d)
    (hfin : ∀ᵐ ω ∂M.law, ∀ t, M.totalBirths t ω ≠ ⊤)
    (hcount : ∀ᵐ ω ∂M.law, ω ∈ M.survival → ∀ᶠ t : ℝ in atTop,
      Real.exp (-t) * (bornBy M t ω).ncard ≤ K * comingGenerationWeight M t ω)
    (havg : ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun t : ℝ => (∑' u : bornBy M t ω, V (χ ω u)) / (bornBy M t ω).ncard)
        atTop (𝓝 (∫ ω, V (χ ω []) ∂M.law)))
    (hshift : ∀ A : ℝ, 0 ≤ A → ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun k : ℕ => comingGenerationWeight M (a + (k : ℝ) * d + A) ω /
        comingGenerationWeight M (a + (k : ℝ) * d) ω) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᵐ ω ∂M.law, ω ∈ M.survival →
        ∀ᶠ k : ℕ in atTop, let t := a + (k : ℝ) * d + A
          Real.exp (-t) * M.characteristicSum (oldCharacteristic χ A) t ω /
            comingGenerationWeight M t ω ≤ C * Real.exp (-A) := by
  let m := ∫ ω, V (χ ω []) ∂M.law
  have hm₀ : 0 ≤ m := integral_nonneg fun _ => hV _
  refine ⟨2 * ((m + 1) * K), by positivity, fun A hA => ?_⟩
  let grid (k : ℕ) := a + (k : ℝ) * d
  have hgrid (k : ℕ) : 0 ≤ grid k := by dsimp [grid]; positivity
  have ht' : Tendsto (fun k : ℕ => (k : ℝ) * d) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos hd).2 tendsto_natCast_atTop_atTop
  have ht : Tendsto grid atTop atTop := by
    refine tendsto_atTop.2 fun r => ((tendsto_atTop.1 ht') (r - a)).mono ?_
    intro k hk
    dsimp [grid]
    linarith
  filter_upwards [havg, hcount, hshift A hA, hfin, hVb] with ω havgω hcountω hshiftω hfinω hVω hsurv
  refine eventually_oldCharacteristic_div_le M χ (fun u => V (χ ω u)) ω grid hgrid A hA
    ((m + 1) * K) (by positivity) (fun _ => hV _) hVω hfinω hsurv ?_ (hshiftω hsurv)
  have hlim := (havgω hsurv).eventually (Iio_mem_nhds (lt_add_of_pos_right m zero_lt_one))
  filter_upwards [ht.eventually hlim, ht.eventually (hcountω hsurv)] with k hk hw
  let T : ℝ := (bornBy M (grid k) ω).ncard
  have hT : 0 < T := by
    have hp : ([] : Address) ∈ bornBy M (grid k) ω :=
      ⟨by simp, by simpa [M.birthTime_eq] using hgrid k⟩
    dsimp [T]
    exact_mod_cast (Set.ncard_pos (finite_bornBy M _ ω (hfinω _))).mpr ⟨_, hp⟩
  change (∑' u : bornBy M (grid k) ω, V (χ ω u)) / T < m + 1 at hk
  calc
    _ ≤ Real.exp (-grid k) * ((m + 1) * T) :=
      mul_le_mul_of_nonneg_left ((div_lt_iff₀ hT).mp hk).le (Real.exp_nonneg _)
    _ = (m + 1) * (Real.exp (-grid k) * T) := by ring
    _ ≤ (m + 1) * (K * comingGenerationWeight M (grid k) ω) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
