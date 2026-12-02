/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Private measure-composition helpers for competing clocks

This module contains generic fiberwise composition and projective-limit arguments. It has no
clock-specific definitions or assumptions.
-/

@[expose] public section

noncomputable section

namespace BGW.Probability.CompetingClocksAux

open MeasureTheory ProbabilityTheory Preorder

private def snocIic {X : Type*} (n : ℕ)
    (p : (Π _i : Finset.Iic n, X) × X) : Π _i : Finset.Iic (n + 1), X :=
  fun i => if hi : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr hi⟩ else p.2

private theorem measurable_snocIic {X : Type*} [MeasurableSpace X] (n : ℕ) :
    Measurable (snocIic (X := X) n) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i.1 ≤ n
  · simp only [snocIic, hi, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [snocIic, hi, ↓reduceDIte]
    exact measurable_snd

private theorem snocIic_frestrictLe {X : Type*} (n : ℕ) (x : ℕ → X) :
    snocIic n (frestrictLe n x, x (n + 1)) = frestrictLe (n + 1) x := by
  funext i
  by_cases hi : (i : ℕ) ≤ n
  · simp [snocIic, hi, frestrictLe_apply]
  · have hi' : (i : ℕ) = n + 1 := by
      have := Finset.mem_Iic.mp i.property
      omega
    simp [snocIic, hi', frestrictLe_apply]

/-- A function selected by a finite measurable index is measurable when every branch is. -/
private theorem measurable_of_finite_cases {I H X : Type*} [Fintype I]
    [MeasurableSpace I] [DiscreteMeasurableSpace I] [MeasurableSpace H] [MeasurableSpace X]
    (f : H → I) (hf : Measurable f) (F : I → H → X) (hF : ∀ i, Measurable (F i)) :
    Measurable (fun h => F (f h) h) := by
  intro s hs
  have hpre : (fun h => F (f h) h) ⁻¹' s =
      ⋃ i, (f ⁻¹' {i} ∩ F i ⁻¹' s) := by
    ext h
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun i => (hf (measurableSet_singleton i)).inter (hF i hs)

/-- Map a composition-product through a fiberwise deterministic transition. The hypothesis says
that, in each fiber, the joint next-history/residual law disintegrates with respect to the new
history. -/
private theorem map_compProd_of_fiber_law
    {H H' R R' : Type*} [MeasurableSpace H] [MeasurableSpace H']
    [MeasurableSpace R] [MeasurableSpace R']
    (ν : Measure H) [SFinite ν] (κ : Kernel H R) [IsSFiniteKernel κ]
    (q : Kernel H H') [IsSFiniteKernel q] (κ' : Kernel H' R') [IsSFiniteKernel κ']
    (F : H → R → H') (G : H → R → R')
    (hq : ∀ h, q h = (κ h).map (F h))
    (hFG : ∀ s, MeasurableSet s → ∀ᵐ h ∂ν,
      (κ h).map (fun r => (F h r, G h r)) s = (q h ⊗ₘ κ') s)
    (hF : Measurable (fun z : H × R => F z.1 z.2))
    (hG : Measurable (fun z : H × R => G z.1 z.2)) :
    (ν ⊗ₘ κ).map (fun z => (F z.1 z.2, G z.1 z.2)) =
      (((ν ⊗ₘ q).map Prod.snd) ⊗ₘ κ') := by
  let T : H × R → H' × R' := fun z => (F z.1 z.2, G z.1 z.2)
  have hT : Measurable T := hF.prodMk hG
  ext s hs
  rw [Measure.map_apply hT hs, Measure.compProd_apply (hT hs)]
  have hfiber : ∀ᵐ h ∂ν, κ h (Prod.mk h ⁻¹' (T ⁻¹' s)) = (q h ⊗ₘ κ') s := by
    filter_upwards [hFG s hs] with h hh
    calc
      κ h (Prod.mk h ⁻¹' (T ⁻¹' s)) = (κ h).map (fun r => T (h, r)) s :=
        (Measure.map_apply (hT.comp measurable_prodMk_left) hs).symm
      _ = _ := hh
  rw [lintegral_congr_ae hfiber]
  rw [Measure.compProd_apply hs]
  have hm : Measurable (fun a : H' => κ' a (Prod.mk a ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left hs
  have hsnd : Measurable (Prod.snd : H × H' → H') := measurable_snd
  have hm' : Measurable (fun z : H × H' => κ' z.2 (Prod.mk z.2 ⁻¹' s)) :=
    (Kernel.measurable_kernel_prodMk_left hs).comp measurable_snd
  rw [lintegral_map hm hsnd, Measure.lintegral_compProd hm']
  apply lintegral_congr
  intro h
  rw [hq h, Measure.compProd_apply hs]


/-- Reindex the base of a composition-product and the pair-valued measure together. -/
private theorem map_compProd_base {H H' R : Type*} [MeasurableSpace H] [MeasurableSpace H']
    [MeasurableSpace R] (μ : Measure H) [SFinite μ]
    (κ : Kernel H' R) [IsSFiniteKernel κ] (f : H → H') (hf : Measurable f) :
    (μ ⊗ₘ κ.comap f hf).map (Prod.map f id) = (μ.map f) ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (hf.prodMap measurable_id) hs,
    Measure.compProd_apply ((hf.prodMap measurable_id) hs), Measure.compProd_apply hs]
  rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  apply lintegral_congr
  intro h
  rfl

/-- Map a composition-product whose new first coordinate is a deterministic reindexing of the old
base, and whose second coordinate has a prescribed kernel law in each fiber. -/
private theorem map_compProd_with_base {H I R X : Type*} [MeasurableSpace H] [MeasurableSpace I]
    [MeasurableSpace R] [MeasurableSpace X]
    (ν : Measure H) [SFinite ν] (κ : Kernel H R) [IsSFiniteKernel κ]
    (Q : Kernel I X) [IsSFiniteKernel Q] (f : H → I) (g : H → R → X)
    (hf : Measurable f) (hg : Measurable (fun z : H × R => g z.1 z.2))
    (hFG : ∀ s, MeasurableSet s → ∀ᵐ h ∂ν,
      (κ h).map (fun r => (f h, g h r)) s = Q (f h) (Prod.mk (f h) ⁻¹' s)) :
    (ν ⊗ₘ κ).map (fun z => (f z.1, g z.1 z.2)) = (ν.map f) ⊗ₘ Q := by
  let T : H × R → I × X := fun z => (f z.1, g z.1 z.2)
  have hT : Measurable T := hf.comp measurable_fst |>.prodMk hg
  ext s hs
  rw [Measure.map_apply hT hs, Measure.compProd_apply (hT hs), Measure.compProd_apply hs]
  rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  apply lintegral_congr_ae
  filter_upwards [hFG s hs] with h hh
  calc
    κ h (Prod.mk h ⁻¹' (T ⁻¹' s)) = (κ h).map (fun r => T (h, r)) s :=
      (Measure.map_apply (hT.comp measurable_prodMk_left) hs).symm
    _ = _ := hh

open Preorder in
/-- A measurable source-built sequence that starts at `x₀` almost surely has the canonical
trajectory law if its finite-history and next-point pair has the canonical composition-product law
at every time. -/
theorem map_eq_trajMeasure_of_pair_law
    {Ξ X : Type*} [MeasurableSpace Ξ] [MeasurableSpace X]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (Y : Ξ → ℕ → X) (hY : Measurable Y)
    (x₀ : X) (hzero : ∀ᵐ ξ ∂μ, Y ξ 0 = x₀)
    (κ : (n : ℕ) → Kernel (Π _i : Finset.Iic n, X) X)
    [∀ n, IsMarkovKernel (κ n)]
    (hpair : ∀ n, μ.map (fun ξ => (frestrictLe n (Y ξ), Y ξ (n + 1))) =
      (μ.map (fun ξ => frestrictLe n (Y ξ))) ⊗ₘ κ n) :
    μ.map Y = Kernel.trajMeasure (X := fun _ : ℕ => X) (Measure.dirac x₀) κ := by
  let Q := Kernel.trajMeasure (X := fun _ : ℕ => X) (Measure.dirac x₀) κ
  have hsource_zero : μ.map (frestrictLe 0 ∘ Y) =
      Measure.dirac (fun _ : Finset.Iic 0 => x₀) := by
    have hconst : (frestrictLe 0 ∘ Y) =ᵐ[μ]
        fun _ => (fun _ : Finset.Iic 0 => x₀) := by
      filter_upwards [hzero] with ξ hξ
      funext i
      have hi : (i : ℕ) = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.property)
      simpa [frestrictLe_apply, hi] using hξ
    rw [Measure.map_congr hconst, Measure.map_const, measure_univ, one_smul]
  have hrate_zero : Q.map (frestrictLe 0) = Measure.dirac (fun _ : Finset.Iic 0 => x₀) := by
    simp only [Q]
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self]
    rw [Measure.map_dirac' (MeasurableEquiv.piUnique _).symm.measurable,
      Measure.id_comp]
    congr 1
  have hmarg : ∀ n, (μ.map Y).map (frestrictLe n) = Q.map (frestrictLe n) := by
    intro n
    induction n with
    | zero =>
        rw [Measure.map_map (measurable_frestrictLe 0) hY, hsource_zero, hrate_zero]
    | succ n ih =>
        have hB : Measurable (fun ξ => frestrictLe n (Y ξ)) :=
          (measurable_frestrictLe n).comp hY
        have hp : Measurable (fun ξ => (frestrictLe n (Y ξ), Y ξ (n + 1))) :=
          hB.prodMk (Measurable.eval hY)
        have h1 : frestrictLe (n + 1) ∘ Y =
            snocIic n ∘ fun ξ => (frestrictLe n (Y ξ), Y ξ (n + 1)) := by
          funext ξ
          exact (snocIic_frestrictLe n (Y ξ)).symm
        have h2 : (frestrictLe (n + 1) : (ℕ → X) → _) =
            snocIic n ∘ fun x => (frestrictLe n x, x (n + 1)) := by
          funext x
          exact (snocIic_frestrictLe n x).symm
        have hmn : μ.map (fun ξ => frestrictLe n (Y ξ)) = Q.map (frestrictLe n) := by
          calc
            _ = (μ.map Y).map (frestrictLe n) :=
              (Measure.map_map (measurable_frestrictLe n) hY).symm
            _ = _ := ih
        rw [Measure.map_map (measurable_frestrictLe _) hY, h1, h2,
          ← Measure.map_map (measurable_snocIic n) hp,
          ← Measure.map_map (measurable_snocIic n) (by fun_prop), hpair n, hmn]
        apply congrArg (Measure.map (snocIic n))
        simpa only [Q] using
          (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
            (X := fun _ : ℕ => X) (μ₀ := Measure.dirac x₀) (κ := κ) (a := n))
  have hproj : IsProjectiveMeasureFamily (fun I : Finset ℕ => Q.map I.restrict) := by
    intro I J hJI
    rw [Measure.map_map (Finset.measurable_restrict₂ hJI) (Finset.measurable_restrict I),
      Finset.restrict₂_comp_restrict]
  have hQl : IsProjectiveLimit Q (fun I : Finset ℕ => Q.map I.restrict) := by
    intro I
    rfl
  have hPl : IsProjectiveLimit (μ.map Y) (fun I : Finset ℕ => Q.map I.restrict) := by
    rw [isProjectiveLimit_nat_iff hproj]
    intro n
    change (μ.map Y).map (frestrictLe n) = Q.map (frestrictLe n)
    exact hmarg n
  exact hPl.unique hQl

end BGW.Probability.CompetingClocksAux
