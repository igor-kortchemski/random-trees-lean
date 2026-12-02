/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.WithTop

/-!
# Continuity of compactly supported tests at the cemetery
-/

open Filter Set Topology

namespace BGW.Probability.JumpHold

private theorem continuous_recTopCoe_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : Continuous (fun z : WithTop ℝ => (z.recTopCoe 0 f : ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro z
  induction z with
  | top =>
    obtain ⟨b, hb⟩ := hfc.bddAbove
    apply (continuousAt_const : ContinuousAt (fun _ : WithTop ℝ => (0 : ℝ)) ⊤).congr
    filter_upwards [Ioi_mem_nhds (WithTop.coe_lt_top b)] with y hy
    induction y with
    | top => rfl
    | coe y =>
      have hnot : y ∉ tsupport f := fun hy' => (not_lt_of_ge (hb hy')) (WithTop.coe_lt_coe.mp hy)
      exact (image_eq_zero_of_notMem_tsupport hnot).symm
  | coe x =>
    have hn : ∀ᶠ y : WithTop ℝ in 𝓝 (x : WithTop ℝ), y < ⊤ :=
      Iio_mem_nhds (WithTop.coe_lt_top x)
    have hco : ContinuousAt (fun y : WithTop ℝ => y.untopD 0) (x : WithTop ℝ) :=
      (WithTop.continuousOn_untopD 0).continuousAt (hn.mono fun _ hy => ne_of_lt hy)
    apply (hf.continuousAt.comp hco).congr
    filter_upwards [Iio_mem_nhds (WithTop.coe_lt_top x)] with y hy
    obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (mem_Iio.mp hy))
    rfl

end BGW.Probability.JumpHold
