/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.CodedTreeCuts

/-!
# Local slabs for the coherent Brownian cut rain
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace BGW.Fragmentation

open BGW.Probability

/-- A stick index, a unit time-slab index and a unit offset-slab index. -/
abbrev RainSlab := ℕ × ℕ × ℕ

/-- A finite point configuration on one local time-offset slab; repetitions are retained. -/
abbrev FiniteSlab := Σ n : ℕ, Fin n → (ℝ≥0 × ℝ)

/-- Unit intensity on the local slab `(0,1] × (0,1)`. Source: [KortchemskiThevenin2023] lines 356
and 363. -/
noncomputable def slabIntensity : Measure (ℝ≥0 × ℝ) :=
  (lebNN.restrict (Ioc 0 1)).prod (volume.restrict (Ioo 0 1))

end BGW.Fragmentation
