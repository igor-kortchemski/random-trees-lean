/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.CompetingClocksAuxCore
public import BGW.Probability.CompetingClocksAuxLawImpl
public import BGW.Probability.CompetingClocksAuxPrefix
public import BGW.Probability.CompetingClocksAuxWhole

/-!
# Competing exponential clocks

This module exports the competing-clock specification, deterministic residual trajectories,
rate-weighted exit kernels, finite-prefix residual disintegration, and whole-process coupling.
The implementation is split into private auxiliary modules to keep each source file small.
-/
