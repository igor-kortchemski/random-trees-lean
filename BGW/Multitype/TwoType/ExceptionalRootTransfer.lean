/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferCountAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferRerootAux
import BGW.Multitype.TwoType.ExceptionalRootTransferRecordAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferForestAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferPathAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferConstructionAux
import BGW.Multitype.TwoType.ExceptionalRootTransferRecordReverseAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferReducedAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferRerootPathAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferRerootLawAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferCondLawAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferLimitAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferMassAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferClockAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferRatioAux
import BGW.Multitype.TwoType.ExceptionalRootTransferExcursionAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferJ1Aux
public import BGW.Multitype.TwoType.ExceptionalRootTransferCornerAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferCornerBoundAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferOrdinaryCornerAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferShiftedCornerAux
import BGW.Multitype.TwoType.ExceptionalRootTransferWhiteTailAux
import BGW.Multitype.TwoType.ExceptionalRootTransferLadderLawAux
import BGW.Multitype.TwoType.ExceptionalRootTransferGraftMixtureAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferDominantAux
import BGW.Multitype.TwoType.ExceptionalRootTransferLadderMGFAux
import BGW.Multitype.TwoType.ExceptionalRootTransferRecordRenewalAux
import BGW.Multitype.TwoType.ExceptionalRootTransferRecordChernoffAux
import BGW.Multitype.TwoType.ExceptionalRootTransferRecordDeviationAux

/-!
# Exceptional-root transfer through the dominant graft

The shifted black root decomposes into ordered white-child degrees and black grafts. Given the
root summary, the graft forest and its first white-first dominant graft have ordinary conditional
laws. In the bulk regime the limiting summary atoms have unit total mass, giving tightness of the
remainder. The dominant graft controls the residual path in the J1 metric, the white-child prefix
clock, and the maximum black right-corner count. First-white-corner rerooting relates the reduced
white subtree to an ordinary white-rooted count law through domination.
-/

@[expose] public section
