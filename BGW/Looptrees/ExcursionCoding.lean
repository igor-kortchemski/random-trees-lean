/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.ExcursionCodingAux
public import BGW.Looptrees.ExcursionAncestry
public import BGW.Looptrees.CircleMetric

/-!
# Excursion coding

Unconditional sums of ancestral coordinates, the loop-sum pseudodistance, and coordinate
regularity and exhaustion for deterministic loop excursions.
-/

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped Classical
open BGW.Skorokhod

namespace BGW.Looptrees

/-! ## S. Unconditional sums -/

/-- Finite sums of raw ancestral coordinates obey both endpoint bounds
([CurienKortchemski2014] l. 400–405). -/
theorem sum_excursionAncestorCoord_le (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (t : unitInterval) (F : Finset unitInterval) (hF : ∀ r ∈ F, excursionAncestor f r t) :
    (∑ r ∈ F, excursionAncestorCoord f r t) ≤ f t ∧
    ((∀ r ∈ F, r < t) → (∑ r ∈ F, excursionAncestorCoord f r t) ≤ Function.leftLim f t) := by
  exact sum_excursionAncestorCoord_le_aux f hf F t hF

/-- Summability of all total coordinates, over the full uncountable index
([CurienKortchemski2014] l. 400–405). -/
theorem summable_excursionTotalCoord (f : D 1 ℝ) (hf : IsLoopExcursion f) (t : unitInterval) :
    Summable (fun r : unitInterval => excursionTotalCoord f r t) := by
  apply summable_of_sum_le (fun r => (excursionTotalCoord_spec f hf r t).1.1)
  intro F
  have hsum : (∑ r ∈ F, excursionTotalCoord f r t) =
      ∑ r ∈ F.filter (excursionAncestor f · t), excursionAncestorCoord f r t := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r hr
    exact excursionTotalCoord_eq_if_aux f hf r t
  rw [hsum]
  exact (sum_excursionAncestorCoord_le f hf t (F.filter (excursionAncestor f · t))
    (fun r hr => (Finset.mem_filter.mp hr).2)).1

/-- Sum bounds, with strict ancestors bounded by the left limit ([CurienKortchemski2014] l.
400–405). -/
theorem tsum_excursionTotalCoord_le (f : D 1 ℝ) (hf : IsLoopExcursion f) (t : unitInterval) :
    (∑' r : unitInterval, excursionTotalCoord f r t) ≤ f t ∧
    (∑' r : unitInterval, if r < t then excursionTotalCoord f r t else 0) ≤
      Function.leftLim f t := by
  constructor
  · apply Real.tsum_le_of_sum_le (fun r => (excursionTotalCoord_spec f hf r t).1.1)
    intro F
    have hsum : (∑ r ∈ F, excursionTotalCoord f r t) =
        ∑ r ∈ F.filter (excursionAncestor f · t), excursionAncestorCoord f r t := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r hr
      exact excursionTotalCoord_eq_if_aux f hf r t
    rw [hsum]
    exact (sum_excursionAncestorCoord_le f hf t (F.filter (excursionAncestor f · t))
      (fun r hr => (Finset.mem_filter.mp hr).2)).1
  · apply Real.tsum_le_of_sum_le
      (fun r => by split_ifs; exacts [(excursionTotalCoord_spec f hf r t).1.1, le_rfl])
    intro F
    let G := F.filter (fun r => excursionAncestor f r t ∧ r < t)
    have hpoint (r : unitInterval) : (if r < t then excursionTotalCoord f r t else 0) =
        if excursionAncestor f r t ∧ r < t then excursionAncestorCoord f r t else 0 := by
      by_cases hrt : r < t
      · by_cases hanc : excursionAncestor f r t
        · rw [(excursionTotalCoord_spec f hf r t).2.1 hanc]
          simp [hrt, hanc]
        · rw [(excursionTotalCoord_spec f hf r t).2.2.1 hanc]
          simp [hrt, hanc]
      · simp [hrt]
    rw [show (∑ r ∈ F, if r < t then excursionTotalCoord f r t else 0) =
      ∑ r ∈ G, excursionAncestorCoord f r t by
        dsimp [G]
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun r hr => hpoint r)]
    apply (sum_excursionAncestorCoord_le f hf t G
      (fun r hr => (Finset.mem_filter.mp hr).2.1)).2
    exact fun r hr => (Finset.mem_filter.mp hr).2.2

/-- Summability of raw strict-ancestor coordinates, with zero extension to all times
([CurienKortchemski2014] l. 360,400–405). -/
theorem summable_excursionStrictAncestorCoord (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (t : unitInterval) : Summable (fun r : unitInterval =>
      if excursionAncestor f r t ∧ r ≠ t then excursionAncestorCoord f r t else 0) := by
  apply (summable_excursionTotalCoord f hf t).of_nonneg_of_le
  · intro r
    split_ifs with h
    · exact (excursionAncestorCoord_mem f hf r t h.1).1
    · exact le_rfl
  · intro r
    split_ifs with h
    · rw [← (excursionTotalCoord_spec f hf r t).2.1 h.1]
    · exact (excursionTotalCoord_spec f hf r t).1.1

/-- The requested strict ancestral raw-coordinate sum bound ([CurienKortchemski2014] l. 400–405). -/
theorem tsum_excursionStrictAncestorCoord_le (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (t : unitInterval) : (∑' r : unitInterval,
      if excursionAncestor f r t ∧ r ≠ t then excursionAncestorCoord f r t else 0) ≤
        Function.leftLim f t := by
  apply Real.tsum_le_of_sum_le
    (fun r => by
      split_ifs with h
      · exact (excursionAncestorCoord_mem f hf r t h.1).1
      · exact le_rfl)
  intro F
  let G := F.filter (fun r => excursionAncestor f r t ∧ r ≠ t)
  rw [show (∑ r ∈ F, if excursionAncestor f r t ∧ r ≠ t then
    excursionAncestorCoord f r t else 0) = ∑ r ∈ G, excursionAncestorCoord f r t by
      dsimp [G]
      rw [Finset.sum_filter]]
  apply (sum_excursionAncestorCoord_le f hf t G
    (fun r hr => (Finset.mem_filter.mp hr).2.1)).2
  intro r hr
  have hmem := (Finset.mem_filter.mp hr).2
  exact lt_of_le_of_ne hmem.1.1 hmem.2

/-- One loop contribution in identity (*), including the zero-jump terms
([CurienKortchemski2014] l. 367–387). -/
def excursionLoopTerm (f : D 1 ℝ) (s t r : unitInterval) : ℝ :=
  loopCircleDist (excursionJump f r) (excursionTotalCoord f r s) (excursionTotalCoord f r t)

/-- Summability precedes use of (*); no enumeration is part of the geometry
([CurienKortchemski2014] l. 375–387). -/
theorem summable_excursionLoopTerm (f : D 1 ℝ) (hf : IsLoopExcursion f) (s t : unitInterval) :
    Summable (excursionLoopTerm f s t) := by
  apply ((summable_excursionTotalCoord f hf s).add
    (summable_excursionTotalCoord f hf t)).of_nonneg_of_le
  · intro r
    exact (loopCircleDist_laws (excursionJump f r) ((excursionJump_nonneg f hf).1 r)
      _ _ _ (excursionTotalCoord_spec f hf r s).1
      (excursionTotalCoord_spec f hf r t).1
      (excursionTotalCoord_spec f hf r t).1).1
  · intro r
    have hlaws := loopCircleDist_laws (excursionJump f r) ((excursionJump_nonneg f hf).1 r)
      _ _ _ (excursionTotalCoord_spec f hf r s).1
      (excursionTotalCoord_spec f hf r t).1
      (excursionTotalCoord_spec f hf r t).1
    calc
      excursionLoopTerm f s t r ≤ |excursionTotalCoord f r s - excursionTotalCoord f r t| :=
        hlaws.2.2.2.2
      _ ≤ excursionTotalCoord f r s + excursionTotalCoord f r t := by
        rw [abs_le]
        constructor <;> linarith [(excursionTotalCoord_spec f hf r s).1.1,
          (excursionTotalCoord_spec f hf r t).1.1]

/-- Loop-sum distance (*), not the source LCA formula as a defining premise
([CurienKortchemski2014] l. 375–387). -/
def excursionLoopDist (f : D 1 ℝ) (s t : unitInterval) : ℝ := ∑' r, excursionLoopTerm f s t r

/-- HasSum version of identity (*), with its genuine summability content
([CurienKortchemski2014] l. 375–387). -/
theorem hasSum_excursionLoopDist (f : D 1 ℝ) (hf : IsLoopExcursion f) (s t : unitInterval) :
    HasSum (excursionLoopTerm f s t) (excursionLoopDist f s t) := by
  exact (summable_excursionLoopTerm f hf s t).hasSum

/-- Source d₀, excluding the initial ancestor and including the terminal zero term
([CurienKortchemski2014] l. 374–375). No claims about nonancestral inputs are made. -/
def excursionLoopDist0 (f : D 1 ℝ) (a t : unitInterval) : ℝ :=
  ∑' r : unitInterval, if excursionAncestor f a r ∧ a ≠ r ∧ excursionAncestor f r t then
    loopCircleDist (excursionJump f r) 0 (excursionAncestorCoord f r t) else 0

/-- Summability of the d₀ family of [CurienKortchemski2014] before comparing the two formulas
([CurienKortchemski2014] l. 374–405). -/
theorem summable_excursionLoopDist0 (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (a t : unitInterval) (hat : excursionAncestor f a t) : Summable (fun r : unitInterval =>
      if excursionAncestor f a r ∧ a ≠ r ∧ excursionAncestor f r t then
        loopCircleDist (excursionJump f r) 0 (excursionAncestorCoord f r t) else 0) := by
  have _ : excursionAncestor f a t := hat
  apply (summable_excursionTotalCoord f hf t).of_nonneg_of_le
  · intro r
    split_ifs with h
    · exact (loopCircleDist_laws (excursionJump f r) ((excursionJump_nonneg f hf).1 r)
        0 _ 0 (by exact ⟨le_rfl, (excursionJump_nonneg f hf).1 r⟩)
        (excursionAncestorCoord_mem f hf r t h.2.2)
        (by exact ⟨le_rfl, (excursionJump_nonneg f hf).1 r⟩)).1
    · exact le_rfl
  · intro r
    split_ifs with h
    · have hraw := excursionAncestorCoord_mem f hf r t h.2.2
      calc
        loopCircleDist (excursionJump f r) 0 (excursionAncestorCoord f r t) ≤
            |0 - excursionAncestorCoord f r t| :=
          (loopCircleDist_laws (excursionJump f r) ((excursionJump_nonneg f hf).1 r)
            0 _ 0 (by exact ⟨le_rfl, (excursionJump_nonneg f hf).1 r⟩) hraw
            (by exact ⟨le_rfl, (excursionJump_nonneg f hf).1 r⟩)).2.2.2.2
        _ = excursionAncestorCoord f r t := by rw [zero_sub, abs_neg, abs_of_nonneg hraw.1]
        _ = excursionTotalCoord f r t := ((excursionTotalCoord_spec f hf r t).2.1 h.2.2).symm
    · exact (excursionTotalCoord_spec f hf r t).1.1


private theorem excursionLoopTerm_decompose_lca_aux (f : D 1 ℝ)
    (hf : IsLoopExcursion f) (s t r : unitInterval) :
    excursionLoopTerm f s t r =
      (if r = excursionLCA f s t then
        excursionLoopTerm f s t (excursionLCA f s t) else 0) +
      (if excursionAncestor f (excursionLCA f s t) r ∧ excursionLCA f s t ≠ r ∧
        excursionAncestor f r s then
        loopCircleDist (excursionJump f r) 0 (excursionAncestorCoord f r s) else 0) +
      (if excursionAncestor f (excursionLCA f s t) r ∧ excursionLCA f s t ≠ r ∧
        excursionAncestor f r t then
        loopCircleDist (excursionJump f r) 0 (excursionAncestorCoord f r t) else 0) := by
  obtain ⟨has, hat, hmax⟩ := excursionLCA_spec f hf s t
  rcases lt_trichotomy r (excursionLCA f s t) with hra | hra | har
  · have hnot : ¬ excursionAncestor f (excursionLCA f s t) r := by
      intro h
      exact (not_le_of_gt hra) h.1
    have hzero : excursionLoopTerm f s t r = 0 := by
      by_cases hrA : excursionAncestor f r (excursionLCA f s t)
      · have hrs := excursionAncestor_trans f hf r (excursionLCA f s t) s hrA has
        have hrt := excursionAncestor_trans f hf r (excursionLCA f s t) t hrA hat
        have hinf : excursionInf f r s = excursionInf f r t :=
          (excursionInf_eq_of_ancestor_chain_aux f hf hrs has hra).trans
            (excursionInf_eq_of_ancestor_chain_aux f hf hrt hat hra).symm
        have hcoord : excursionAncestorCoord f r s = excursionAncestorCoord f r t := by
          simp only [excursionAncestorCoord, hinf]
        rw [excursionLoopTerm, (excursionTotalCoord_spec f hf r s).2.1 hrs,
          (excursionTotalCoord_spec f hf r t).2.1 hrt, hcoord]
        exact (loopCircleDist_laws (excursionJump f r) ((excursionJump_nonneg f hf).1 r)
          _ _ _ (excursionAncestorCoord_mem f hf r t hrt)
          (excursionAncestorCoord_mem f hf r t hrt)
          (excursionAncestorCoord_mem f hf r t hrt)).2.1
      · have hrs : ¬ excursionAncestor f r s := by
          intro h
          exact hrA (excursionAncestor_chain f hf r (excursionLCA f s t) s h has hra.le)
        have hrt : ¬ excursionAncestor f r t := by
          intro h
          exact hrA (excursionAncestor_chain f hf r (excursionLCA f s t) t h hat hra.le)
        rw [excursionLoopTerm, (excursionTotalCoord_spec f hf r s).2.2.1 hrs,
          (excursionTotalCoord_spec f hf r t).2.2.1 hrt]
        exact (loopCircleDist_laws (excursionJump f r) ((excursionJump_nonneg f hf).1 r)
          0 0 0 ⟨le_rfl, (excursionJump_nonneg f hf).1 r⟩
          ⟨le_rfl, (excursionJump_nonneg f hf).1 r⟩
          ⟨le_rfl, (excursionJump_nonneg f hf).1 r⟩).2.1
    simp [hra.ne, hnot, hzero]
  · subst r
    simp [excursionLoopTerm, (excursionTotalCoord_spec f hf _ s).2.1 has,
      (excursionTotalCoord_spec f hf _ t).2.1 hat]
  · by_cases hrs : excursionAncestor f r s
    · have hars : excursionAncestor f (excursionLCA f s t) r :=
        excursionAncestor_chain f hf (excursionLCA f s t) r s has hrs har.le
      have hrt : ¬ excursionAncestor f r t := by
        intro h
        have hrA := hmax r hrs h
        exact har.ne (excursionAncestor_antisymm f
          (excursionLCA f s t) r hars hrA)
      rw [excursionLoopTerm, (excursionTotalCoord_spec f hf r s).2.1 hrs,
        (excursionTotalCoord_spec f hf r t).2.2.1 hrt]
      simp [har.ne, har.ne', hars, hrs, hrt,
        (loopCircleDist_laws (excursionJump f r) ((excursionJump_nonneg f hf).1 r)
          _ _ 0 (excursionAncestorCoord_mem f hf r s hrs)
          (by exact ⟨le_rfl, (excursionJump_nonneg f hf).1 r⟩)
          (by exact ⟨le_rfl, (excursionJump_nonneg f hf).1 r⟩)).2.2.1]
    · by_cases hrt : excursionAncestor f r t
      · have hart : excursionAncestor f (excursionLCA f s t) r :=
          excursionAncestor_chain f hf (excursionLCA f s t) r t hat hrt har.le
        have hzero : excursionTotalCoord f r s = 0 :=
          (excursionTotalCoord_spec f hf r s).2.2.1 hrs
        rw [excursionLoopTerm, hzero, (excursionTotalCoord_spec f hf r t).2.1 hrt]
        simp [har.ne, har.ne', hart, hrs, hrt]
      · have hraw : excursionTotalCoord f r s = 0 :=
          (excursionTotalCoord_spec f hf r s).2.2.1 hrs
        have hraw' : excursionTotalCoord f r t = 0 :=
          (excursionTotalCoord_spec f hf r t).2.2.1 hrt
        rw [excursionLoopTerm, hraw, hraw']
        simp [har.ne', hrs, hrt, loopCircleDist, (excursionJump_nonneg f hf).1 r]

/-- (*) equals exactly the LCA formula of [CurienKortchemski2014] ([CurienKortchemski2014] l.
376–377). -/
theorem excursionLoopDist_eq_lca (f : D 1 ℝ) (hf : IsLoopExcursion f) (s t : unitInterval) :
    excursionLoopDist f s t =
      loopCircleDist (excursionJump f (excursionLCA f s t))
        (excursionAncestorCoord f (excursionLCA f s t) s)
        (excursionAncestorCoord f (excursionLCA f s t) t) +
      excursionLoopDist0 f (excursionLCA f s t) s +
        excursionLoopDist0 f (excursionLCA f s t) t := by
  obtain ⟨has, hat, hmax⟩ := excursionLCA_spec f hf s t
  have hs : HasSum (fun r : unitInterval =>
      if excursionAncestor f (excursionLCA f s t) r ∧ excursionLCA f s t ≠ r ∧
        excursionAncestor f r s then
        loopCircleDist (excursionJump f r) 0 (excursionAncestorCoord f r s) else 0)
      (excursionLoopDist0 f (excursionLCA f s t) s) :=
    (summable_excursionLoopDist0 f hf (excursionLCA f s t) s has).hasSum
  have ht : HasSum (fun r : unitInterval =>
      if excursionAncestor f (excursionLCA f s t) r ∧ excursionLCA f s t ≠ r ∧
        excursionAncestor f r t then
        loopCircleDist (excursionJump f r) 0 (excursionAncestorCoord f r t) else 0)
      (excursionLoopDist0 f (excursionLCA f s t) t) :=
    (summable_excursionLoopDist0 f hf (excursionLCA f s t) t hat).hasSum
  have h0 := hasSum_ite_eq (excursionLCA f s t)
    (excursionLoopTerm f s t (excursionLCA f s t))
  have hsum := (h0.add hs).add ht
  have hcongr : HasSum (excursionLoopTerm f s t)
      (excursionLoopTerm f s t (excursionLCA f s t) +
        excursionLoopDist0 f (excursionLCA f s t) s +
          excursionLoopDist0 f (excursionLCA f s t) t) := by
    convert hsum using 1
    ext r
    exact excursionLoopTerm_decompose_lca_aux f hf s t r
  have hterm : excursionLoopTerm f s t (excursionLCA f s t) =
      loopCircleDist (excursionJump f (excursionLCA f s t))
        (excursionAncestorCoord f (excursionLCA f s t) s)
        (excursionAncestorCoord f (excursionLCA f s t) t) := by
    rw [excursionLoopTerm, (excursionTotalCoord_spec f hf _ s).2.1 has,
      (excursionTotalCoord_spec f hf _ t).2.1 hat]
  rw [hterm] at hcongr
  exact (hasSum_excursionLoopDist f hf s t).unique hcongr


/-- the ancestral specialization, including both endpoints ([CurienKortchemski2014] l. 386–387). -/
theorem excursionLoopDist_eq_of_ancestor (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (s t : unitInterval) (hst : excursionAncestor f s t) :
    HasSum (fun r : unitInterval =>
      if excursionAncestor f s r ∧ excursionAncestor f r t then
        loopCircleDist (excursionJump f r) 0 (excursionAncestorCoord f r t) else 0)
      (excursionLoopDist f s t) := by
  obtain ⟨has, hat, hmax⟩ := excursionLCA_spec f hf s t
  have hsA := hmax s (excursionAncestor_refl f hf s) hst
  have hlca : excursionLCA f s t = s := le_antisymm has.1 hsA.1
  have hs0 : excursionLoopDist0 f s s = 0 := by
    unfold excursionLoopDist0
    have hfun : (fun r : unitInterval =>
        if excursionAncestor f s r ∧ s ≠ r ∧ excursionAncestor f r s then
          loopCircleDist (excursionJump f r) 0 (excursionAncestorCoord f r s) else 0) =
        (fun _ => 0) := by
      funext r
      split_ifs with h
      · exact (h.2.1 (excursionAncestor_antisymm f s r h.1 h.2.2)).elim
      · rfl
    rw [hfun]
    exact tsum_zero
  have hlcaSum := excursionLoopDist_eq_lca f hf s t
  rw [hlca] at hlcaSum
  simp only [hs0, add_zero] at hlcaSum
  have ht : HasSum (fun r : unitInterval =>
      if excursionAncestor f s r ∧ s ≠ r ∧ excursionAncestor f r t then
        loopCircleDist (excursionJump f r) 0 (excursionAncestorCoord f r t) else 0)
      (excursionLoopDist0 f s t) := (summable_excursionLoopDist0 f hf s t hst).hasSum
  have h0 := hasSum_ite_eq s (loopCircleDist (excursionJump f s)
    (excursionAncestorCoord f s s) (excursionAncestorCoord f s t))
  have hsum := h0.add ht
  have hcongr : HasSum (fun r : unitInterval =>
      if excursionAncestor f s r ∧ excursionAncestor f r t then
        loopCircleDist (excursionJump f r) 0 (excursionAncestorCoord f r t) else 0)
      (loopCircleDist (excursionJump f s) (excursionAncestorCoord f s s)
        (excursionAncestorCoord f s t) + excursionLoopDist0 f s t) := by
    convert hsum using 1
    ext r
    by_cases hr : r = s
    · subst r
      simp [excursionAncestor_refl f hf s, hst]
      have hself : excursionAncestorCoord f s s = excursionJump f s := by
        simp [excursionAncestorCoord, excursionInf_self_aux, excursionJump]
      have hraw := excursionAncestorCoord_mem f hf s t hst
      rw [hself]
      simp only [loopCircleDist, zero_sub, abs_neg, abs_of_nonneg hraw.1,
        abs_of_nonneg (sub_nonneg.mpr hraw.2)]
      rw [show excursionJump f s - (excursionJump f s - excursionAncestorCoord f s t) =
        excursionAncestorCoord f s t by ring, min_comm]
    · simp [hr, Ne.symm hr]
  rw [hlcaSum]
  exact hcongr

private theorem excursionLoopDist0_le_aux (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (a t : unitInterval) (hat : excursionAncestor f a t) :
    excursionLoopDist0 f a t ≤ f t - excursionInf f a t ∧
    (a < t → excursionLoopDist0 f a t ≤ Function.leftLim f t - excursionInf f a t) := by
  have hnonneg (r : unitInterval) : 0 ≤
      (if excursionAncestor f a r ∧ a ≠ r ∧ excursionAncestor f r t then
        loopCircleDist (excursionJump f r) 0 (excursionAncestorCoord f r t) else 0) := by
    split_ifs with h
    · exact (loopCircleDist_laws (excursionJump f r) ((excursionJump_nonneg f hf).1 r)
        0 _ 0 ⟨le_rfl, (excursionJump_nonneg f hf).1 r⟩
        (excursionAncestorCoord_mem f hf r t h.2.2)
        ⟨le_rfl, (excursionJump_nonneg f hf).1 r⟩).1
    · exact le_rfl
  have hle (r : unitInterval) :
      (if excursionAncestor f a r ∧ a ≠ r ∧ excursionAncestor f r t then
        loopCircleDist (excursionJump f r) 0 (excursionAncestorCoord f r t) else 0) ≤
      (if a < r ∧ excursionAncestor f r t then excursionAncestorCoord f r t else 0) := by
    by_cases h₁ : excursionAncestor f a r ∧ a ≠ r ∧ excursionAncestor f r t
    · have h₂ : a < r ∧ excursionAncestor f r t :=
        ⟨lt_of_le_of_ne h₁.1.1 h₁.2.1, h₁.2.2⟩
      simp only [h₁, h₂, true_and, and_true]
      split_ifs with hne
      swap
      · exact (hne h₁.2.1).elim
      have hraw := excursionAncestorCoord_mem f hf r t h₁.2.2
      calc
        loopCircleDist (excursionJump f r) 0 (excursionAncestorCoord f r t) ≤
            |0 - excursionAncestorCoord f r t| :=
          (loopCircleDist_laws (excursionJump f r) ((excursionJump_nonneg f hf).1 r)
            0 _ 0 ⟨le_rfl, (excursionJump_nonneg f hf).1 r⟩ hraw
            ⟨le_rfl, (excursionJump_nonneg f hf).1 r⟩).2.2.2.2
        _ = excursionAncestorCoord f r t := by rw [zero_sub, abs_neg, abs_of_nonneg hraw.1]
    · simp only [h₁, ite_false]
      split_ifs with h₂
      · exact (excursionAncestorCoord_mem f hf r t h₂.2).1
      · exact le_rfl
  constructor
  · apply Real.tsum_le_of_sum_le hnonneg
    intro F
    let G := F.filter (fun r => a < r ∧ excursionAncestor f r t)
    calc
      (∑ r ∈ F, if excursionAncestor f a r ∧ a ≠ r ∧ excursionAncestor f r t then
          loopCircleDist (excursionJump f r) 0 (excursionAncestorCoord f r t) else 0) ≤
          ∑ r ∈ F, if a < r ∧ excursionAncestor f r t then
            excursionAncestorCoord f r t else 0 := Finset.sum_le_sum fun r hr => hle r
      _ = ∑ r ∈ G, excursionAncestorCoord f r t := by
        dsimp [G]
        rw [Finset.sum_filter]
      _ ≤ f t - excursionInf f a t :=
        (sum_excursionAncestorCoord_le_lower_aux f hf a G t hat
          (fun r hr => (Finset.mem_filter.mp hr).2)).1
  · intro hatlt
    apply Real.tsum_le_of_sum_le hnonneg
    intro F
    let G := F.filter (fun r => a < r ∧ excursionAncestor f r t ∧ r < t)
    have hleStrict (r : unitInterval) :
        (if excursionAncestor f a r ∧ a ≠ r ∧ excursionAncestor f r t then
          loopCircleDist (excursionJump f r) 0 (excursionAncestorCoord f r t) else 0) ≤
        (if a < r ∧ excursionAncestor f r t ∧ r < t then
          excursionAncestorCoord f r t else 0) := by
      by_cases h₁ : excursionAncestor f a r ∧ a ≠ r ∧ excursionAncestor f r t
      · by_cases hrt : r = t
        · subst r
          have hself : excursionAncestorCoord f t t = excursionJump f t := by
            simp [excursionAncestorCoord, excursionInf_self_aux, excursionJump]
          rw [hself]
          simp [loopCircleDist_endpoints (excursionJump f t) ((excursionJump_nonneg f hf).1 t)
            0 0 ⟨le_rfl, (excursionJump_nonneg f hf).1 t⟩
            ⟨le_rfl, (excursionJump_nonneg f hf).1 t⟩]
        · have hlt : r < t := lt_of_le_of_ne h₁.2.2.1 hrt
          simpa [h₁, lt_of_le_of_ne h₁.1.1 h₁.2.1, hlt] using hle r
      · simp only [h₁, ite_false]
        split_ifs with h₂
        · exact (excursionAncestorCoord_mem f hf r t h₂.2.1).1
        · exact le_rfl
    calc
      (∑ r ∈ F, if excursionAncestor f a r ∧ a ≠ r ∧ excursionAncestor f r t then
          loopCircleDist (excursionJump f r) 0 (excursionAncestorCoord f r t) else 0) ≤
          ∑ r ∈ F, if a < r ∧ excursionAncestor f r t ∧ r < t then
            excursionAncestorCoord f r t else 0 := Finset.sum_le_sum fun r hr => hleStrict r
      _ = ∑ r ∈ G, excursionAncestorCoord f r t := by
        dsimp [G]
        rw [Finset.sum_filter]
      _ ≤ Function.leftLim f t - excursionInf f a t :=
        (sum_excursionAncestorCoord_le_lower_aux f hf a G t hat
          (fun r hr => let h := (Finset.mem_filter.mp hr).2; ⟨h.1, h.2.1⟩)).2 hatlt
          (fun r hr => (Finset.mem_filter.mp hr).2.2.2)

/-! ## D. Pseudometric and control -/

/-- Nonnegativity of the sum pseudodistance ([CurienKortchemski2014] l. 412–416). -/
theorem excursionLoopDist_nonneg (f : D 1 ℝ) (hf : IsLoopExcursion f) (s t : unitInterval) :
    0 ≤ excursionLoopDist f s t := by
  apply tsum_nonneg
  intro r
  exact (loopCircleDist_laws (excursionJump f r) ((excursionJump_nonneg f hf).1 r)
    _ _ _ (excursionTotalCoord_spec f hf r s).1 (excursionTotalCoord_spec f hf r t).1
    (excursionTotalCoord_spec f hf r t).1).1

/-- Zero self-distance ([CurienKortchemski2014] l. 412–416). -/
theorem excursionLoopDist_self (f : D 1 ℝ) (hf : IsLoopExcursion f) (s : unitInterval) :
    excursionLoopDist f s s = 0 := by
  unfold excursionLoopDist
  have hterm (r : unitInterval) : excursionLoopTerm f s s r = 0 :=
    (loopCircleDist_laws (excursionJump f r) ((excursionJump_nonneg f hf).1 r)
      _ _ _ (excursionTotalCoord_spec f hf r s).1 (excursionTotalCoord_spec f hf r s).1
      (excursionTotalCoord_spec f hf r s).1).2.1
  simp only [hterm]
  exact tsum_zero

/-- Symmetry of the pseudodistance ([CurienKortchemski2014] l. 412–416). -/
theorem excursionLoopDist_comm (f : D 1 ℝ) (hf : IsLoopExcursion f) (s t : unitInterval) :
    excursionLoopDist f s t = excursionLoopDist f t s := by
  unfold excursionLoopDist
  apply tsum_congr
  intro r
  exact (loopCircleDist_laws (excursionJump f r) ((excursionJump_nonneg f hf).1 r)
    _ _ _ (excursionTotalCoord_spec f hf r s).1 (excursionTotalCoord_spec f hf r t).1
    (excursionTotalCoord_spec f hf r s).1).2.2.1

/-- Triangle inequality with no exhaustion hypothesis ([CurienKortchemski2014] l. 412–416). -/
theorem excursionLoopDist_triangle (f : D 1 ℝ) (hf : IsLoopExcursion f) (s t u : unitInterval) :
    excursionLoopDist f s u ≤ excursionLoopDist f s t + excursionLoopDist f t u := by
  calc
    excursionLoopDist f s u ≤ ∑' r, (excursionLoopTerm f s t r + excursionLoopTerm f t u r) :=
      (summable_excursionLoopTerm f hf s u).tsum_le_tsum
        (fun r => (loopCircleDist_laws (excursionJump f r) ((excursionJump_nonneg f hf).1 r)
          _ _ _ (excursionTotalCoord_spec f hf r s).1 (excursionTotalCoord_spec f hf r t).1
          (excursionTotalCoord_spec f hf r u).1).2.2.2.1)
        ((summable_excursionLoopTerm f hf s t).add (summable_excursionLoopTerm f hf t u))
    _ = excursionLoopDist f s t + excursionLoopDist f t u :=
      (summable_excursionLoopTerm f hf s t).tsum_add (summable_excursionLoopTerm f hf t u)

/-- Continuity control, strictly ordered times as in the source ([CurienKortchemski2014] l.
391–410). -/
theorem excursionLoopDist_le_control (f : D 1 ℝ) (hf : IsLoopExcursion f) (s t : unitInterval)
    (hst : s < t) :
    excursionLoopDist f s t ≤ f s + Function.leftLim f t - 2 * excursionInf f s t := by
  obtain ⟨has, hat, hmax⟩ := excursionLCA_spec f hf s t
  have halt : excursionLCA f s t < t := has.1.trans_lt hst
  have hdS := (excursionLoopDist0_le_aux f hf (excursionLCA f s t) s has).1
  have hdT := (excursionLoopDist0_le_aux f hf (excursionLCA f s t) t hat).2 halt
  have hinfMono : excursionInf f (excursionLCA f s t) t ≤
      excursionInf f (excursionLCA f s t) s :=
    excursionInf_antitone_right_aux f hf has.1 hst.le
  have hrawOrder : excursionAncestorCoord f (excursionLCA f s t) t ≤
      excursionAncestorCoord f (excursionLCA f s t) s := by
    dsimp only [excursionAncestorCoord]
    linarith
  have hcircle : loopCircleDist (excursionJump f (excursionLCA f s t))
      (excursionAncestorCoord f (excursionLCA f s t) s)
      (excursionAncestorCoord f (excursionLCA f s t) t) ≤
      excursionAncestorCoord f (excursionLCA f s t) s -
        excursionAncestorCoord f (excursionLCA f s t) t := by
    calc
      _ ≤ |excursionAncestorCoord f (excursionLCA f s t) s -
          excursionAncestorCoord f (excursionLCA f s t) t| :=
        (loopCircleDist_laws (excursionJump f (excursionLCA f s t))
          ((excursionJump_nonneg f hf).1 _) _ _ _
          (excursionAncestorCoord_mem f hf _ s has)
          (excursionAncestorCoord_mem f hf _ t hat)
          (excursionAncestorCoord_mem f hf _ s has)).2.2.2.2
      _ = _ := abs_of_nonneg (sub_nonneg.mpr hrawOrder)
  rw [excursionLoopDist_eq_lca f hf s t]
  have hInfEq := excursionInf_lca_eq f hf s t hst
  rw [hInfEq] at hdT
  dsimp only [excursionAncestorCoord] at hcircle hrawOrder ⊢
  rw [hInfEq] at hcircle hrawOrder ⊢
  linarith


/-! ## R. Coordinate regularity and exhaustion vocabulary -/

/-- Coordinates are continuous after their own jump time, with the ordinary time topology
([CurienKortchemski2014] l. 360,420–430; deterministic coordinate consequence). -/
theorem continuousOn_excursionTotalCoord (f : D 1 ℝ) (hf : IsLoopExcursion f) (r : unitInterval) :
    ContinuousOn (excursionTotalCoord f r) (Ici r) := by
  intro t ht
  change r ≤ t at ht
  have hcont : ContinuousWithinAt
      (fun u => excursionInf f r u - Function.leftLim f r) (Ici r) t :=
    (continuousOn_excursionInf_aux f hf r t ht).sub continuousWithinAt_const
  have hmax : ContinuousWithinAt
      (fun u => max (excursionInf f r u - Function.leftLim f r) 0) (Ici r) t :=
    hcont.max continuousWithinAt_const
  apply hmax.congr
  · intro u hu
    change r ≤ u at hu
    simp [excursionTotalCoord, hu, excursionAncestorCoord]
  · simp [excursionTotalCoord, ht, excursionAncestorCoord]

/-- Raw self-coordinate and zero extension before r ([CurienKortchemski2014] l. 360,375). -/
theorem excursionAncestorCoord_self (f : D 1 ℝ) (hf : IsLoopExcursion f) (r : unitInterval) :
    excursionAncestorCoord f r r = excursionJump f r ∧
    excursionTotalCoord f r r = excursionJump f r ∧
    ∀ t, t < r → excursionTotalCoord f r t = 0 := by
  refine ⟨?_, (excursionTotalCoord_spec f hf r r).2.2.2, ?_⟩
  · simp [excursionAncestorCoord, excursionInf_self_aux, excursionJump]
  · intro t htr
    simp [excursionTotalCoord, (not_le_of_gt htr)]

/-- Infimum before the horizon: used only for `r < t` ([CurienKortchemski2014] l. 360,400–405). -/
def excursionLeftInf (f : D 1 ℝ) (r t : unitInterval) : ℝ := sInf (f '' Ico r t)

/-- Ancestors of the left-limit horizon t−; excludes t itself ([CurienKortchemski2014] l.
400–405). -/
def excursionLeftAncestor (f : D 1 ℝ) (r t : unitInterval) : Prop :=
  r < t ∧ Function.leftLim f r ≤ excursionLeftInf f r t

/-- Ancestors of t− are exactly the strict ancestors of t, with unchanged coordinates;
no empty-interval assertion at `r=t` ([CurienKortchemski2014] l. 400–405). -/
theorem excursionLeftAncestor_iff (f : D 1 ℝ) (hf : IsLoopExcursion f) (r t : unitInterval) :
    (excursionLeftAncestor f r t ↔ r < t ∧ excursionAncestor f r t) ∧
    (r < t → excursionLeftInf f r t = excursionInf f r t) := by
  have hnebot (hrt : r < t) : NeBot (𝓝[Iio t] t) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
      (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨r, hrt⟩))]
    exact Set.mem_Iic.mpr le_rfl
  have hleftLim (hrt : r < t) : excursionLeftInf f r t ≤ Function.leftLim f t := by
    let _ := hnebot hrt
    apply ge_of_tendsto ((isCadlag f).tendsto_nhdsLT_leftLim t)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrt)] with u hut hru
    exact csInf_le ⟨0, by rintro y ⟨v, hv, rfl⟩; exact hf.2.2.1 v⟩
      ⟨u, ⟨hru.le, hut⟩, rfl⟩
  have hInf (hrt : r < t) : excursionLeftInf f r t = excursionInf f r t := by
    have hne : (f '' Ico r t).Nonempty := ⟨f r, r, ⟨le_rfl, hrt⟩, rfl⟩
    have hbdd : BddBelow (f '' Ico r t) := by
      refine ⟨0, ?_⟩
      rintro y ⟨u, hu, rfl⟩
      exact hf.2.2.1 u
    apply le_antisymm
    · apply le_csInf (excursionImage_nonempty_aux f hrt.le)
      rintro y ⟨u, hu, rfl⟩
      rcases hu.2.eq_or_lt with hut | hut
      · subst u
        exact (hleftLim hrt).trans (hf.2.2.2 t)
      · exact csInf_le hbdd ⟨u, ⟨hu.1, hut⟩, rfl⟩
    · apply le_csInf hne
      rintro y ⟨u, hu, rfl⟩
      exact excursionInf_le_aux f hf ⟨hu.1, hu.2.le⟩
  constructor
  · constructor
    · intro h
      refine ⟨h.1, h.1.le, ?_⟩
      rw [← hInf h.1]
      exact h.2
    · rintro ⟨hrt, hanc⟩
      exact ⟨hrt, by rw [hInf hrt]; exact hanc.2⟩
  · exact hInf

/-- Removing the raw self-coordinate gives precisely the left-limit sum
([CurienKortchemski2014] l. 400–405). -/
theorem hasSum_excursionTotalCoord_iff_left (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (t : unitInterval) :
    HasSum (fun r : unitInterval => excursionTotalCoord f r t) (f t) ↔
    HasSum (fun r : unitInterval => if r < t then excursionTotalCoord f r t else 0)
      (Function.leftLim f t) := by
  have hpoint (r : unitInterval) :
      (if r < t then excursionTotalCoord f r t else 0) =
        if r = t then 0 else excursionTotalCoord f r t := by
    by_cases hr : r = t
    · subst r
      simp
    · by_cases hrl : r < t
      · simp [hr, hrl]
      · have htr : t < r := lt_of_le_of_ne (le_of_not_gt hrl) (Ne.symm hr)
        simp [hr, hrl, excursionTotalCoord, not_le_of_gt htr]
  constructor
  · intro h
    have hremove := hasSum_ite_sub_hasSum h t
    convert hremove using 1
    · ext r
      exact hpoint r
    · rw [(excursionTotalCoord_spec f hf t t).2.2.2]
      simp [excursionJump]
  · intro h
    have hremove : HasSum (fun r : unitInterval =>
        if r = t then 0 else excursionTotalCoord f r t) (Function.leftLim f t) := by
      convert h using 1
      ext r
      exact (hpoint r).symm
    have hadd := hremove.add (hasSum_ite_eq t (excursionTotalCoord f t t))
    convert hadd using 1
    · ext r
      by_cases hr : r = t <;> simp [hr]
    · rw [(excursionTotalCoord_spec f hf t t).2.2.2]
      simp [excursionJump]

/-- Exhaustion (E), a separate hypothesis, not part of the excursion carrier
([CurienKortchemski2014] l. 557–576, using coordinates l. 360). -/
def ExcursionExhaustion (f : D 1 ℝ) : Prop :=
  ∀ t, HasSum (fun r : unitInterval => excursionTotalCoord f r t) (f t)

/-- Equivalent simultaneous left-limit formulation of exhaustion ([CurienKortchemski2014] l.
557–576). -/
theorem excursionExhaustion_iff_left (f : D 1 ℝ) (hf : IsLoopExcursion f) :
    ExcursionExhaustion f ↔ ∀ t, HasSum
      (fun r : unitInterval => if r < t then excursionTotalCoord f r t else 0)
      (Function.leftLim f t) := by
  constructor
  · intro h t
    exact (hasSum_excursionTotalCoord_iff_left f hf t).mp (h t)
  · intro h t
    exact (hasSum_excursionTotalCoord_iff_left f hf t).mpr (h t)

end BGW.Looptrees
