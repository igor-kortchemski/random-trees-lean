/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Cadlag
public import BGW.Laminations.Convergence
public import BGW.Skorokhod.JumpMatching
public import BGW.Skorokhod.VervaatStep
public import BGW.Tree.Excursion
import BGW.Laminations.CadlagApproximationAux
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Deterministic two-sided approximation of càdlàg chord relations

This module compares the finite chord relations coded by integer tree words with the first-return
chord relation of a càdlàg limit path, and deduces Hausdorff convergence of the coded compact
sets. It is the deterministic part of [Kortchemski2014], Proposition 3.5 and Lemmas 3.6--3.8,
together with the jump-generated chord family of Definition 2.13 and Propositions 2.12--2.15.
No probabilistic input is used.

The leaf clock counts `-1` letters and normalizes by one more than the total leaf count. The
successor relation contains both orientations of every strict first-level successor pair. Its
compact coding retains the degenerate zero-chord fallback of `codedSet`.
-/

@[expose] public section

open Set Filter Topology
open TopologicalSpace
open BGW.Skorokhod

namespace BGW.Laminations

noncomputable section

/-- The diagonal and either orientation of an ordered first return starting at a positive jump.
This is the symmetrization of the ordered `E₁` of [Kortchemski2014], Definition 2.13, with the
diagonal adjoined. -/
def jumpCadlagChordRelation (Z : D 1 ℝ) : Set (unitInterval × unitInterval) :=
  {p | p.1 = p.2 ∨
    (0 < pathJump Z p.1 ∧ IsFirstReturn Z p.1 p.2) ∨
    (0 < pathJump Z p.2 ∧ IsFirstReturn Z p.2 p.1)}

/-- Jump-generated chords are first-return chords. No hypothesis on the path is needed: the
positive-jump condition is simply forgotten. -/
theorem jumpCadlagChordRelation_subset (Z : D 1 ℝ) :
    jumpCadlagChordRelation Z ⊆ cadlagChordRelation Z := by
  rintro p (h | h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h.2)
  · exact Or.inr (Or.inr h.2)

/-- Under the basic excursion hypotheses and H0--H4, jump-generated chords are dense in the full
first-return chord relation. The diagonal already belongs to the jump-generated relation. A strict
first return from a continuity time, including `(0,1)`, is a limit of jump-generated chords by
Propositions 2.12--2.15 of [Kortchemski2014], in particular Proposition 2.14. The reverse
inclusion follows from `jumpCadlagChordRelation_subset` and closedness of the target. -/
theorem closure_jumpCadlagChordRelation (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hdense : DenseJumpTimes Z)
    (hmin : DistinctIntervalMinima Z)
    (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z) :
    closure (jumpCadlagChordRelation Z) = cadlagChordRelation Z := by
  apply le_antisymm
    (closure_minimal (jumpCadlagChordRelation_subset Z)
      (isClosed_cadlagChordRelation Z hZ0 hZ1 hZpos hjump hmin hafter hbefore hlocal))
  have hnear : ∀ {s t : unitInterval}, IsFirstReturn Z s t → ∀ ε > 0,
      ∃ p q : unitInterval, 0 < pathJump Z p ∧ IsFirstReturn Z p q ∧
        dist s p < ε ∧ dist t q < ε := by
    intro s t hst ε hε
    by_cases hj : 0 < pathJump Z s
    · exact ⟨s, t, hj, hst, by simpa, by simpa⟩
    have hsEq : Function.leftLim Z s = Z s :=
      le_antisymm (hjump s) (sub_nonpos.mp (le_of_not_gt hj))
    have hstR : (s : ℝ) < t := hst.1
    let δ := min (ε / 2) (((t : ℝ) - s) / 3)
    have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
    have hδt : δ ≤ ((t : ℝ) - s) / 3 := min_le_right _ _
    have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
    let a : unitInterval := ⟨(s : ℝ) + δ,
      ⟨by linarith [s.property.1], by linarith [t.property.2]⟩⟩
    let b : unitInterval := ⟨(t : ℝ) - δ,
      ⟨by linarith [s.property.1], by linarith [t.property.2]⟩⟩
    have hsa : s < a := show (s : ℝ) < (s : ℝ) + δ by linarith
    have hab : a ≤ b := show (s : ℝ) + δ ≤ (t : ℝ) - δ by linarith
    have hbt : b < t := show (t : ℝ) - δ < (t : ℝ) by linarith
    obtain ⟨p, hp, q, hq, hpj, hpq⟩ :=
      exists_jump_return_near Z hZ1 hZpos hjump hdense hafter hbefore hlocal hsa hab hbt hsEq hst
    refine ⟨p, q, hpj, hpq, ?_, ?_⟩
    · rw [Subtype.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ p from hp.1.le))]
      exact (show -((s : ℝ) - p) < δ by linarith [show (p : ℝ) < (s : ℝ) + δ from hp.2])
        |>.trans hδε
    · rw [Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (show (q : ℝ) ≤ t from hq.2))]
      exact (show (t : ℝ) - q ≤ δ by linarith [show (t : ℝ) - δ ≤ (q : ℝ) from hq.1])
        |>.trans_lt hδε
  rintro ⟨s, t⟩ h
  change s = t ∨ IsFirstReturn Z s t ∨ IsFirstReturn Z t s at h
  rcases h with rfl | h | h
  · exact subset_closure (show (s, s) ∈ jumpCadlagChordRelation Z from Or.inl rfl)
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨p, q, hp, hpq, hsp, htq⟩ := hnear h ε hε
    exact ⟨(p, q), Or.inr (Or.inl ⟨hp, hpq⟩), max_lt hsp htq⟩
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨p, q, hp, hpq, htp, hsq⟩ := hnear h ε hε
    exact ⟨(q, p), Or.inr (Or.inr ⟨hp, hpq⟩), max_lt hsq htp⟩

/-- Relation approximation extends from a family to any family contained in its closure, with no
subsequence and with the same approximating relations. The proof halves the product-metric
error. -/
theorem ApproximatesRelation.mono_of_subset_closure
    {E F : Set (unitInterval × unitInterval)} {A : ℕ → Set (unitInterval × unitInterval)}
    (h : ApproximatesRelation E A) (hFE : F ⊆ closure E) : ApproximatesRelation F A := by
  intro p hp ε hε
  obtain ⟨r, hr, hpr⟩ := Metric.mem_closure_iff.mp (hFE hp) (ε / 2) (half_pos hε)
  filter_upwards [h r hr (ε / 2) (half_pos hε)] with n hn
  obtain ⟨q, hq, hrq⟩ := hn
  exact ⟨q, hq, (dist_triangle p r q).trans_lt (add_lt_add hpr hrq) |>.trans_eq
    (add_halves ε)⟩

/-- The number of `-1` letters among the first `i` letters of an integer excursion word. Since
`List.take` saturates, indices beyond `x.length` give the total leaf count. -/
def excursionLeafCount (x : List ℤ) (i : ℕ) : ℕ :=
  (x.take i).count (-1)

/-- The leaf-clock time of prefix `i`: the prefix leaf count divided by the total leaf count plus
one. The prefix count saturates at the total, so no clamp is needed. The empty word and words
without leaves give time zero. -/
def excursionLeafTime (x : List ℤ) (i : ℕ) : unitInterval :=
  ⟨(excursionLeafCount x i : ℝ) / ((x.count (-1) : ℝ) + 1),
    by positivity,
    by
      apply (div_le_one (by positivity)).mpr
      exact_mod_cast Nat.le_succ_of_le ((List.take_sublist i x).count_le (-1))⟩

/-- The real value of a leaf time is the prefix leaf count divided by the total leaf count plus
one, with no clamp. -/
theorem coe_excursionLeafTime (x : List ℤ) (i : ℕ) :
    (excursionLeafTime x i : ℝ) =
      (excursionLeafCount x i : ℝ) / ((x.count (-1) : ℝ) + 1) := by
  rfl

/-- The number of leaves counted in a prefix is monotone in its length. -/
theorem excursionLeafCount_mono (x : List ℤ) : Monotone (excursionLeafCount x) := by
  intro i j hij
  apply List.Sublist.count_le
  simpa only [List.take_take, Nat.min_eq_left hij] using List.take_sublist i (x.take j)

/-- Leaf times are monotone in the prefix index. -/
theorem excursionLeafTime_mono (x : List ℤ) : Monotone (excursionLeafTime x) := by
  intro i j hij
  apply Subtype.mk_le_mk.mpr
  apply div_le_div_of_nonneg_right
  · exact_mod_cast excursionLeafCount_mono x hij
  · positivity

/-- `m` is the first index at or after `l` at which the prefix walk reaches level `Wₗ - 1`.
The lack of an earlier hit is stated on the half-open interval `[l,m)`. Such an `m` satisfies
`l < m ≤ x.length`. -/
def IsLevelSuccessor (x : List ℤ) (l m : ℕ) : Prop :=
  l ≤ m ∧ (x.take m).sum = (x.take l).sum - 1 ∧
    ∀ j, l ≤ j → j < m → (x.take j).sum ≠ (x.take l).sum - 1

private theorem take_eq_take_length_of_length_le (x : List ℤ) {i : ℕ}
    (hi : x.length ≤ i) : x.take i = x.take x.length := by
  rw [List.take_eq_take_iff, min_eq_right hi, min_self]

/-- When every letter is at least `-1`, a successor pair encloses at least one leaf: the letter
just before the successor index is `-1`. Hence the two leaf times of a successor pair differ by
at least `1 / (Λ + 1)`. -/
theorem excursionLeafCount_lt_of_isLevelSuccessor {x : List ℤ} (hx : ∀ y ∈ x, -1 ≤ y)
    {l m : ℕ} (h : IsLevelSuccessor x l m) :
    excursionLeafCount x l < excursionLeafCount x m := by
  have hlm : l < m := by
    apply lt_of_le_of_ne h.1
    intro hlm
    subst m
    have heq := h.2.1
    omega
  have hllen : l ≤ x.length := by
    by_contra hlen
    have hlen' : x.length ≤ l := Nat.le_of_lt (Nat.lt_of_not_ge hlen)
    have hmlen : x.length ≤ m := hlen'.trans h.1
    have heq := h.2.1
    rw [take_eq_take_length_of_length_le x hmlen,
      take_eq_take_length_of_length_le x hlen'] at heq
    omega
  have hmlen : m ≤ x.length := by
    by_contra hlen
    have hlen' : x.length < m := Nat.lt_of_not_ge hlen
    exact h.2.2 x.length hllen hlen'
      (by simpa only [take_eq_take_length_of_length_le x hlen'.le] using h.2.1)
  have hsplit : x.take m = x.take l ++ (x.drop l).take (m - l) := by
    rw [← List.take_add]
    congr
    omega
  by_contra hcountlt
  have hmono := excursionLeafCount_mono x h.1
  have hcounteq : excursionLeafCount x l = excursionLeafCount x m := by omega
  let y := (x.drop l).take (m - l)
  have hcounty : y.count (-1) = 0 := by
    have hc := congrArg (List.count (-1)) hsplit
    simp only [List.count_append] at hc
    change (x.take l).count (-1) = (x.take m).count (-1) at hcounteq
    change ((x.drop l).take (m - l)).count (-1) = 0
    omega
  have hsumy : y.sum = -1 := by
    have hs := h.2.1
    rw [hsplit, List.sum_append] at hs
    dsimp [y]
    omega
  have hnonneg : ∀ z ∈ y, 0 ≤ z := by
    intro z hz
    have hzx : z ∈ x := List.mem_of_mem_drop (List.mem_of_mem_take hz)
    have hzle := hx z hzx
    by_contra hzneg
    have hzval : z = -1 := by omega
    have hzcount : 0 < y.count (-1) := List.count_pos_iff.mpr (hzval ▸ hz)
    omega
  have hsumnonneg : 0 ≤ y.sum := by
    revert hnonneg
    induction y with
    | nil => intro; exact le_rfl
    | cons z zs ih =>
      intro hnonneg
      rw [List.sum_cons]
      apply add_nonneg (hnonneg z (List.Mem.head zs))
      apply ih
      intro w hw
      exact hnonneg w (List.Mem.tail z hw)
  omega

/-- The leaf-time pairs generated by strict first-level successors within the word, in both
orientations. The empty word generates the empty relation. Arbitrary integer words can generate
diagonal pairs, as in `[1, -2]`. This is the one-step successor form of the
chord set of [Kortchemski2014], equation (9), not the dissection of Proposition 1.8. -/
def walkChordRelation (x : List ℤ) : Set (unitInterval × unitInterval) :=
  {p | ∃ l m : ℕ, l < m ∧ m ≤ x.length ∧ IsLevelSuccessor x l m ∧
    (p = (excursionLeafTime x l, excursionLeafTime x m) ∨
      p = (excursionLeafTime x m, excursionLeafTime x l))}

/-- Membership in the discrete successor relation is invariant under exchanging the two
endpoints. -/
theorem walkChordRelation_symm (x : List ℤ) {s t : unitInterval} :
    (s, t) ∈ walkChordRelation x ↔ (t, s) ∈ walkChordRelation x := by
  constructor <;> rintro ⟨l, m, hlm, hm, hsucc, h | h⟩
  · exact ⟨l, m, hlm, hm, hsucc, Or.inr (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩
  · exact ⟨l, m, hlm, hm, hsucc, Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩
  · exact ⟨l, m, hlm, hm, hsucc, Or.inr (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩
  · exact ⟨l, m, hlm, hm, hsucc, Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩

/-- A finite integer word generates finitely many successor chords. -/
theorem finite_walkChordRelation (x : List ℤ) : (walkChordRelation x).Finite := by
  let F : Fin (x.length + 1) × Fin (x.length + 1) → unitInterval × unitInterval := fun q =>
    (excursionLeafTime x q.1, excursionLeafTime x q.2)
  apply (Set.finite_range F).subset
  rintro p ⟨l, m, hlm, hm, _, h | h⟩
  · exact ⟨(⟨l, by omega⟩, ⟨m, by omega⟩), h.symm⟩
  · exact ⟨(⟨m, by omega⟩, ⟨l, by omega⟩), h.symm⟩

/-- The total compact coding of the finite successor relation, with the usual degenerate
zero-chord fallback. Its identification with the dissection coded by a tree word is not part of
this module. -/
noncomputable def walkCompacts (x : List ℤ) : NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (walkChordRelation x)

/-- The compact coding of a word is its finite chord union together with the time-zero fallback
chord: this set is already closed, because both successor indices are bounded by `x.length`. On
the empty word only the fallback remains. On tree words the reverse of the root successor pair
already supplies the time-zero point. -/
theorem coe_walkCompacts (x : List ℤ) :
    (walkCompacts x : Set ClosedDisk) = codedSet (walkChordRelation x) := by
  change closure (codedSet (walkChordRelation x)) = codedSet (walkChordRelation x)
  apply IsClosed.closure_eq
  apply IsCompact.isClosed
  apply IsCompact.union (isCompact_chord 0 0)
  exact (finite_walkChordRelation x).isCompact_biUnion fun p _ => isCompact_chord p.1 p.2


private theorem tendsto_one_div_of_tree_approx (Z : D 1 ℝ) (x : ℕ → List ℤ) (B : ℕ → ℝ)
    (hx : ∀ n, IsTreeExcursion (x n))
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 Z))
    (hZ1 : Z 1 = 0) : Tendsto (fun n => 1 / B n) atTop (𝓝 0) := by
  obtain ⟨σ, hσ⟩ := exists_jumpAligned hwalk
  have hterm := jumpAligned_tendsto_terminal hσ
  rw [hZ1] at hterm
  have hval : (fun n => stepPath (x n) (B n) 1) = fun n => -(1 / B n) := by
    funext n
    change ((((x n).take ⌊((x n).length : ℝ) * (1 : unitInterval)⌋₊).sum : ℤ) : ℝ) /
      B n = -(1 / B n)
    have hfloor : ⌊((x n).length : ℝ) * (1 : unitInterval)⌋₊ = (x n).length := by simp
    rw [hfloor, List.take_length, (hx n).2.1]
    ring
  rw [hval] at hterm
  simpa only [neg_neg, neg_zero] using hterm.neg

/-- The leaf clock of a word sequence converges uniformly to the identity. At time `t`, the clock
reads the leaf time of the prefix of length `⌊x.length * t⌋`. The family in the supremum is
bounded by one. -/
def UniformLeafClock (x : ℕ → List ℤ) : Prop :=
  Tendsto (fun n => ⨆ t : unitInterval,
    |(excursionLeafTime (x n) ⌊((x n).length : ℝ) * (t : ℝ)⌋₊ : ℝ) - (t : ℝ)|) atTop (𝓝 0)

private theorem tree_length_pos {x : List ℤ} (hx : IsTreeExcursion x) : 0 < x.length := by
  by_contra! h
  have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have hs := hx.2.1
  simp [hnil] at hs

private def gridTime (x : List ℤ) (i : ℕ) (hi : i ≤ x.length) : unitInterval :=
  ⟨(i : ℝ) / x.length, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
    by_cases h : x.length = 0
    · simp [h]
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr (by exact_mod_cast hi)⟩

private theorem le_gridIndex (x : List ℤ) (t : unitInterval) :
    ⌊(x.length : ℝ) * (t : ℝ)⌋₊ ≤ x.length :=
  Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg _))

private theorem gridIndex_gridTime (x : List ℤ) (h : 0 < x.length) {i : ℕ}
    (hi : i ≤ x.length) :
    ⌊(x.length : ℝ) * (gridTime x i hi : ℝ)⌋₊ = i := by
  change ⌊(x.length : ℝ) * ((i : ℝ) / x.length)⌋₊ = i
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr h.ne'), Nat.floor_natCast]

private theorem stepPath_gridTime (x : List ℤ) (B : ℝ) (h : 0 < x.length)
    {i : ℕ} (hi : i ≤ x.length) :
    stepPath x B (gridTime x i hi) = ((x.take i).sum : ℝ) / B := by
  change ((x.take ⌊(x.length : ℝ) * (gridTime x i hi : ℝ)⌋₊).sum : ℝ) / B = _
  rw [gridIndex_gridTime x h hi]

private theorem leftLim_stepPath (x : List ℤ) (B : ℝ) (h : 0 < x.length)
    {t : unitInterval} (ht : 0 < t) :
    Function.leftLim (stepPath x B) t =
      ((x.take (⌈(x.length : ℝ) * (t : ℝ)⌉ - 1).toNat).sum : ℝ) / B := by
  let a : unitInterval → ℝ := fun r => x.length * (r : ℝ)
  have ha : Continuous a := continuous_const.mul continuous_subtype_val
  have hmono : StrictMono a := fun _ _ hlt => mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr h)
  have hlim : Tendsto a (𝓝[<] t) (𝓝[<] (a t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with r hr using hmono hr⟩
  let _ := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  apply leftLim_eq_of_tendsto
  have hfloor := (tendsto_floor_left_pure_ceil_sub_one (a t)).comp hlim
  change Tendsto (fun r : unitInterval => ((x.take ⌊a r⌋₊).sum : ℝ) / B)
    (𝓝[<] t) (𝓝 (((x.take (⌈a t⌉ - 1).toNat).sum : ℝ) / B))
  simpa only [Function.comp_def, Int.floor_toNat] using
    (tendsto_pure_nhds (fun j : ℤ => ((x.take j.toNat).sum : ℝ) / B) _).comp hfloor

private theorem stepPath_jump_grid (x : List ℤ) (B : ℝ) (hB : 0 < B) (h : 0 < x.length)
    {t : unitInterval} (hj : 0 < pathJump (stepPath x B) t) :
    ∃ l : ℕ, ∃ hl : l < x.length, t = gridTime x (l + 1) hl ∧
      Function.leftLim (stepPath x B) t = ((x.take l).sum : ℝ) / B ∧ x[l] ≠ -1 := by
  let a := (x.length : ℝ) * (t : ℝ)
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) t.property.1
  have hleft := leftLim_stepPath x B h (pos_of_pathJump_pos _ hj)
  have hf : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
  have hc : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
  have hfc : ⌈a⌉ - 1 ≤ ⌊a⌋ := by
    have := Int.ceil_lt_add_one a
    have := Int.lt_floor_add_one a
    have : (⌈a⌉ : ℝ) < (⌊a⌋ : ℝ) + 2 := by linarith
    have : ⌈a⌉ < ⌊a⌋ + 2 := by exact_mod_cast this
    omega
  have hne : (⌈a⌉ - 1).toNat ≠ ⌊a⌋₊ := by
    intro hsame
    rw [pathJump, hleft] at hj
    change 0 < ((x.take ⌊a⌋₊).sum : ℝ) / B - ((x.take (⌈a⌉ - 1).toNat).sum : ℝ) / B at hj
    rw [hsame, sub_self] at hj
    exact (lt_irrefl _) hj
  have hf' : ⌊a⌋.toNat = ⌊a⌋₊ := Int.floor_toNat a
  have hceil : ⌈a⌉ = ⌊a⌋ := by
    by_contra hneq
    have hle : ⌊a⌋ ≤ ⌈a⌉ := Int.floor_le_ceil a
    have heq : ⌈a⌉ - 1 = ⌊a⌋ := by omega
    exact hne (heq ▸ hf')
  have haeq : a = (⌊a⌋₊ : ℝ) := by
    rw [hceil] at hc
    rw [← Int.natCast_floor_eq_floor ha] at hf hc
    exact le_antisymm hc hf
  let l := ⌊a⌋₊ - 1
  have hn : 0 < ⌊a⌋₊ := by
    have ha' : 0 < a := mul_pos (Nat.cast_pos.mpr h) (pos_of_pathJump_pos _ hj)
    rw [haeq] at ha'
    exact_mod_cast ha'
  have hln : l + 1 = ⌊a⌋₊ := Nat.sub_add_cancel hn
  have hl : l < x.length := by
    have hg : ⌊a⌋₊ ≤ x.length := le_gridIndex x t
    omega
  have ht : t = gridTime x (l + 1) hl := by
    apply Subtype.ext
    change (t : ℝ) = ((l + 1 : ℕ) : ℝ) / x.length
    rw [hln, ← haeq]
    exact (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr h.ne')).symm
  have hL : Function.leftLim (stepPath x B) t = ((x.take l).sum : ℝ) / B := by
    rw [hleft]
    change ((x.take (⌈a⌉ - 1).toNat).sum : ℝ) / B = _
    rw [hceil, ← Int.natCast_floor_eq_floor ha]
    simp [l]
  refine ⟨l, hl, ht, hL, ?_⟩
  intro heq
  rw [pathJump, hL, ht, stepPath_gridTime x B h hl, List.sum_take_succ x l hl, heq] at hj
  have hneg := sub_pos.mp hj
  have hlt := (div_lt_div_iff_of_pos_right hB).mp hneg
  exact (by exact_mod_cast hlt : (x.take l).sum < (x.take l).sum + -1).not_ge (by omega)

private theorem exists_levelSuccessor_before {x : List ℤ}
    (hx : ∀ y ∈ x, -1 ≤ y) {l b : ℕ} (hlb : l ≤ b) (hb : b ≤ x.length)
    (hdrop : (x.take b).sum < (x.take l).sum) :
    ∃ m, l < m ∧ m ≤ b ∧ IsLevelSuccessor x l m := by
  classical
  have hex : ∃ m, l ≤ m ∧ (x.take m).sum < (x.take l).sum := ⟨b, hlb, hdrop⟩
  let m := Nat.find hex
  obtain ⟨hlm, hlt⟩ := Nat.find_spec hex
  have hmb : m ≤ b := Nat.find_min' hex ⟨hlb, hdrop⟩
  change (x.take m).sum < (x.take l).sum at hlt
  have hlm' : l < m := lt_of_le_of_ne hlm fun h =>
    hlt.ne (congrArg (fun i => (x.take i).sum) h.symm)
  have hprev : (x.take l).sum ≤ (x.take (m - 1)).sum := by
    by_contra! h
    exact Nat.find_min hex (show m - 1 < m by omega) ⟨by omega, h⟩
  have hidx : m - 1 < x.length := by omega
  have hstep := List.sum_take_succ x (m - 1) hidx
  rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at hstep
  have hge := hx _ (List.getElem_mem hidx)
  refine ⟨m, hlm', hmb, hlm, by omega, ?_⟩
  intro j hlj hjm hEq
  exact Nat.find_min hex hjm ⟨hlj, by omega⟩

private theorem prefix_ge_of_levelSuccessor {x : List ℤ} (hx : ∀ y ∈ x, -1 ≤ y)
    {l m j : ℕ} (hm : m ≤ x.length) (hs : IsLevelSuccessor x l m)
    (hlj : l ≤ j) (hjm : j ≤ m) : (x.take m).sum ≤ (x.take j).sum := by
  rcases hjm.lt_or_eq with hjm | rfl
  · by_contra! h
    obtain ⟨k, _, hkj, hk⟩ := exists_levelSuccessor_before hx hlj (hjm.le.trans hm)
      (lt_of_lt_of_le h (by rw [hs.2.1]; omega))
    exact hs.2.2 k hk.1 (hkj.trans_lt hjm) hk.2.1
  · exact le_rfl

private theorem excursionLeafCount_succ {x : List ℤ} {i : ℕ} (hi : i < x.length) :
    excursionLeafCount x (i + 1) = excursionLeafCount x i + if x[i] = -1 then 1 else 0 := by
  simp only [excursionLeafCount, List.take_succ_eq_append_getElem hi, List.count_append,
    List.count_singleton, beq_iff_eq]

private theorem exists_leaf_between {x : List ℤ} {a b : ℕ} (hb : b ≤ x.length)
    (h : excursionLeafCount x a < excursionLeafCount x b) :
    ∃ i, a ≤ i ∧ ∃ hi : i < x.length, i < b ∧ x[i] = -1 := by
  induction b with
  | zero =>
    simp [excursionLeafCount] at h
  | succ b ih =>
    have hbl : b < x.length := by omega
    by_cases h' : excursionLeafCount x a < excursionLeafCount x b
    · obtain ⟨i, hai, hi, hib, hleaf⟩ := ih hbl.le h'
      exact ⟨i, hai, hi, hib.trans (Nat.lt_succ_self _), hleaf⟩
    · by_cases hleaf : x[b] = -1
      · have hab : a ≤ b := by
          by_contra! hba
          exact h.not_ge (excursionLeafCount_mono x (show b + 1 ≤ a by omega))
        exact ⟨b, hab, hbl, Nat.lt_succ_self _, hleaf⟩
      · rw [excursionLeafCount_succ hbl, ite_eq_right hleaf, add_zero] at h
        exact (h' h).elim

private theorem leafTime_eq_succ_of_not_leaf {x : List ℤ} {i : ℕ} (hi : i < x.length)
    (hleaf : x[i] ≠ -1) : excursionLeafTime x (i + 1) = excursionLeafTime x i := by
  apply Subtype.ext
  rw [coe_excursionLeafTime, coe_excursionLeafTime, excursionLeafCount_succ hi,
    ite_eq_right hleaf, add_zero]

private theorem eventually_leafClock_close {x : ℕ → List ℤ} (h : UniformLeafClock x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : unitInterval,
      dist (excursionLeafTime (x n) ⌊((x n).length : ℝ) * (t : ℝ)⌋₊) t < ε := by
  filter_upwards [h.eventually (eventually_lt_nhds hε)] with n hn t
  apply lt_of_le_of_lt ?_ hn
  rw [Subtype.dist_eq, Real.dist_eq]
  refine le_ciSup (f := fun u : unitInterval =>
    |(excursionLeafTime (x n) ⌊((x n).length : ℝ) * (u : ℝ)⌋₊ : ℝ) - (u : ℝ)|) ?_ t
  refine ⟨1, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hleaf := (excursionLeafTime (x n) ⌊((x n).length : ℝ) * (u : ℝ)⌋₊).property
  exact abs_le.mpr ⟨by linarith [hleaf.1, u.property.2], by linarith [hleaf.2, u.property.1]⟩

private theorem tendsto_gridTime_of_leafTime {x : ℕ → List ℤ}
    (hx : ∀ n, IsTreeExcursion (x n)) (hclock : UniformLeafClock x)
    {i : ℕ → ℕ} (hi : ∀ n, i n ≤ (x n).length) {t : unitInterval}
    (ht : Tendsto (fun n => excursionLeafTime (x n) (i n)) atTop (𝓝 t)) :
    Tendsto (fun n => gridTime (x n) (i n) (hi n)) atTop (𝓝 t) := by
  apply ht.congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_leafClock_close hclock hε] with n hn
  simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
    gridIndex_gridTime _ (tree_length_pos (hx n))] using
    hn (gridTime (x n) (i n) (hi n))

private theorem approximates_diagonal {x : ℕ → List ℤ} (hclock : UniformLeafClock x)
    (s : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ q ∈ walkChordRelation (x n), dist (s, s) q < ε := by
  let δ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  let a : unitInterval := ⟨max 0 ((s : ℝ) - δ), le_max_left _ _,
    max_le zero_le_one (by linarith [s.property.2])⟩
  let b : unitInterval := ⟨min 1 ((s : ℝ) + δ),
    le_min zero_le_one (by linarith [s.property.1]), min_le_left _ _⟩
  have hab : a < b := show max 0 ((s : ℝ) - δ) < min 1 ((s : ℝ) + δ) by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨zero_lt_one, by linarith [s.property.1]⟩,
      ⟨by linarith [s.property.2], by linarith⟩⟩
  let η := min δ (((b : ℝ) - a) / 3)
  have hη : 0 < η := lt_min hδ (div_pos (sub_pos.mpr hab) (by norm_num))
  have hηdist : η ≤ ((b : ℝ) - a) / 3 := min_le_right _ _
  have hηδ : η ≤ δ := min_le_left _ _
  filter_upwards [eventually_leafClock_close hclock hη] with n hn
  let l := ⌊((x n).length : ℝ) * (a : ℝ)⌋₊
  let m := ⌊((x n).length : ℝ) * (b : ℝ)⌋₊
  have ha := abs_lt.mp (show |(excursionLeafTime (x n) l : ℝ) - (a : ℝ)| < η from hn a)
  have hb := abs_lt.mp (show |(excursionLeafTime (x n) m : ℝ) - (b : ℝ)| < η from hn b)
  have hlt : excursionLeafTime (x n) l < excursionLeafTime (x n) m :=
    show (excursionLeafTime (x n) l : ℝ) < (excursionLeafTime (x n) m : ℝ) by
      linarith [ha.2, hb.1]
  have hcount : excursionLeafCount (x n) l < excursionLeafCount (x n) m := by
    change (excursionLeafTime (x n) l : ℝ) < (excursionLeafTime (x n) m : ℝ) at hlt
    rw [coe_excursionLeafTime, coe_excursionLeafTime,
      div_lt_div_iff_of_pos_right (by positivity)] at hlt
    exact_mod_cast hlt
  obtain ⟨i, hli, hi, him, hleaf⟩ := exists_leaf_between (le_gridIndex (x n) b) hcount
  have hsuc : IsLevelSuccessor (x n) i (i + 1) := by
    refine ⟨Nat.le_succ _, ?_, fun j hj hj' hEq => ?_⟩
    · rw [List.sum_take_succ _ _ hi, hleaf]
      ring
    · have : j = i := by omega
      subst j
      omega
  have hclose (j : ℕ) (hlj : l ≤ j) (hjm : j ≤ m) :
      dist s (excursionLeafTime (x n) j) < ε := by
    have hlow : (excursionLeafTime (x n) l : ℝ) ≤ excursionLeafTime (x n) j :=
      excursionLeafTime_mono _ hlj
    have hhigh : (excursionLeafTime (x n) j : ℝ) ≤ excursionLeafTime (x n) m :=
      excursionLeafTime_mono _ hjm
    have ha' : (s : ℝ) - δ ≤ (a : ℝ) := le_max_right _ _
    have hb' : (b : ℝ) ≤ (s : ℝ) + δ := min_le_right _ _
    change |(s : ℝ) - (excursionLeafTime (x n) j : ℝ)| < ε
    exact abs_lt.mpr ⟨by linarith [hb.2], by linarith [ha.1]⟩
  exact ⟨(excursionLeafTime (x n) i, excursionLeafTime (x n) (i + 1)),
    ⟨i, i + 1, Nat.lt_succ_self _, hi, hsuc, Or.inl rfl⟩,
    max_lt (hclose i hli him.le) (hclose (i + 1) (by omega) him)⟩

private theorem approximates_ordered_jump (Z : D 1 ℝ) (x : ℕ → List ℤ) (B : ℕ → ℝ)
    (hx : ∀ n, IsTreeExcursion (x n)) (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 Z))
    (hclock : UniformLeafClock x)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hbefore : DropsBeforePositiveJump Z) (hlocal : JumpsBeforeLocalMinimum Z)
    {s t : unitInterval} (hs : 0 < pathJump Z s) (hfr : IsFirstReturn Z s t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ q ∈ walkChordRelation (x n), dist (s, t) q < ε := by
  obtain ⟨hst, ht, hbar⟩ := (isFirstReturn_iff Z hjump).mp hfr
  obtain ⟨z, hz, hZz⟩ := exists_lt_leftLim_of_dropsBefore Z hbefore
    (pos_of_pathJump_pos Z hs) (hst.trans_le le_top) hs
  have ht1 : t < 1 := by
    by_contra! h
    have heq : t = 1 := top_unique h
    rw [heq, hZ1] at ht
    linarith [hZpos z hz.1 (hz.2.trans (hst.trans_le le_top))]
  have hstR : (s : ℝ) < t := hst
  have ht1R : (t : ℝ) < 1 := ht1
  let δ := min (ε / 4) (min (((t : ℝ) - s) / 2) ((1 - (t : ℝ)) / 2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδst : δ ≤ ((t : ℝ) - s) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ (1 - (t : ℝ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let a : unitInterval := ⟨(t : ℝ) - δ, ⟨by linarith [s.property.1], by linarith⟩⟩
  let b : unitInterval := ⟨(t : ℝ) + δ, ⟨by linarith [t.property.1], by linarith⟩⟩
  have hsa : s < a := show (s : ℝ) < (t : ℝ) - δ by linarith
  have hat : a < t := sub_lt_self _ hδ
  have htb : t < b := lt_add_of_pos_right _ hδ
  obtain ⟨r, hr, hZr⟩ := exists_lt_value_after_jump_return Z hbefore hlocal hst htb hs ht
    (fun y hy => ht.trans_le (hbar y hy).le)
  let M := cadlagWindowInf Z s a
  obtain ⟨p, hp, hZp⟩ := exists_eq_cadlagWindowInf Z hZ1 hZpos hjump hbefore
    (a := (s : ℝ)) (b := (a : ℝ)) ⟨s, le_rfl, hsa.le⟩
  have hM : Function.leftLim Z s < M := by
    change Function.leftLim Z s < cadlagWindowInf Z s a
    rw [← hZp]
    rcases (show s ≤ p from hp.1).lt_or_eq with hsp | rfl
    · exact hbar p ⟨hsp, hp.2.trans_lt hat⟩
    · exact sub_pos.mp hs
  let η := min (ε / 4) (min (M - Function.leftLim Z s) (Z t - Z r) / 3)
  have hη : 0 < η := lt_min (by positivity)
    (div_pos (lt_min (sub_pos.mpr hM) (sub_pos.mpr hZr)) (by norm_num))
  have hηε : η ≤ ε / 4 := min_le_left _ _
  have hηM : η ≤ (M - Function.leftLim Z s) / 3 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hηr : η ≤ (Z t - Z r) / 3 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  obtain ⟨σ, hσ⟩ := exists_jumpAligned hwalk
  have hmatch := (finite_jump_matching hσ {s} (by simpa using hs.ne')).2.1 s (by simp)
  have hpre := Metric.tendsto_nhds.mp hmatch.2.2.1 η hη
  have hjump' := hmatch.2.2.2.eventually (eventually_gt_nhds hs)
  filter_upwards [eventually_jumpAligned_close hσ hη, hpre, hjump',
    eventually_leafClock_close hclock hη] with n hn hpreₙ hj hclockₙ
  let w := x n
  have hw := tree_length_pos (hx n)
  obtain ⟨l, hl, hls, hWl, hletter⟩ := stepPath_jump_grid w (B n) (hB n) hw hj
  let j := ⌊(w.length : ℝ) * (σ n r : ℝ)⌋₊
  have hjw : j ≤ w.length := le_gridIndex w (σ n r)
  have hlj : l ≤ j := by
    have hsr : σ n s ≤ σ n r := (σ n).monotone (hst.trans hr.1).le
    have hmono := Nat.floor_mono
      (mul_le_mul_of_nonneg_left (show (σ n s : ℝ) ≤ σ n r from hsr) (Nat.cast_nonneg w.length))
    rw [hls, gridIndex_gridTime w hw hl] at hmono
    exact Nat.le_of_succ_le hmono
  have hdropp : (w.take j).sum < (w.take l).sum := by
    rw [hWl, Real.dist_eq] at hpreₙ
    have hrₙ := (abs_lt.mp (hn r).2).2
    change (↑(w.take j).sum : ℝ) / B n - Z r < η at hrₙ
    have hh := (abs_lt.mp hpreₙ).1
    have hdrop : ((w.take j).sum : ℝ) / B n < ((w.take l).sum : ℝ) / B n := by
      linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right (hB n)).mp hdrop
  obtain ⟨m, hlm, hmj, hsucc⟩ := exists_levelSuccessor_before (hx n).1 hlj hjw hdropp
  have hm := hmj.trans hjw
  let v := gridTime w m hm
  have hsm : σ n s ≤ v := by
    rw [hls]
    change ((l + 1 : ℕ) : ℝ) / w.length ≤ (m : ℝ) / w.length
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg w.length)
    exact_mod_cast (Nat.succ_le_of_lt hlm)
  have hmr : v ≤ σ n r := by
    change (m : ℝ) / w.length ≤ (σ n r : ℝ)
    apply (div_le_iff₀ (Nat.cast_pos.mpr hw)).mpr
    rw [mul_comm]
    exact (show (m : ℝ) ≤ j by exact_mod_cast hmj).trans
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (σ n r).property.1))
  let u := (σ n).symm v
  have hsu : s ≤ u := ((σ n).le_symm_apply).mpr hsm
  have hur : u ≤ r := ((σ n).symm_apply_le).mpr hmr
  have hau : a < u := by
    by_contra! hua
    have hvclose := (abs_lt.mp (hn u).2).1
    change -η < stepPath w (B n) (σ n u) - Z u at hvclose
    rw [show σ n u = v from (σ n).apply_symm_apply v,
      stepPath_gridTime w (B n) hw hm, hsucc.2.1, Int.cast_sub, Int.cast_one] at hvclose
    have hminu : M ≤ Z u := cadlagWindowInf_le Z ⟨hsu, hua⟩
    rw [hWl, Real.dist_eq] at hpreₙ
    have hh := (abs_lt.mp hpreₙ).2
    rw [sub_div] at hvclose
    linarith [div_pos (one_pos : (0 : ℝ) < 1) (hB n)]
  have hstart : dist (excursionLeafTime w ⌊(w.length : ℝ) * (σ n s : ℝ)⌋₊)
      (σ n s) < η := hclockₙ (σ n s)
  rw [hls, gridIndex_gridTime w hw hl, leafTime_eq_succ_of_not_leaf hl hletter, ← hls] at hstart
  have hend : dist (excursionLeafTime w ⌊(w.length : ℝ) * (v : ℝ)⌋₊) v < η :=
    hclockₙ v
  rw [gridIndex_gridTime w hw hm] at hend
  have hstart' : dist s (excursionLeafTime w l) < ε := by
    have htime : dist s (σ n s) < η := by
      simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using (hn s).1
    have hd := dist_triangle s (σ n s) (excursionLeafTime w l)
    rw [dist_comm (σ n s)] at hd
    linarith
  have hend' : dist t (excursionLeafTime w m) < ε := by
    have htime := abs_lt.mp (hn u).1
    change -(η) < (σ n u : ℝ) - (u : ℝ) ∧ (σ n u : ℝ) - (u : ℝ) < η at htime
    rw [show σ n u = v from (σ n).apply_symm_apply v] at htime
    have hal : (t : ℝ) - δ < (u : ℝ) := hau
    have hbl : (u : ℝ) < (t : ℝ) + δ := hur.trans_lt hr.2
    have hdv : dist t v < δ + η := by
      change |(t : ℝ) - (v : ℝ)| < δ + η
      exact abs_lt.mpr ⟨by linarith [htime.2], by linarith [htime.1]⟩
    have hd := dist_triangle t v (excursionLeafTime w m)
    rw [dist_comm v] at hd
    linarith
  exact ⟨(excursionLeafTime w l, excursionLeafTime w m),
    ⟨l, m, hlm, hm, hsucc, Or.inl rfl⟩, max_lt hstart' hend'⟩

/-- Forward approximation of every jump-generated chord by discrete successor chords along the
full sequence, without H0 ([Kortchemski2014], Lemmas 3.6 and 3.7). A jump chord is approximated
through matched jump endpoints, moving-window estimates and the uniform leaf clock. A diagonal
pair is approximated by single-leaf chords, whose width tends to zero because the uniform leaf
clock forces the total leaf count to infinity. -/
theorem approximatesRelation_walkChordRelation_jump
    (Z : D 1 ℝ) (x : ℕ → List ℤ) (B : ℕ → ℝ)
    (hx : ∀ n, IsTreeExcursion (x n))
    (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 Z))
    (hclock : UniformLeafClock x)
    (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z) :
    ApproximatesRelation (jumpCadlagChordRelation Z) (fun n => walkChordRelation (x n)) := by
  intro p hp ε hε
  rcases p with ⟨s, t⟩
  change s = t ∨ (0 < pathJump Z s ∧ IsFirstReturn Z s t) ∨
    (0 < pathJump Z t ∧ IsFirstReturn Z t s) at hp
  rcases hp with rfl | ⟨hj, hfr⟩ | ⟨hj, hfr⟩
  · exact approximates_diagonal hclock s hε
  · exact approximates_ordered_jump Z x B hx hB hwalk hclock hZ1 hZpos hjump
      hbefore hlocal hj hfr hε
  · filter_upwards [approximates_ordered_jump Z x B hx hB hwalk hclock hZ1 hZpos hjump
      hbefore hlocal hj hfr hε] with n hn
    obtain ⟨⟨v, u⟩, hq, hd⟩ := hn
    have hdist := max_lt_iff.mp hd
    exact ⟨(u, v), (walkChordRelation_symm _).mp hq, max_lt hdist.2 hdist.1⟩

/-- Forward approximation of every càdlàg target chord by discrete successor chords along the full
sequence. It follows from `approximatesRelation_walkChordRelation_jump`,
`closure_jumpCadlagChordRelation` and `ApproximatesRelation.mono_of_subset_closure`; H0 enters
only through the density step. -/
theorem approximatesRelation_walkChordRelation
    (Z : D 1 ℝ) (x : ℕ → List ℤ) (B : ℕ → ℝ)
    (hx : ∀ n, IsTreeExcursion (x n))
    (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 Z))
    (hclock : UniformLeafClock x)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hdense : DenseJumpTimes Z)
    (hmin : DistinctIntervalMinima Z)
    (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z) :
    ApproximatesRelation (cadlagChordRelation Z) (fun n => walkChordRelation (x n)) := by
  apply (approximatesRelation_walkChordRelation_jump Z x B hx hB hwalk hclock
    hZ1 hZpos hjump hbefore hlocal).mono_of_subset_closure
  rw [closure_jumpCadlagChordRelation Z hZ0 hZ1 hZpos hjump hdense hmin hafter hbefore hlocal]

private theorem firstReturn_of_walkSuccessors
    (Z : D 1 ℝ) (x : ℕ → List ℤ) (B : ℕ → ℝ)
    (hx : ∀ n, IsTreeExcursion (x n)) (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 Z))
    (hclock : UniformLeafClock x)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hmin : DistinctIntervalMinima Z) (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z) (hlocal : JumpsBeforeLocalMinimum Z)
    (l m : ℕ → ℕ) (hlm : ∀ n, l n < m n) (hm : ∀ n, m n ≤ (x n).length)
    (hsucc : ∀ n, IsLevelSuccessor (x n) (l n) (m n))
    {s t : unitInterval} (hst : s < t)
    (hs : Tendsto (fun n => excursionLeafTime (x n) (l n)) atTop (𝓝 s))
    (ht : Tendsto (fun n => excursionLeafTime (x n) (m n)) atTop (𝓝 t)) :
    IsFirstReturn Z s t := by
  let w := fun n => stepPath (x n) (B n)
  let a := fun n => gridTime (x n) (l n) ((hlm n).le.trans (hm n))
  let b := fun n => gridTime (x n) (m n) (hm n)
  have ha : Tendsto a atTop (𝓝 s) := tendsto_gridTime_of_leafTime hx hclock _ hs
  have hb : Tendsto b atTop (𝓝 t) := tendsto_gridTime_of_leafTime hx hclock _ ht
  obtain ⟨σ, hσ⟩ := exists_jumpAligned hwalk
  have haσ := jumpAligned_tendsto_comp_symm hσ ha
  have hbσ := jumpAligned_tendsto_comp_symm hσ hb
  have hwindow (r : unitInterval) (hr : r ∈ Ioo s t) :
      ∀ᶠ n in atTop, w n (b n) ≤ w n (σ n r) := by
    filter_upwards [haσ.eventually (Iio_mem_nhds hr.1),
      hbσ.eventually (Ioi_mem_nhds hr.2)] with n hn₁ hn₂
    have hn₁' : a n ≤ σ n r := ((σ n).symm_apply_le).mp hn₁.le
    have hn₂' : σ n r ≤ b n := ((σ n).le_symm_apply).mp hn₂.le
    have horder {u v : unitInterval} (huv : u ≤ v) :
        ⌊((x n).length : ℝ) * (u : ℝ)⌋₊ ≤ ⌊((x n).length : ℝ) * (v : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg _))
    have h₁ := horder hn₁'
    have h₂ := horder hn₂'
    dsimp only [a] at h₁
    dsimp only [b] at h₂
    rw [gridIndex_gridTime _ (tree_length_pos (hx n))] at h₁ h₂
    dsimp only [w, b]
    rw [stepPath_gridTime _ _ (tree_length_pos (hx n)) (hm n)]
    change ((x n).take (m n)).sum / (B n : ℝ) ≤
      (((x n).take ⌊((x n).length : ℝ) * (σ n r : ℝ)⌋₊).sum : ℝ) / B n
    apply (div_le_div_iff_of_pos_right (hB n)).mpr
    exact_mod_cast prefix_ge_of_levelSuccessor (hx n).1 (hm n) (hsucc n) h₁ h₂
  have hlow (r : unitInterval) (hr : r ∈ Ioo s t) : Function.leftLim Z t ≤ Z r := by
    by_contra! h
    obtain ⟨q, hrq, hq⟩ := exists_between h
    obtain ⟨n, h₁, h₂, h₃⟩ :=
      (hwindow r hr |>.and (((jumpAligned_tendsto_value hσ r).eventually
        (eventually_lt_nhds hrq)).and
        (eventually_lt_of_jumpAligned hσ hb hq (hq.trans_le (hjump t))))).exists
    exact (h₃.not_ge (h₁.trans h₂.le))
  have htEq : Function.leftLim Z t = Z t := by
    rcases (show t ≤ 1 from le_top).lt_or_eq with ht1 | rfl
    · apply le_antisymm (hjump t)
      by_contra! h
      obtain ⟨r, hr, hZr⟩ := exists_lt_leftLim_of_dropsBefore Z hbefore hst ht1 (sub_pos.mpr h)
      exact (hlow r hr).not_gt hZr
    · exact cadlag_leftLim_one_eq Z hZ1 hZpos hjump
  have hvalue := jumpAligned_tendsto_at hσ hb (continuousAt_of_cadlag_leftLim_eq Z t htEq)
  have hstart : Tendsto (fun n => w n (a n)) atTop (𝓝 (Z t)) := by
    have hadd := hvalue.add (tendsto_one_div_of_tree_approx Z x B hx hwalk hZ1)
    rw [add_zero] at hadd
    apply hadd.congr
    intro n
    dsimp only [w, a, b]
    rw [stepPath_gridTime _ _ (tree_length_pos (hx n)),
      stepPath_gridTime _ _ (tree_length_pos (hx n)), (hsucc n).2.1,
      Int.cast_sub, Int.cast_one]
    ring
  have hbound : ∀ r ∈ Ioo s t, Z t ≤ Z r := by
    intro r hr
    simpa only [htEq] using hlow r hr
  apply firstReturn_of_leftLevel_le Z hZ0 hZpos hjump hmin hbefore hlocal hst ?_ hbound
  rcases jumpAligned_leftLim_or_value hσ ha hstart with h | h
  · exact h
  · by_contra! heq
    have hj : 0 < pathJump Z s := by
      apply sub_pos.mpr
      exact lt_of_le_of_ne (hjump s) (fun hsEq => heq (h.trans hsEq.symm))
    obtain ⟨r, hr, hZr⟩ := exists_lt_value_of_dropsAfter Z hafter
      (pos_of_pathJump_pos Z hj) hst hj
    exact (hbound r hr).not_gt (hZr.trans_eq h.symm)

/-- Reverse inclusion: every subsequential limit of discrete successor chords, in either
orientation, belongs to the càdlàg target ([Kortchemski2014], Lemma 3.8). Collapsing endpoints
give diagonal pairs, and the target is symmetric. Otherwise the proof transports moving windows
by J1 time changes, uses H3 at the terminal time, and splits at the initial time into jump and
no-jump cases using H1, H2 and H4. H0 is not required. -/
theorem limitRelation_walkChordRelation_subset
    (Z : D 1 ℝ) (x : ℕ → List ℤ) (B : ℕ → ℝ)
    (hx : ∀ n, IsTreeExcursion (x n))
    (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 Z))
    (hclock : UniformLeafClock x)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hmin : DistinctIntervalMinima Z)
    (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z) :
    limitRelation (fun n => walkChordRelation (x n)) ⊆ cadlagChordRelation Z := by
  rintro ⟨s, t⟩ ⟨φ, hφ, q, hq, htend⟩
  have hsort (n : ℕ) :
      ∃ l m : ℕ, l < m ∧ m ≤ (x (φ n)).length ∧ IsLevelSuccessor (x (φ n)) l m ∧
        min (q n).1 (q n).2 = excursionLeafTime (x (φ n)) l ∧
        max (q n).1 (q n).2 = excursionLeafTime (x (φ n)) m := by
    obtain ⟨l, m, hlm, hm, hsucc, h | h⟩ := hq n
    all_goals
      have hle := excursionLeafTime_mono (x (φ n)) hlm.le
      refine ⟨l, m, hlm, hm, hsucc, ?_⟩
      rw [h]
      simp [min_eq_left hle, min_eq_right hle, max_eq_left hle, max_eq_right hle]
  choose l m hlm hm hsucc hl hmr using hsort
  have hlow : Tendsto (fun n => excursionLeafTime (x (φ n)) (l n)) atTop (𝓝 (min s t)) :=
    (htend.fst_nhds.min htend.snd_nhds).congr hl
  have hhigh : Tendsto (fun n => excursionLeafTime (x (φ n)) (m n)) atTop (𝓝 (max s t)) :=
    (htend.fst_nhds.max htend.snd_nhds).congr hmr
  rcases lt_trichotomy s t with hst | rfl | hts
  · right
    left
    rw [min_eq_left hst.le] at hlow
    rw [max_eq_right hst.le] at hhigh
    exact firstReturn_of_walkSuccessors Z (x ∘ φ) (B ∘ φ) (fun n => hx (φ n))
      (fun n => hB (φ n)) (hwalk.comp hφ.tendsto_atTop) (hclock.comp hφ.tendsto_atTop)
      hZ0 hZ1 hZpos hjump hmin hafter hbefore hlocal l m hlm hm hsucc hst hlow hhigh
  · exact cadlagChordRelation_refl Z s
  · right
    right
    rw [min_eq_right hts.le] at hlow
    rw [max_eq_left hts.le] at hhigh
    exact firstReturn_of_walkSuccessors Z (x ∘ φ) (B ∘ φ) (fun n => hx (φ n))
      (fun n => hB (φ n)) (hwalk.comp hφ.tendsto_atTop) (hclock.comp hφ.tendsto_atTop)
      hZ0 hZ1 hZpos hjump hmin hafter hbefore hlocal l m hlm hm hsucc hts hlow hhigh

/-- Deterministic form of Proposition 3.5 of [Kortchemski2014] for the successor-form coding: the
compact codings of the discrete successor relations converge in the Hausdorff topology to the
càdlàg compact coding. It is the immediate two-sided consequence of forward approximation and
reverse inclusion through `tendsto_codedCompactsOfRelation`, not a maximality argument. -/
theorem tendsto_walkCompacts
    (Z : D 1 ℝ) (x : ℕ → List ℤ) (B : ℕ → ℝ)
    (hx : ∀ n, IsTreeExcursion (x n))
    (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 Z))
    (hclock : UniformLeafClock x)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hdense : DenseJumpTimes Z)
    (hmin : DistinctIntervalMinima Z)
    (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z) :
    Tendsto (fun n => walkCompacts (x n)) atTop (𝓝 (cadlagCompacts Z)) := by
  exact tendsto_codedCompactsOfRelation _ _
    (approximatesRelation_walkChordRelation Z x B hx hB hwalk hclock
      hZ0 hZ1 hZpos hjump hdense hmin hafter hbefore hlocal)
    (limitRelation_walkChordRelation_subset Z x B hx hB hwalk hclock
      hZ0 hZ1 hZpos hjump hmin hafter hbefore hlocal)

end

end BGW.Laminations
