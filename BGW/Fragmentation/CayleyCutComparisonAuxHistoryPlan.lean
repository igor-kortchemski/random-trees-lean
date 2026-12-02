/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.CayleyCutComparisonAuxHistoryFirst
import BGW.Fragmentation.CayleyCutComparisonAuxGraph
import BGW.Fragmentation.CayleyCutComparisonAuxHistoryRace

/-! Prescribed finite races for a recursive cut history. -/

@[expose] public section

namespace BGW.Fragmentation

open MeasureTheory ProbabilityTheory BGW.Probability
open CayleyCutComparisonAux.HistoryRace
open scoped ENNReal BigOperators

noncomputable section

private abbrev Label (n : ℕ) := CayleyClockLabel n

private def supported {n : ℕ} (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) :
    Label n → Prop
  | .inl edge => edge ∈ G.edgeSet ∧ ∀ u ∈ edge, u ∈ V
  | .inr x => x ∈ V

open scoped Classical in
private def active {n : ℕ} (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (x : Fin n) :
    Finset (Label n) :=
  insert (.inr x)
    ((G.induce (V : Set (Fin n))).spanningCoe.edgeFinset.map ⟨Sum.inl, Sum.inl_injective⟩)

private theorem active_stop {n : ℕ} (G : SimpleGraph (Fin n)) (V : Finset (Fin n))
    (x : Fin n) : Sum.inr x ∈ active G V x := by simp [active]

private theorem mem_active_stop {n : ℕ} (G : SimpleGraph (Fin n)) (V : Finset (Fin n))
    (x y : Fin n) : Sum.inr y ∈ active G V x ↔ y = x := by
  simp [active]

private theorem mem_active_edge {n : ℕ} (G : SimpleGraph (Fin n)) (V : Finset (Fin n))
    (x : Fin n) (edge : Sym2 (Fin n)) :
    Sum.inl edge ∈ active G V x ↔ supported G V (.inl edge) := by
  classical
  induction edge using Sym2.ind with
  | h u v =>
    simp only [active, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
      Sum.inl_ne_inr, false_or, Sum.inl.injEq, exists_eq_right, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, supported, Sym2.mem_iff]
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨p, q, he, hp, hq⟩
      change p.val = u at hp
      change q.val = v at hq
      refine ⟨?_, fun z hz => ?_⟩
      · change G.Adj p.val q.val at he
        rwa [hp, hq] at he
      · rcases hz with rfl | rfl
        · exact hp ▸ p.property
        · exact hq ▸ q.property
    · rintro ⟨h, hm⟩
      exact ⟨⟨u, hm u (Or.inl rfl)⟩, ⟨v, hm v (Or.inr rfl)⟩, h, rfl, rfl⟩

private theorem active_card {n : ℕ} {G : SimpleGraph (Fin n)} {V : Finset (Fin n)}
    (x : Fin n) (hV : (G.induce (V : Set (Fin n))).IsTree) :
    (active G V x).card = V.card := by
  classical
  have hn : Sum.inr x ∉ (G.induce (V : Set (Fin n))).spanningCoe.edgeFinset.map
      (⟨Sum.inl, Sum.inl_injective⟩ : Sym2 (Fin n) ↪ Label n) := by simp
  unfold active
  rw [Finset.card_insert_of_notMem hn, Finset.card_map, SimpleGraph.card_edgeFinset_map]
  have hc : Fintype.card (V : Set (Fin n)) = V.card :=
    (Fintype.card_congr (Equiv.refl _ : (V : Set (Fin n)) ≃ ↥V)).trans (Fintype.card_coe V)
  exact hV.card_edgeFinset.trans hc

private theorem supported_mono {n : ℕ} {G : SimpleGraph (Fin n)} {U V : Finset (Fin n)}
    (h : U ⊆ V) (l : Label n) (hl : supported G U l) : supported G V l := by
  cases l with
  | inl e => exact ⟨hl.1, fun u hu => h (hl.2 u hu)⟩
  | inr x => exact h hl

private theorem supported_disjoint {n : ℕ} {G : SimpleGraph (Fin n)} {U V : Finset (Fin n)}
    (hd : Disjoint U V) (l : Label n) (hu : supported G U l) (hv : supported G V l) :
    False := by
  cases l with
  | inl e =>
    induction e using Sym2.ind with
    | h a b =>
      exact Finset.disjoint_left.mp hd (hu.2 a (by simp)) (hv.2 a (by simp))
  | inr x => exact Finset.disjoint_left.mp hd hu hv

private theorem active_supported {n : ℕ} {G : SimpleGraph (Fin n)} {V : Finset (Fin n)}
    {x : Fin n} (hx : x ∈ V) (l : Label n) (h : l ∈ active G V x) : supported G V l := by
  cases l with
  | inl e => exact (mem_active_edge _ _ _ _).mp h
  | inr y => exact ((mem_active_stop _ _ _ _).mp h).symm ▸ hx

private abbrev cutEdge {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} (f : FirstCallHistory s) (j : Fin s.q) : Sym2 (Fin n) :=
  s((f.blocks.detachedRoot j).val, (f.attachment j).val)

private abbrev inSuffix {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) (j : Fin (s.q + 1)) (v : Fin n) : Prop :=
  ∃ l : Fin (s.q + 1), j ≤ l ∧ v ∈ (s.blocks l).vertices

open scoped Classical in
private def suffix {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) (j : Fin (s.q + 1)) : Finset (Fin n) :=
  V.filter (inSuffix s j)

private theorem mem_suffix {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} {j : Fin (s.q + 1)} {v : Fin n} :
    v ∈ suffix s j ↔ inSuffix s j v := by
  unfold suffix
  exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨(s.cover _).mpr
    (h.imp fun _ hl => hl.2), h⟩⟩

private theorem suffix_mono {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} {i j : Fin (s.q + 1)} (h : i ≤ j) :
    suffix s j ⊆ suffix s i := by
  intro v hv
  obtain ⟨l, hl, hmem⟩ := mem_suffix.mp hv
  exact mem_suffix.mpr ⟨l, h.trans hl, hmem⟩

private theorem neq_suffix_of_detached {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} (j : Fin s.q) :
    Disjoint (suffix s j.succ) (s.blocks j.castSucc).vertices := by
  apply Finset.disjoint_left.mpr
  intro v hv hd
  obtain ⟨l, hle, hm⟩ := mem_suffix.mp hv
  have hne : l ≠ j.castSucc := fun h => Nat.not_succ_le_self _ (h ▸ hle)
  exact Finset.disjoint_left.mp (s.disjoint hne) hm hd

private theorem suffix_pivot_mem {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) (j : Fin (s.q + 1)) : x.val ∈ suffix s j :=
  mem_suffix.mpr ⟨Fin.last s.q, Fin.le_last _, s.terminal_mem⟩

private theorem cut_edge_supported {n : ℕ} {G : SimpleGraph (Fin n)}
    {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x} {f : FirstCallHistory s}
    (hfg : f.input.val = G.comap Subtype.val) (hf : f.Valid) (j : Fin s.q) :
    supported G (suffix s j.castSucc) (.inl (cutEdge f j)) := by
  have he := hf.2.2.1 j
  rw [hfg] at he
  refine ⟨he, fun v h => ?_⟩
  rcases Sym2.mem_iff.mp h with rfl | rfl
  · exact mem_suffix.mpr ⟨_, le_rfl, (f.blocks.detachedRoot j).property⟩
  · obtain ⟨l, hl, hm⟩ := hf.2.1 j
    exact mem_suffix.mpr ⟨l, (Nat.le_succ j.val).trans hl, hm⟩

private theorem cut_edge_not_supported {n : ℕ} {G : SimpleGraph (Fin n)}
    {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x} {f : FirstCallHistory s}
    (hf : f.Valid) (j : Fin s.q) :
    ¬supported G (suffix s j.succ) (.inl (cutEdge f j)) ∧
      ¬supported G (s.blocks j.castSucc).vertices (.inl (cutEdge f j)) := by
  obtain ⟨l, hl, hm⟩ := hf.2.1 j
  constructor
  · intro h
    exact Finset.disjoint_left.mp (neq_suffix_of_detached j)
      (h.2 _ (by simp)) (f.blocks.detachedRoot j).property
  · intro h
    exact Finset.disjoint_left.mp (neq_suffix_of_detached j)
      (mem_suffix.mpr ⟨l, hl, hm⟩) (h.2 _ (by simp))

private def initialResidual {n : ℕ} (edge : Sym2 (Fin n) → ℝ) (stop : Fin n → ℝ)
    (a : ℝ) : Label n → ℝ
  | .inl e => edge e - a
  | .inr y => stop y

private def cursorResidual {n : ℕ} (edge : Sym2 (Fin n) → ℝ) (stop : Fin n → ℝ)
    (x : Fin n) (a t : ℝ) : Label n → ℝ
  | .inl e => edge e - t
  | .inr y => if y = x then a + stop x - t else stop y

private theorem cursorResidual_initial {n : ℕ} (edge : Sym2 (Fin n) → ℝ)
    (stop : Fin n → ℝ) (x : Fin n) (a : ℝ) :
    cursorResidual edge stop x a a = initialResidual edge stop a := by
  ext l
  cases l with
  | inl e => rfl
  | inr y => by_cases h : y = x <;> simp [cursorResidual, initialResidual, h]

private theorem cursorResidual_after {n : ℕ} {G : SimpleGraph (Fin n)} {V : Finset (Fin n)}
    {x : Fin n} {e : Sym2 (Fin n)} (hw : Sum.inl e ∈ active G V x)
    (edge : Sym2 (Fin n) → ℝ) (stop : Fin n → ℝ) (a t : ℝ) (l : Label n)
    (hl : supported G V l) (hne : l ≠ Sum.inl e) :
    afterRace ⟨active G V x, ⟨Sum.inl e, hw⟩⟩ (cursorResidual edge stop x a t) l =
      cursorResidual edge stop x a (edge e) l := by
  cases l with
  | inl b =>
    rw [afterRace_of_mem _ _ ((mem_active_edge _ _ _ _).mpr hl) hne]
    dsimp [cursorResidual]
    ring
  | inr y =>
    by_cases h : y = x
    · subst y
      rw [afterRace_of_mem _ _ (active_stop _ _ _) hne]
      simp only [cursorResidual, ite_true]
      ring
    · have hnot : Sum.inr y ∉ active G V x := fun hy =>
        h ((mem_active_stop _ _ _ _).mp hy)
      rw [afterRace_of_not_mem _ _ hnot]
      simp [cursorResidual, h]

private def CutWins {n : ℕ} {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x}
    (f : FirstCallHistory s) (j : Fin s.q) (edge : Sym2 (Fin n) → ℝ)
    (stopTime : ℝ) : Prop :=
  edge (cutEdge f j) < stopTime ∧
    ∀ u v : V, f.input.val.Adj u v → inSuffix s j.castSucc u.val →
      inSuffix s j.castSucc v.val → cutEdge f j ≠ s(u.val, v.val) →
        edge (cutEdge f j) < edge s(u.val, v.val)

private def StopWins {n : ℕ} {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x}
    (f : FirstCallHistory s) (edge : Sym2 (Fin n) → ℝ) (stopTime : ℝ) : Prop :=
  ∀ u v : V, f.input.val.Adj u v → u.val ∈ (s.blocks (Fin.last s.q)).vertices →
    v.val ∈ (s.blocks (Fin.last s.q)).vertices → stopTime < edge s(u.val, v.val)

private theorem win_cut_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x} {f : FirstCallHistory s}
    (hfg : f.input.val = G.comap Subtype.val) (j : Fin s.q)
    (w : active G (suffix s j.castSucc) x.val) (hw : w.val = .inl (cutEdge f j))
    (edge : Sym2 (Fin n) → ℝ) (stop : Fin n → ℝ) (a t : ℝ) :
    (fun l : active G (suffix s j.castSucc) x.val =>
      cursorResidual edge stop x.val a t l.val) ∈ clockWins w ↔
      CutWins f j edge (a + stop x.val) := by
  constructor
  · intro h
    let sw : active G (suffix s j.castSucc) x.val :=
      ⟨.inr x.val, active_stop _ _ _⟩
    have hs := h sw (fun he => by simpa [sw, hw] using congrArg Subtype.val he)
    change cursorResidual edge stop x.val a t w.val <
      cursorResidual edge stop x.val a t (.inr x.val) at hs
    rw [hw] at hs
    simp only [cursorResidual, ite_true, sub_lt_sub_iff_right] at hs
    refine ⟨hs, fun u v he hu hv hne => ?_⟩
    have hg : G.Adj u.val v.val := by rwa [hfg] at he
    let ew : active G (suffix s j.castSucc) x.val :=
      ⟨.inl s(u.val, v.val), (mem_active_edge _ _ _ _).mpr ⟨hg, fun z hz => by
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact mem_suffix.mpr hu
        · exact mem_suffix.mpr hv⟩⟩
    have hn : ew ≠ w := fun he => hne
      ((Sum.inl_injective (hw.symm.trans (congrArg Subtype.val he).symm)))
    have hh := h ew hn
    change cursorResidual edge stop x.val a t w.val <
      cursorResidual edge stop x.val a t (.inl s(u.val, v.val)) at hh
    rwa [hw, cursorResidual, cursorResidual, sub_lt_sub_iff_right] at hh
  · intro h l hne
    change cursorResidual edge stop x.val a t w.val < cursorResidual edge stop x.val a t l.val
    rw [hw]
    cases hl : l.val with
    | inr y =>
      have hy : y = x.val := (mem_active_stop _ _ _ _).mp (hl ▸ l.property)
      subst y
      simpa only [cursorResidual, ite_true, sub_lt_sub_iff_right] using h.1
    | inl e =>
      induction e using Sym2.ind with
      | h u v =>
        have he := (mem_active_edge _ _ _ _).mp (hl ▸ l.property)
        let u' : V := ⟨u, Finset.filter_subset _ _ (he.2 u (by simp))⟩
        let v' : V := ⟨v, Finset.filter_subset _ _ (he.2 v (by simp))⟩
        have hg : f.input.val.Adj u' v' := by rw [hfg]; exact he.1
        have hne' : cutEdge f j ≠ s(u, v) := fun h =>
          hne (Subtype.ext (hl.trans ((congrArg Sum.inl h).symm.trans hw.symm)))
        exact sub_lt_sub_right (h.2 u' v' hg
          (mem_suffix.mp (he.2 u (by simp))) (mem_suffix.mp (he.2 v (by simp))) hne') _

private theorem mem_suffix_last {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} {u : Fin n} :
    u ∈ suffix s (Fin.last s.q) ↔ u ∈ (s.blocks (Fin.last s.q)).vertices := by
  rw [mem_suffix]
  exact ⟨fun ⟨l, hl, hmem⟩ => le_antisymm (Fin.le_last _) hl ▸ hmem,
    fun h => ⟨_, le_rfl, h⟩⟩

private theorem win_stop_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x} {f : FirstCallHistory s}
    (hfg : f.input.val = G.comap Subtype.val)
    (edge : Sym2 (Fin n) → ℝ) (stop : Fin n → ℝ) (a t : ℝ) :
    (fun l : active G (suffix s (Fin.last s.q)) x.val =>
      cursorResidual edge stop x.val a t l.val) ∈ clockWins ⟨.inr x.val, active_stop _ _ _⟩ ↔
      StopWins f edge (a + stop x.val) := by
  constructor
  · intro h u v he hu hv
    have hg : G.Adj u.val v.val := by rwa [hfg] at he
    let ew : active G (suffix s (Fin.last s.q)) x.val :=
      ⟨.inl s(u.val, v.val), (mem_active_edge _ _ _ _).mpr ⟨hg, fun z hz => by
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact mem_suffix_last.mpr hu
        · exact mem_suffix_last.mpr hv⟩⟩
    have hh := h ew (fun heq => Sum.inl_ne_inr (congrArg Subtype.val heq))
    change cursorResidual edge stop x.val a t (.inr x.val) <
      cursorResidual edge stop x.val a t (.inl s(u.val, v.val)) at hh
    simpa only [cursorResidual, ite_true, sub_lt_sub_iff_right] using hh
  · intro h l hne
    change cursorResidual edge stop x.val a t (.inr x.val) <
      cursorResidual edge stop x.val a t l.val
    cases hl : l.val with
    | inr y =>
      exact (hne (Subtype.ext (hl.trans (congrArg Sum.inr
        ((mem_active_stop _ _ _ _).mp (hl ▸ l.property)))))).elim
    | inl e =>
      induction e using Sym2.ind with
      | h u v =>
        have he := (mem_active_edge _ _ _ _).mp (hl ▸ l.property)
        let u' : V := ⟨u, Finset.filter_subset _ _ (he.2 u (by simp))⟩
        let v' : V := ⟨v, Finset.filter_subset _ _ (he.2 v (by simp))⟩
        have hg : f.input.val.Adj u' v' := by rw [hfg]; exact he.1
        have hh := h u' v' hg
          (mem_suffix_last.mp (he.2 u (by simp))) (mem_suffix_last.mp (he.2 v (by simp)))
        simpa only [cursorResidual, ite_true, sub_lt_sub_iff_right] using hh

private def PlanOK {n : ℕ} (G : SimpleGraph (Fin n)) (V : Finset (Fin n))
    (rs : List (Race (L := Label n))) : Prop :=
  (∀ a ∈ rs, ∀ l ∈ a.1, supported G V l) ∧ rs.Pairwise (fun a b => a.2.val ∉ b.1)

private abbrev planWeight {n : ℕ} (rs : List (Race (L := Label n))) : ℝ≥0∞ :=
  (rs.map fun a => (a.1.card : ℝ≥0∞)⁻¹).prod

private def pendingEdges {n : ℕ} (G : SimpleGraph (Fin n))
    (V : Finset (Fin n)) (edge : Sym2 (Fin n) → ℝ) (a : ℝ) : Prop :=
  ∀ e, supported G V (.inl e) → a < edge e

private def SuffixConstraints {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} (f : FirstCallHistory s)
    (children : Fin s.q → Option (RawCallHistory n))
    (i : Fin (s.q + 1)) (edge : Sym2 (Fin n) → ℝ) (stop : Fin n → ℝ) (a : ℝ) : Prop :=
  (∀ j : Fin s.q, i.val ≤ j.val →
    CutWins f j edge (a + stop x.val) ∧
      (children j).elim True (fun child => child.ClockedBy edge stop (edge (cutEdge f j)))) ∧
    StopWins f edge (a + stop x.val)

private def suffixWeight {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) (children : Fin s.q → Option (RawCallHistory n))
    (i : Fin (s.q + 1)) : ℝ≥0∞ :=
  (∏ j ∈ Finset.univ.filter (fun j : Fin (s.q + 1) => i ≤ j),
    (suffixSize s j : ℝ≥0∞)⁻¹) *
    ∏ j ∈ Finset.univ.filter (fun j : Fin s.q => i.val ≤ j.val),
      ((children j).map rawProcessWeight).getD 1

private theorem prod_tail {m : ℕ} (i : Fin m) (w : Fin m → ℝ≥0∞) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin m => i.val ≤ j.val), w j) =
      w i * ∏ j ∈ Finset.univ.filter (fun j : Fin m => i.val + 1 ≤ j.val), w j := by
  classical
  have he : Finset.univ.filter (fun j : Fin m => i.val ≤ j.val) =
      insert i (Finset.univ.filter (fun j : Fin m => i.val + 1 ≤ j.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases h' : i.val = j.val
      · exact Or.inl (Fin.ext h'.symm)
      · exact Or.inr (by omega)
    · rintro (rfl | h)
      · exact le_rfl
      · omega
  rw [he, Finset.prod_insert]
  simp

private theorem pending_detached {n : ℕ} {G : SimpleGraph (Fin n)}
    {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x} {f : FirstCallHistory s}
    (hfg : f.input.val = G.comap Subtype.val) (hf : f.Valid) (j : Fin s.q)
    {edge : Sym2 (Fin n) → ℝ} {stopTime : ℝ} (h : CutWins f j edge stopTime) :
    pendingEdges G (s.blocks j.castSucc).vertices edge (edge (cutEdge f j)) := by
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    have hu := he.2 u (by simp)
    have hv := he.2 v (by simp)
    let u' : V := ⟨u, (s.cover _).mpr ⟨_, hu⟩⟩
    let v' : V := ⟨v, (s.cover _).mpr ⟨_, hv⟩⟩
    have hg : f.input.val.Adj u' v' := by rw [hfg]; exact he.1
    exact h.2 u' v' hg ⟨_, le_rfl, hu⟩ ⟨_, le_rfl, hv⟩
      (fun heq => (cut_edge_not_supported (G := G) hf j).2 (heq.symm ▸ he))

private theorem plan_suffix {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x} {f : FirstCallHistory s}
    (hfg : f.input.val = G.comap Subtype.val) (hf : f.Valid)
    (children : Fin s.q → Option (RawCallHistory n)) (K : Fin s.q → List (Race (L := Label n)))
    (hK : ∀ j, PlanOK G (s.blocks j.castSucc).vertices (K j) ∧
      planWeight (K j) = ((children j).map rawProcessWeight).getD 1 ∧
      ∀ edge stop a, pendingEdges G (s.blocks j.castSucc).vertices edge a →
        (initialResidual edge stop a ∈ recipeSet (K j) ↔
          (children j).elim True (fun child => child.ClockedBy edge stop a)))
    (i : Fin (s.q + 1)) :
    ∃ rs : List (Race (L := Label n)), PlanOK G (suffix s i) rs ∧
      planWeight rs = suffixWeight s children i ∧
      ∀ edge stop a t, cursorResidual edge stop x.val a t ∈ recipeSet rs ↔
        SuffixConstraints f children i edge stop a := by
  classical
  induction hdist : s.q - i.val using Nat.strongRecOn generalizing i with
  | ind m ih =>
    have hcard : (active G (suffix s i) x.val).card = suffixSize s i :=
      (active_card _ (CayleyCutComparisonAux.historySuffixTree hG hfg hf i).1).trans
        (CayleyCutComparisonAux.historySuffixTree hG hfg hf i).2
    by_cases hlast : i = Fin.last s.q
    · subst i
      let a : Race (L := Label n) :=
        ⟨active G (suffix s (Fin.last s.q)) x.val, ⟨.inr x.val, active_stop _ _ _⟩⟩
      refine ⟨[a], ⟨?_, List.pairwise_singleton _ _⟩, ?_, ?_⟩
      · intro b hb l hl
        simp only [List.mem_singleton] at hb
        subst b
        exact active_supported (suffix_pivot_mem _ _) _ hl
      · have hlast_filter : Finset.univ.filter (fun j : Fin (s.q + 1) => Fin.last s.q ≤ j) =
            {Fin.last s.q} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => le_antisymm (Fin.le_last _) h, fun h => h ▸ le_rfl⟩
        have hnone : Finset.univ.filter (fun j : Fin s.q => s.q ≤ j.val) = ∅ :=
          Finset.filter_eq_empty_iff.mpr (fun j _ => Nat.not_le_of_lt j.isLt)
        change ((↑(active G (suffix s (Fin.last s.q)) x.val).card : ℝ≥0∞)⁻¹ * 1) = _
        rw [hcard]
        simp only [suffixWeight, hlast_filter, Finset.prod_singleton, Fin.val_last, hnone,
          Finset.prod_empty, mul_one]
      · intro edge stop a₀ t
        change (_ ∧ afterRace a (cursorResidual edge stop x.val a₀ t) ∈ (Set.univ : Set _)) ↔ _
        simp only [Set.mem_univ, and_true]
        rw [win_stop_iff hfg]
        exact ⟨fun h => ⟨fun j hj => (Nat.not_le_of_lt j.isLt hj).elim, h⟩, And.right⟩
    · have hlt : i.val < s.q := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
        (fun h => hlast (Fin.ext h))
      let j : Fin s.q := ⟨i.val, hlt⟩
      have hi : j.castSucc = i := Fin.ext rfl
      rw [← hi] at hcard hdist ⊢
      have hm : s.q - j.succ.val < m := by
        change s.q - (j.val + 1) < m
        change s.q - j.val = m at hdist
        omega
      obtain ⟨rs, hrs, hrw, hr⟩ := ih _ hm j.succ rfl
      let A := active G (suffix s j.castSucc) x.val
      let w : A := ⟨.inl (cutEdge f j), (mem_active_edge _ _ _ _).mpr
        (cut_edge_supported hfg hf j)⟩
      let a : Race (L := Label n) := ⟨A, w⟩
      let B := (s.blocks j.castSucc).vertices
      have hd : ∀ r ∈ rs, ∀ d ∈ K j, Disjoint r.1 d.1 :=
        fun r hr d hd => Finset.disjoint_left.mpr fun l hl hdl =>
          supported_disjoint (neq_suffix_of_detached j) l
            (hrs.1 r hr l hl) ((hK j).1.1 d hd l hdl)
      have hdsub : B ⊆ suffix s j.castSucc :=
        fun _ h => mem_suffix.mpr ⟨_, le_rfl, h⟩
      have hrsub : suffix s j.succ ⊆ suffix s j.castSucc :=
        suffix_mono (Nat.le_succ j.val)
      have hretire := cut_edge_not_supported (G := G) hf j
      refine ⟨a :: (rs ++ K j), ⟨?_, ?_⟩, ?_, ?_⟩
      · intro b hb l hl
        rcases List.mem_cons.mp hb with rfl | hb
        · exact active_supported (suffix_pivot_mem _ _) _ hl
        · rcases List.mem_append.mp hb with hb | hb
          · exact supported_mono hrsub _ (hrs.1 b hb l hl)
          · exact supported_mono hdsub _ ((hK j).1.1 b hb l hl)
      · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr ⟨hrs.2, (hK j).1.2, ?_⟩⟩
        · intro b hb hl
          rcases List.mem_append.mp hb with hb | hb
          · exact hretire.1 (hrs.1 b hb _ hl)
          · exact hretire.2 ((hK j).1.1 b hb _ hl)
        · exact fun r hr d hdm hmem => Finset.disjoint_left.mp (hd r hr d hdm)
            r.2.property hmem
      · change (A.card : ℝ≥0∞)⁻¹ * (List.map _ (rs ++ K j)).prod = _
        rw [List.map_append, List.prod_append]
        change (A.card : ℝ≥0∞)⁻¹ * (planWeight rs * planWeight (K j)) = _
        rw [hrw, (hK j).2.1, show A.card = _ from hcard]
        unfold suffixWeight
        simp only [Fin.val_castSucc, Fin.val_succ]
        rw [show (∏ l ∈ Finset.univ.filter (fun l : Fin (s.q + 1) => j.castSucc ≤ l),
            (suffixSize s l : ℝ≥0∞)⁻¹) =
          _ from prod_tail j.castSucc (fun l => (suffixSize s l : ℝ≥0∞)⁻¹),
          prod_tail j (fun l => ((children l).map rawProcessWeight).getD 1)]
        ac_rfl
      · intro edge stop a₀ t
        let c := cursorResidual edge stop x.val a₀ t
        let b := edge (cutEdge f j)
        change ((fun l : A => c l.val) ∈ clockWins w ∧
          afterRace a c ∈ recipeSet (rs ++ K j)) ↔ _
        rw [recipeSet_append rs (K j) hd, win_cut_iff hfg j w rfl]
        have hstay : afterRace a c ∈ recipeSet rs ↔
            SuffixConstraints f children j.succ edge stop a₀ := by
          rw [← hr edge stop a₀ b]
          apply recipeSet_congr
          intro r hrr l hl
          have h := hrs.1 r hrr l hl
          exact cursorResidual_after w.property edge stop a₀ t l
            (supported_mono hrsub _ h) (fun he => hretire.1 (he ▸ h))
        have hdetach (hwin : CutWins f j edge (a₀ + stop x.val)) :
            afterRace a c ∈ recipeSet (K j) ↔
              (children j).elim True (fun child => child.ClockedBy edge stop b) := by
          rw [← (hK j).2.2 edge stop b (pending_detached hfg hf j hwin)]
          apply recipeSet_congr
          intro r hrr l hl
          have h := (hK j).1.1 r hrr l hl
          rw [show afterRace a c l = cursorResidual edge stop x.val a₀ b l from
            cursorResidual_after w.property edge stop a₀ t l
              (supported_mono hdsub _ h) (fun he => hretire.2 (he ▸ h))]
          cases l with
          | inl e => rfl
          | inr y =>
            have hn : y ≠ x.val := fun he => Finset.disjoint_left.mp
              (neq_suffix_of_detached j) (suffix_pivot_mem s j.succ) (he ▸ h)
            simp [initialResidual, cursorResidual, hn]
        rw [hstay]
        constructor
        · rintro ⟨hw, ⟨hkeep, hstop⟩, hchild⟩
          refine ⟨fun l hl => ?_, hstop⟩
          by_cases he : l = j
          · subst l
            exact ⟨hw, (hdetach hw).mp hchild⟩
          · have hn : j.val ≠ l.val := fun h => he (Fin.ext h.symm)
            change j.val ≤ l.val at hl
            exact hkeep l (Nat.succ_le_of_lt (lt_of_le_of_ne hl hn))
        · rintro ⟨hcut, hstop⟩
          obtain ⟨hw, hchild⟩ := hcut j le_rfl
          refine ⟨hw, ⟨fun l hl => hcut l ((Nat.le_succ _).trans hl), hstop⟩, ?_⟩
          exact (hdetach hw).mpr hchild


private theorem input_graph_of_heq {n : ℕ} {G : SimpleGraph (Fin n)}
    {U V : Finset (Fin n)} (h : U = V) {u : CayleyTreeOn U} {v : CayleyTreeOn V}
    (huv : HEq u v) (hv : v.val = G.comap Subtype.val) : u.val = G.comap Subtype.val := by
  subst V
  rwa [eq_of_heq huv]

private theorem rawHistory_plan {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.IsAcyclic)
    (h : RawCallHistory n) (hv : h.Valid) (hf : h.inputTree.val = G.comap Subtype.val) :
    ∃ rs : List (Race (L := Label n)), PlanOK G h.vertices rs ∧
      planWeight rs = rawProcessWeight h ∧
      ∀ edge stop a, pendingEdges G h.vertices edge a →
        (initialResidual edge stop a ∈ recipeSet rs ↔ h.ClockedBy edge stop a) := by
  classical
  let P (h : RawCallHistory n) : Prop :=
    h.Valid → h.inputTree.val = G.comap Subtype.val →
      ∃ rs : List (Race (L := Label n)), PlanOK G h.vertices rs ∧
        planWeight rs = rawProcessWeight h ∧
        ∀ edge stop a, pendingEdges G h.vertices edge a →
          (initialResidual edge stop a ∈ recipeSet rs ↔ h.ClockedBy edge stop a)
  refine RawCallHistory.rec (motive_1 := P) (motive_2 := fun c => c.elim True P)
    ?_ trivial (fun _ ih => ih) h hv hf
  intro V marks x s first children ih hvalid hgraph
  change first.input.val = G.comap Subtype.val at hgraph
  rw [RawCallHistory.valid_mk] at hvalid
  have data (j : Fin s.q) : ∃ rs : List (Race (L := Label n)),
      PlanOK G (s.blocks j.castSucc).vertices rs ∧
        planWeight rs = ((children j).map rawProcessWeight).getD 1 ∧
        ∀ edge stop a, pendingEdges G (s.blocks j.castSucc).vertices edge a →
          (initialResidual edge stop a ∈ recipeSet rs ↔
            (children j).elim True (fun child => child.ClockedBy edge stop a)) := by
    have hchild := hvalid.2.2 j
    have ihj := ih j
    cases he : children j with
    | none =>
      exact ⟨[], ⟨by simp, List.Pairwise.nil⟩, rfl, by simp [recipeSet]⟩
    | some child =>
      simp only [he, Option.elim_some] at hchild ihj
      have hblock : (first.blocks.trees j.castSucc).val = G.comap Subtype.val := by
        ext u v
        let p : V := ⟨u.val, (s.cover _).mpr ⟨_, u.property⟩⟩
        let q : V := ⟨v.val, (s.cover _).mpr ⟨_, v.property⟩⟩
        have hh := hvalid.2.1.1 j.castSucc p q u.property v.property
        rw [hgraph] at hh
        exact hh
      obtain ⟨rs, hplan, hweight, hclock⟩ :=
        ihj hchild.2.2.2 (input_graph_of_heq hchild.1 hchild.2.2.1 hblock)
      rw [hchild.1] at hplan hclock
      exact ⟨rs, hplan, hweight, hclock⟩
  choose K hK using data
  obtain ⟨rs, hplan, hweight, hcl⟩ := plan_suffix hG hgraph hvalid.2.1 children K hK 0
  have hfull : suffix s 0 = V := by
    ext v
    rw [mem_suffix, s.cover v]
    exact ⟨fun ⟨l, _, hl⟩ => ⟨l, hl⟩, fun ⟨l, hl⟩ => ⟨l, Fin.zero_le _, hl⟩⟩
  rw [hfull] at hplan
  refine ⟨rs, hplan, ?_, ?_⟩
  · rw [hweight, rawProcessWeight_mk]
    simp [suffixWeight, firstCallWeight]
  · intro edge stop a ha
    rw [← cursorResidual_initial edge stop x.val, hcl edge stop a a, RawCallHistory.clockedBy_mk,
      FirstCallHistory.clockedBy_iff]
    have hact (j : Fin s.q) : a < edge (cutEdge first j) :=
      ha _ (supported_mono (Finset.filter_subset _ _) _ (cut_edge_supported hgraph hvalid.2.1 j))
    constructor
    · rintro ⟨hcut, hs⟩
      refine ⟨⟨hact, fun j => (hcut j (Nat.zero_le _)).1.1,
        fun j => (hcut j (Nat.zero_le _)).1.2, hs⟩, ?_⟩
      intro j
      have hh := (hcut j (Nat.zero_le _)).2
      cases hj : children j with
      | none => trivial
      | some child =>
        simp only [hj, Option.elim_some] at hh ⊢
        exact hh
    · rintro ⟨⟨_, hcut, hmin, hstop⟩, hchild⟩
      refine ⟨fun j _ => ⟨⟨hcut j, hmin j⟩, ?_⟩, hstop⟩
      have hh := hchild j
      cases hj : children j with
      | none => trivial
      | some child =>
        simp only [hj, Option.elim_some] at hh ⊢
        exact hh

/-- At fixed input, the clock constraints for a valid recursive history have its process weight.
Each first-call cut and stop contributes an inverse suffix size. -/
theorem CayleyCutComparisonAux.measure_clocked_rawHistory {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (G : SimpleGraph (Fin n)) (hG : G.IsAcyclic) (h : RawCallHistory n)
    (hv : h.Valid) (hf : h.inputTree.val = G.comap Subtype.val)
    (hpos : ∀ᵐ c ∂cayleyClockSourceLaw n lam, ∀ l, 0 < c l) :
    cayleyClockSourceLaw n lam {c | h.ClockedBy (fun e => c (.inl e))
      (fun x => c (.inr x)) 0} = rawProcessWeight h := by
  classical
  obtain ⟨rs, hr, hw, hc⟩ := rawHistory_plan G hG h hv hf
  have he : {c | h.ClockedBy (fun e => c (.inl e)) (fun x => c (.inr x)) 0}
      =ᵐ[cayleyClockSourceLaw n lam] recipeSet rs := by
    filter_upwards [hpos] with c hcp
    apply propext
    have hiff := hc (fun e => c (.inl e)) (fun x => c (.inr x)) 0
      (fun e _ => hcp (.inl e))
    have hc' : initialResidual (fun e => c (.inl e)) (fun x => c (.inr x)) 0 = c := by
      funext l
      cases l <;> simp [initialResidual]
    rw [hc'] at hiff
    exact hiff.symm
  rw [measure_congr he, cayleyClockSourceLaw, measure_recipeSet hlam rs hr.2]
  exact hw

end

end BGW.Fragmentation
