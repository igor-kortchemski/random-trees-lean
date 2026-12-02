/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.CayleyCutComparisonAuxErrorAssembly

/-!
# Comparing Cayley output paths with early lineage cuts

A cut in a call reaches the remaining suffix before the cut and supplies the next link
of the output chain. An early lineage cut can therefore be missing from the output path
only at a transition into a detached child. At every such transition the active target
list loses at least the pivot.
-/

@[expose] public section

namespace BGW.Fragmentation.CayleyCutComparisonAux.Error
open SimpleGraph
open scoped symmDiff

noncomputable section

/-- An edge in the target component just before its own time. -/
def live {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Sym2 (Fin n) → ℝ) (u : Fin n)
    (e : Sym2 (Fin n)) : Prop :=
  ∀ v ∈ e, (before G τ (τ e)).Reachable u v

/-- For an input edge, reachability to one endpoint at its cut implies reachability to both. -/
theorem live_iff {n : ℕ} {G : SimpleGraph (Fin n)} {τ : Sym2 (Fin n) → ℝ}
    {u v w : Fin n} (he : G.Adj v w) :
    live G τ u s(v, w) ↔ (before G τ (τ s(v, w))).Reachable u v := by
  constructor
  · intro h
    exact h v (by simp)
  · intro h i hi
    have hr : (before G τ (τ s(v, w))).Reachable v w :=
      (show (before G τ (τ s(v, w))).Adj v w from
        deleteEdges_adj.mpr ⟨he, lt_irrefl (τ s(v, w))⟩).reachable
    rcases Sym2.mem_iff.mp hi with rfl | rfl
    · exact h
    · exact h.trans hr

/-- Original lineage edges in the given block satisfying a clock-time test. -/
def lineage {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Sym2 (Fin n) → ℝ) (V : Finset (Fin n))
    (p : ℝ → Prop) (u : Fin n) : Finset (Sym2 (Fin n)) :=
  open Classical in
  Finset.univ.filter fun e => e ∈ (onBlock G V).edgeSet ∧ p (τ e) ∧ live G τ u e

/-- A lineage label belongs to the block, passes the time test, and is live. -/
theorem mem_lineage {n : ℕ} {G : SimpleGraph (Fin n)} {τ : Sym2 (Fin n) → ℝ}
    {V : Finset (Fin n)} {p : ℝ → Prop} {u : Fin n} {e : Sym2 (Fin n)} :
    e ∈ lineage G τ V p u ↔ e ∈ (onBlock G V).edgeSet ∧ p (τ e) ∧ live G τ u e := by
  classical
  simp [lineage]

private theorem Region.reachable_mem {n : ℕ} {G : SimpleGraph (Fin n)} {τ : Sym2 (Fin n) → ℝ}
    {V : Finset (Fin n)} {H : SimpleGraph V} {a t : ℝ} (hr : Region G τ V H a)
    (ht : a < t) {u v : Fin n} (hu : u ∈ V) (he : (before G τ t).Reachable u v) : v ∈ V := by
  obtain ⟨p⟩ := he
  induction p with
  | nil => exact hu
  | cons he _ ih =>
    obtain ⟨hadj, hnot⟩ := deleteEdges_adj.mp he
    exact ih (by by_contra hn; exact hnot ((hr.boundary hadj hu hn).trans_lt ht))

variable {n : ℕ} {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x}
  (h : FirstCallHistory s)

private theorem cut_live {G : SimpleGraph (Fin n)} {τ : Sym2 (Fin n) → ℝ}
    {σ : Fin n → ℝ} {a : ℝ} (hv : h.Valid) (hr : Region G τ V h.input.val a)
    (hc : h.ClockedBy τ σ a) (j : Fin s.q) (u : Fin n) :
    live G τ u (cut h j) ↔ u ∈ V ∧ j.castSucc ≤ blockIndex (s := s) u := by
  rw [cut, live_iff (cut_adj h hv hr.induced j), reachable_comm (u := u)]
  exact reachable_cut_iff h hv hr hc j u

private theorem terminal_edge_late {G : SimpleGraph (Fin n)} {τ : Sym2 (Fin n) → ℝ}
    {σ : Fin n → ℝ} {a T : ℝ} (hi : h.input.val = G.comap Subtype.val)
    (hc : h.ClockedBy τ σ a) (hstop : T < a + σ x.val)
    {e : Sym2 (Fin n)} (he : e ∈ (onBlock G (s.blocks (Fin.last s.q)).vertices).edgeSet) :
    T < τ e := by
  induction e using Sym2.ind with
  | h u v =>
    obtain ⟨he, hu, hw⟩ := (onBlock_adj G _).mp ((mem_edgeSet (G := _)).mp he)
    exact hstop.trans (((h.clockedBy_iff τ σ a).mp hc).2.2.2
      ⟨u, (s.cover _).mpr ⟨_, hu⟩⟩ ⟨v, (s.cover _).mpr ⟨_, hw⟩⟩ (hi.symm ▸ he) hu hw)

private theorem terminal_reachable {G : SimpleGraph (Fin n)} {τ : Sym2 (Fin n) → ℝ}
    {σ : Fin n → ℝ} {a T : ℝ} (hv : h.Valid)
    (hi : h.input.val = G.comap Subtype.val) (hc : h.ClockedBy τ σ a)
    (hstop : T < a + σ x.val) (u : (s.blocks (Fin.last s.q)).vertices) :
    (G.deleteEdges {e | τ e ≤ T}).Reachable x.val u.val := by
  let l := Fin.last s.q
  exact ((h.blocks.trees l).2.connected ⟨x.val, s.terminal_mem⟩ u).map
    ⟨Subtype.val, fun {v w} he => by
      have hh : (blockGraph h l).Adj v.val w.val :=
        (map_adj (Function.Embedding.subtype _) _ _ _).mpr ⟨v, w, he, rfl, rfl⟩
      have hG := (blockGraph_adj_iff h hv hi l).mp hh
      exact deleteEdges_adj.mpr ⟨hG.1, not_le_of_gt (terminal_edge_late h hi hc hstop
        ((mem_edgeSet (G := _)).mpr ((onBlock_adj G _).mpr hG)))⟩⟩

private theorem parent_missing_subset {G : SimpleGraph (Fin n)} {τ : Sym2 (Fin n) → ℝ}
    {σ : Fin n → ℝ} {a T : ℝ} (hv : h.Valid) (hr : Region G τ V h.input.val a)
    (hc : h.ClockedBy τ σ a) (hstop : T < a + σ x.val)
    {l : Fin (s.q + 1)} {u : Fin n} (hu : u ∈ (s.blocks l).vertices)
    {C : Finset (Sym2 (Fin n))} (hC : ∀ e ∈ C, e ∈ (onBlock G (s.blocks l).vertices).edgeSet) :
    lineage G τ V (· ≤ T) u \ (earlierLinks h l ∆ C) ⊆
      ((Finset.univ.filter fun j : Fin s.q => j.castSucc = l).image (cut h)) ∪
        (lineage G τ (s.blocks l).vertices (· ≤ T) u \ C) := by
  classical
  intro e he
  obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hE, hT, hL⟩ := mem_lineage.mp he
  induction e using Sym2.ind with
  | h v w =>
    obtain ⟨hG, hv', hw⟩ := (onBlock_adj G _).mp ((mem_edgeSet (G := _)).mp hE)
    rcases classify_adj h hv hr.induced hv' hw hG with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hJ : s(v, w) ∈ (onBlock G (s.blocks j).vertices).edgeSet := by
        rwa [← blockGraph_eq_onBlock h hv hr.induced j, mem_edgeSet]
      have hju : u ∈ (s.blocks j).vertices := by
        refine Fin.lastCases (motive := fun j =>
          s(v, w) ∈ (onBlock G (s.blocks j).vertices).edgeSet → u ∈ (s.blocks j).vertices)
          ?_ ?_ j hJ
        · intro he
          exact (not_lt_of_ge hT (terminal_edge_late h hr.induced hc hstop he)).elim
        · intro i he
          obtain ⟨_, h₁, h₂⟩ := (onBlock_adj G _).mp ((mem_edgeSet (G := _)).mp he)
          have hregion := child_region h hv hr hc i
          exact hregion.reachable_mem (hregion.internal hG h₁ h₂) h₁
            ((live_iff hG).mp hL).symm
      have hEq := (index_eq hju).symm.trans (index_eq hu)
      subst j
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨mem_lineage.mpr
        ⟨hJ, hT, hL⟩, ?_⟩))
      exact fun he => hn (Finset.mem_symmDiff.mpr (Or.inr
        ⟨he, prefix_not_internal h hv hJ⟩))
    · rw [hj] at hL hn
      have hle := (cut_live h hv hr hc j u).mp hL |>.2
      rw [index_eq hu] at hle
      have hge : ¬ j.castSucc < l := fun hlt => hn (Finset.mem_symmDiff.mpr (Or.inl
        ⟨(mem_prefix h hv j l).mpr hlt, fun he => cut_not_internal h hv j l (hC _ he)⟩))
      have hj' : j ∈ Finset.univ.filter (fun i : Fin s.q => i.castSucc = l) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact le_antisymm hle (le_of_not_gt hge)
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨j, hj', hj.symm⟩))

private theorem parent_missing_bound {G : SimpleGraph (Fin n)} {τ : Sym2 (Fin n) → ℝ}
    {σ : Fin n → ℝ} {a T : ℝ} (hv : h.Valid) (hr : Region G τ V h.input.val a)
    (hc : h.ClockedBy τ σ a) (hstop : T < a + σ x.val)
    {l : Fin (s.q + 1)} {u : Fin n} (hu : u ∈ (s.blocks l).vertices)
    {C : Finset (Sym2 (Fin n))} (hC : ∀ e ∈ C, e ∈ (onBlock G (s.blocks l).vertices).edgeSet) :
    (lineage G τ V (· ≤ T) u \ (earlierLinks h l ∆ C)).card ≤
      (if l = Fin.last s.q then 0 else 1) +
        (lineage G τ (s.blocks l).vertices (· ≤ T) u \ C).card := by
  classical
  refine (Finset.card_le_card (parent_missing_subset h hv hr hc hstop hu hC)).trans
    (Finset.card_union_le _ _ |>.trans (Nat.add_le_add_right ?_ _))
  split
  · rename_i he
    subst l
    simp
  · apply Finset.card_image_le.trans
    exact Finset.card_le_one.mpr (fun i hi j hj => Fin.castSucc_injective _
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))

private theorem prefix_live {G : SimpleGraph (Fin n)} {τ : Sym2 (Fin n) → ℝ}
    {σ : Fin n → ℝ} {a : ℝ} (hv : h.Valid) (hr : Region G τ V h.input.val a)
    (hc : h.ClockedBy τ σ a) {u : Fin n} {l : Fin (s.q + 1)}
    (hu : u ∈ (s.blocks l).vertices) :
    ∀ e ∈ earlierLinks h l, live G τ u e := by
  classical
  intro e he
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
  apply (cut_live h hv hr hc i u).mpr
  refine ⟨(s.cover _).mpr ⟨l, hu⟩, ?_⟩
  rw [index_eq hu]
  exact ((Finset.mem_filter.mp hi).2).le

private theorem Region.of_heq {G : SimpleGraph (Fin n)} {τ : Sym2 (Fin n) → ℝ}
    {B B' : Finset (Fin n)} {H : CayleyTreeOn B} {H' : CayleyTreeOn B'} {a : ℝ}
    (hB : B = B') (hH : HEq H H') (hr : Region G τ B' H'.val a) :
    Region G τ B H.val a := by
  subst B'
  cases hH
  exact hr

private theorem filter_length_lt {α : Type*} (p : α → Bool) {xs : List α} {x : α}
    (hx : xs.head? = some x) (hp : p x = false) : (xs.filter p).length < xs.length := by
  cases xs with
  | nil => simp at hx
  | cons y ys =>
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst y
    simpa [List.filter_cons, hp] using Nat.lt_succ_of_le (List.length_filter_le p ys)

private def unchangedCode {G : SimpleGraph (Fin n)} (hG : G.IsTree) (hv : h.Valid)
    (hi : h.input.val = G.comap Subtype.val)
    (l : Fin (s.q + 1)) (r : Fin n) (hr : r ∈ (s.blocks l).vertices) :
    RootCode (blockGraph h l) (onBlock G (s.blocks l).vertices) r := by
  have he := blockGraph_eq_onBlock h hv hi l
  rw [← he]
  exact RootCode.ofSubgraph hG (fun _ _ ha => ((blockGraph_adj_iff h hv hi l).mp ha).1)
    r (s.blocks l).vertices hr
    (fun u hu => ((h.blocks.trees l).2.connected ⟨r, hr⟩ ⟨u, hu⟩).map
      ⟨Subtype.val, fun {v w} hadj =>
        (map_adj (Function.Embedding.subtype _) _ _ _).mpr ⟨v, w, hadj, rfl, rfl⟩⟩)
    (fun ha => ((blockGraph_adj_iff h hv hi l).mp ha).2)

/-- The code and the lineage comparison for one recursive call. -/
structure CallCode {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Sym2 (Fin n) → ℝ)
    (T : ℝ) (history : RawCallHistory n) where
  /-- Original edge labels on the output-root path to each vertex. -/
  paths : RootCode (rawOutput history).graph (onBlock G history.vertices)
    (rawOutput history).root
  live : ∀ u ∈ history.targets, ∀ e ∈ paths.code u, Error.live G τ u e
  missing : ∀ u ∈ history.targets,
    (lineage G τ history.vertices (· ≤ T) u \ paths.code u).card ≤ history.targets.length - 1

/-- A valid recursive call without early stops codes every target's output path by lineage edges.
Each missing early edge uses one transition to a smaller list of targets. -/
theorem exists_callCode {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (τ : Sym2 (Fin n) → ℝ) (σ : Fin n → ℝ) (T : ℝ) (history : RawCallHistory n)
    (a : ℝ) (hv : history.Valid) (hr : Region G τ history.vertices history.inputTree.val a)
    (hc : history.ClockedBy τ σ a) (hs : ¬AuxiliaryStopBy τ σ history a T)
    (hsep : ∀ u ∈ history.targets, ∀ v ∈ history.targets, u ≠ v →
      ¬(G.deleteEdges {e | τ e ≤ T}).Reachable u v) :
    Nonempty (CallCode G τ T history) := by
  classical
  let P (history : RawCallHistory n) := ∀ (a : ℝ), history.Valid →
    Region G τ history.vertices history.inputTree.val a →
    history.ClockedBy τ σ a → ¬AuxiliaryStopBy τ σ history a T →
    (∀ u ∈ history.targets, ∀ v ∈ history.targets, u ≠ v →
      ¬(G.deleteEdges {e | τ e ≤ T}).Reachable u v) → Nonempty (CallCode G τ T history)
  revert a hv hr hc hs hsep
  change P history
  revert history
  refine RawCallHistory.rec (motive_1 := P)
    (motive_2 := fun o => ∀ h : RawCallHistory n, o = some h → P h) ?_ ?_ ?_
  · intro V targets x s first children ih a hv hr hc hs hsep
    let history := RawCallHistory.mk V targets x s first children
    let marks := targets.map Subtype.val
    change history.Valid at hv
    change Region G τ V first.input.val a at hr
    change history.ClockedBy τ σ a at hc
    change ¬AuxiliaryStopBy τ σ history a T at hs
    change ∀ u ∈ marks, ∀ v ∈ marks, u ≠ v →
      ¬(G.deleteEdges {e | τ e ≤ T}).Reachable u v at hsep
    rw [RawCallHistory.valid_mk] at hv
    rw [RawCallHistory.clockedBy_mk] at hc
    rw [auxiliaryStopBy_mk, not_or, not_exists] at hs
    have hstop := lt_of_not_ge hs.1
    have hx : x.val ∈ marks := List.mem_map.mpr ⟨x, List.mem_of_head? hv.1, rfl⟩
    let output : Fin (s.q + 1) → RawRootedOutput n :=
      Fin.lastCases ⟨blockGraph first (Fin.last s.q), x.val⟩
        (fun j => ((children j).map rawOutput).getD
          ⟨blockGraph first j.castSucc, (first.blocks.detachedRoot j).val⟩)
    have hout : rawOutput history = ⟨chain output, (output 0).root⟩ := rawOutput_mk ..
    have hroot (j) : (output j).root ∈ (s.blocks j).vertices := by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [output, Fin.lastCases_last] using s.terminal_mem
      · have hv' := hv.2.2 i
        simp only [output, Fin.lastCases_castSucc]
        cases hi : children i with
        | none =>
          simpa only [hi, Option.map_none, Option.getD_none] using
            (first.blocks.detachedRoot i).property
        | some h =>
          rw [hi] at hv'
          simpa only [hi, Option.map_some, Option.getD_some, ← hv'.1] using
            (rawOutput_isTree h hv'.2.2.2).2
    have hout_support (j) (u v) (he : (output j).graph.Adj u v) :
        u ∈ (s.blocks j).vertices ∧ v ∈ (s.blocks j).vertices := by
      revert he
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [output, Fin.lastCases_last]
        exact fun he => ((blockGraph_adj_iff first hv.2.1 hr.induced _).mp he).2
      · have hv' := hv.2.2 i
        simp only [output, Fin.lastCases_castSucc]
        cases hi : children i with
        | none =>
          simp only [Option.map_none, Option.getD_none]
          exact fun he => ((blockGraph_adj_iff first hv.2.1 hr.induced _).mp he).2
        | some h =>
          rw [hi] at hv'
          simp only [Option.map_some, Option.getD_some, ← hv'.1]
          exact rawOutput_adj_mem hv'.2.2.2
    let BlockData (l : Fin (s.q + 1)) (o : RawRootedOutput n) :=
      ∃ C : RootCode o.graph (onBlock G (s.blocks l).vertices) o.root,
        ∀ u ∈ marks, u ∈ (s.blocks l).vertices →
      (∀ e ∈ C.code u, live G τ u e) ∧
      (if l = Fin.last s.q then 0 else 1) +
        (lineage G τ (s.blocks l).vertices (· ≤ T) u \ C.code u).card ≤ marks.length - 1
    have data (l) : BlockData l (output l) := by
      refine Fin.lastCases ?_ (fun i => ?_) l
      · rw [show output (Fin.last s.q) = ⟨blockGraph first (Fin.last s.q), x.val⟩ by
          simp only [output, Fin.lastCases_last]]
        dsimp only [BlockData]
        let C := unchangedCode first hG hv.2.1 hr.induced _ x.val s.terminal_mem
        refine ⟨C, fun u hu huv => ?_⟩
        have hux : x.val = u := by
          by_contra hn
          exact hsep _ hx _ hu hn (terminal_reachable first hv.2.1 hr.induced hc.1 hstop ⟨u, huv⟩)
        subst u
        rw [C.root]
        have hE : lineage G τ (s.blocks (Fin.last s.q)).vertices (· ≤ T) x.val = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro e he
          obtain ⟨he, hT, _⟩ := mem_lineage.mp he
          exact not_lt_of_ge hT (terminal_edge_late first hr.induced hc.1 hstop he)
        simp [hE]
      · have hva := hv.2.2 i
        have hca := hc.2 i
        have hsa := hs.2 i
        cases hi : children i with
        | none =>
          rw [hi] at hva
          rw [show output i.castSucc = ⟨blockGraph first i.castSucc,
              (first.blocks.detachedRoot i).val⟩ by simp [output, hi]]
          dsimp only [BlockData]
          refine ⟨unchangedCode first hG hv.2.1 hr.induced _ _
            (first.blocks.detachedRoot i).property, fun u hu hub => ?_⟩
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
          exact (hva v hv hub).elim
        | some h =>
          rw [hi] at hva hca hsa
          obtain ⟨hverts, hmarks, hinput, hvalid⟩ := hva
          have hreg := child_region first hv.2.1 hr hc.1 i
          have hreg' := Region.of_heq hverts hinput hreg
          have hsub {u : Fin n} (hu : u ∈ h.targets) : u ∈ marks := by
            rw [hmarks] at hu
            exact List.mem_of_mem_filter hu
          obtain ⟨D⟩ := ih i h hi (τ (cut first i)) hvalid hreg' hca hsa
            (fun u hu v hvm hne => hsep u (hsub hu) v (hsub hvm) hne)
          rw [show output i.castSucc = rawOutput h by simp [output, hi]]
          dsimp only [BlockData]
          rw [← hverts]
          refine ⟨D.paths, fun u hu hu' => ?_⟩
          have hmark : u ∈ h.targets := by
            rw [hmarks, List.mem_filter]
            exact ⟨hu, by simpa only [decide_eq_true_eq, ← hverts] using hu'⟩
          refine ⟨D.live u hmark, ?_⟩
          have hlen : h.targets.length < marks.length := by
            rw [hmarks]
            apply filter_length_lt (x := x.val) _
              (by simp only [List.head?_map, hv.1, Option.map_some])
            apply decide_eq_false
            exact fun hm => Finset.disjoint_left.mp (s.disjoint (Fin.castSucc_ne_last i))
              hm s.terminal_mem
          have hN := D.missing u hmark
          have hpos : 0 < h.targets.length := List.length_pos_of_ne_nil
            (fun hh => by simp [hh] at hmark)
          rw [ite_eq_right (Fin.castSucc_ne_last i)]
          omega
    let C (l) := Classical.choose (data l)
    let A := assembleCode first output C hroot hout_support hv.2.1 hr.induced
    have hat {u l} (hu : u ∈ (s.blocks l).vertices) :
        A.code u = earlierLinks first l ∆ (C l).code u :=
      assembleCode_at first output C hroot hout_support hv.2.1 hr.induced hu
    have hmark_block (u) (hu : u ∈ marks) : ∃ l, u ∈ (s.blocks l).vertices := by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
      exact (s.cover _).mp v.property
    have hLive (u) (hu : u ∈ marks) : ∀ e ∈ A.code u, live G τ u e := by
      obtain ⟨l, hl⟩ := hmark_block u hu
      intro e he
      rw [hat hl] at he
      rcases Finset.mem_symmDiff.mp he with he | he
      · exact prefix_live first hv.2.1 hr hc.1 hl e he.1
      · exact ((Classical.choose_spec (data l)) u hu hl).1 e he.1
    have hMissing (u) (hu : u ∈ marks) :
        (lineage G τ V (· ≤ T) u \ A.code u).card ≤ marks.length - 1 := by
      obtain ⟨l, hl⟩ := hmark_block u hu
      rw [hat hl]
      exact (parent_missing_bound first hv.2.1 hr hc.1 hstop hl ((C l).support u)).trans
        ((Classical.choose_spec (data l)) u hu hl).2
    let D : RootCode (rawOutput history).graph (onBlock G V) (rawOutput history).root :=
      hout.symm ▸ A
    have hD (u : Fin n) : D.code u = A.code u := by
      unfold D
      generalize rawOutput history = out at hout ⊢
      cases hout
      rfl
    refine ⟨⟨D, ?_, ?_⟩⟩
    · intro u hu
      rw [hD]
      exact hLive u hu
    · intro u hu
      rw [hD]
      exact hMissing u hu
  · intro h hh
    cases hh
  · intro h ih child hh
    cases hh
    exact ih

end

end BGW.Fragmentation.CayleyCutComparisonAux.Error
