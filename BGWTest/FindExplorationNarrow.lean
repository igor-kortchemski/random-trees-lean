/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.ShapeExploration

/-!
# Narrow consumer for greedy exploration

Public reachability characterizations, choice specifications, finite inverse steps, and
representative computations are exercised through ordinary imports only.
-/

@[expose] public section

noncomputable section

open Filter BGW BGW.LocallyFinite
open scoped Topology

namespace BGW.Spine

example {x : EdgeMarkedTree ℝ} {v : Address} (h : ∃! w, FindReaches x v w) :
    FindReaches x v (findStep x v) := findStep_spec h

example {x : EdgeMarkedTree ℝ} {v : Address} (h : ∃! w, OFindReaches x v w) :
    OFindReaches x v (ofindStep x v) := ofindStep_spec h

example {x : EdgeMarkedTree ℝ} {v w : Address} (h : ∃! z, FindReaches x v z)
    (hw : FindReaches x v w) : findStep x v = w := findStep_eq h hw

example {x : EdgeMarkedTree ℝ} {v w : Address} (h : ∃! z, OFindReaches x v z)
    (hw : OFindReaches x v w) : ofindStep x v = w := ofindStep_eq h hw

example {x : EdgeMarkedTree ℝ} {v : Address} (h : ¬∃! w, FindReaches x v w) :
    findStep x v = v := findStep_eq_self h

example {x : EdgeMarkedTree ℝ} {v : Address} (h : ¬∃! w, OFindReaches x v w) :
    ofindStep x v = v := ofindStep_eq_self h

example (x : EdgeMarkedTree ℝ) (hfin : FiniteVertices x.1)
    (hdistinct : GenuineLabelsDistinct x) {v : Address} (hv : Present x.1 v) :
    ofindStep x (findStep x v) = v := ofindStep_findStep_of_finite x hfin hdistinct hv

example (x : EdgeMarkedTree ℝ) (hfin : FiniteVertices x.1)
    (hdistinct : GenuineLabelsDistinct x) {v : Address} (hv : Present x.1 v) :
    findStep x (ofindStep x v) = v := findStep_ofindStep_of_finite x hfin hdistinct hv

example {α : Type*} (x : EdgeMarkedTree α) :
    pointedSize (pointedShape x) = vertexCount x.1 := by simp

example (x : EdgeMarkedTree ℝ) :
    pointedFindOFind 1 1 (pointedShape x) = pointedEVShape (findOFindLabel 1 1 x) x := by
  simp



example (x : EdgeMarkedTree ℝ) (hfin : FiniteVertices x.1)
    (hdistinct : GenuineLabelsDistinct x) {u : Address} (hu : Present x.1 u) :
    ∃! i : Fin (vertexCount x.1), (findStep x)^[i.1] [] = u :=
  findStep_iterate_unique_of_finite x hfin hdistinct hu

example (x : EdgeMarkedTree ℝ) (hfin : FiniteVertices x.1)
    (hdistinct : GenuineLabelsDistinct x) :
    (findStep x)^[vertexCount x.1] [] = [] :=
  findStep_iterate_card_eq_root x hfin hdistinct

example (x : EdgeMarkedTree ℝ) (hfin : FiniteVertices x.1)
    (hdistinct : GenuineLabelsDistinct x) :
    ofindLabel (vertexCount x.1 - 1) x [] = some (1 - (vertexCount x.1 : ℤ)) :=
  ofindLabel_card_sub_one_root x hfin hdistinct

example (x : EdgeMarkedTree ℝ) (hI : NoInfiniteIncreasingPath x) (v : Address) :
    ∃ r s, DeterminedWithin (fun y => findStep y v) x r s :=
  exists_determinedWithin_findStep x hI v

example (x : EdgeMarkedTree ℝ) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (k k' : ℕ) (u : Address) :
    ∃ r s, DeterminedWithin (fun y => findOFindLabel k k' y u) x r s :=
  exists_determinedWithin_findOFindLabel x hI hD k k' u

example {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ}
    (h : Filter.Tendsto (fun n => pointedShape (x n)) Filter.atTop
      (nhds (pointedShape x₀))) (k : ℕ) :
    ∃ z : ℕ → EdgeMarkedTree ℝ,
      (∀ᶠ n in Filter.atTop, PointedMarkedIso (z n) (x n)) ∧
      (∀ᶠ n in Filter.atTop, truncate k (z n).1 = truncate k x₀.1) ∧
      ∀ u, Filter.Tendsto (fun n => (z n).2 u) Filter.atTop (nhds (x₀.2 u)) :=
  exists_replant_tendsto_of_tendsto_pointedShape h k

example (x : EdgeMarkedTree ℝ)
    (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x)
    {u : Address} (hu : Present x.1 u) :
    ∃! z : ℤ,
      (findLabelInfty x u = some z ∧ ofindLabelInfty x u = none) ∨
        (findLabelInfty x u = none ∧ ofindLabelInfty x u = some z) :=
  findOFindInfty_label_exists_unique x hone hI hD hdistinct hu

example
    {q : ℕ → PointedEdgeMarkedTree ℝ} {q₀ : PointedEdgeMarkedTree ℝ} {k k' : ℕ → ℕ}
    (hq : Tendsto q atTop (𝓝 q₀))
    (hone : PointedOneEnded q₀)
    (hI : PointedNoInfiniteIncreasingPath q₀)
    (hD : PointedNoInfiniteDecreasingPath q₀)
    (hdistinct : pointedGenuineLabelsDistinct q₀)
    (hfin : ∀ n, PointedFiniteVertices (q n))
    (hdistinctn : ∀ n, pointedGenuineLabelsDistinct (q n))
    (hk : Tendsto k atTop atTop) (hk' : Tendsto k' atTop atTop)
    (hbudget : ∀ n, k n + k' n + 1 ≤ pointedSize (q n)) :
    Tendsto (fun n => pointedFindOFind (k n) (k' n) (q n)) atTop
      (𝓝 (pointedFindOFindInfty q₀)) :=
  tendsto_pointedFindOFind_of_tendsto hq hone hI hD hdistinct hfin hdistinctn hk hk' hbudget

example
    {q : ℕ → PointedEdgeMarkedTree ℝ} {q₀ : PointedEdgeMarkedTree ℝ}
    (hq : Tendsto q atTop (𝓝 q₀))
    (hone : PointedOneEnded q₀)
    (hI : PointedNoInfiniteIncreasingPath q₀)
    (hD : PointedNoInfiniteDecreasingPath q₀)
    (hdistinct : pointedGenuineLabelsDistinct q₀)
    (hdistinctn : ∀ n, pointedGenuineLabelsDistinct (q n))
    (hsize : ∀ n, pointedSize (q n) = n + 1) :
    Tendsto (fun n => pointedFindOFind ((n + 1) / 2) (n / 2) (q n)) atTop
      (𝓝 (pointedFindOFindInfty q₀)) :=
  tendsto_pointedFindOFind_half_of_tendsto hq hone hI hD hdistinct hdistinctn hsize

private def pathTree (live : ℕ → Prop) (h : ∀ d, live (d + 1) → live d) : Tree := by
  classical
  refine ⟨fun u => if (∀ j ∈ u, j = 1) ∧ live u.length then 1 else 0, ?_⟩
  intro u j hj
  dsimp only at hj ⊢
  split
  · rename_i hp
    have hj₁ := hp.1 j (by simp)
    have hju : ∀ i ∈ u, i = 1 := fun i hi => hp.1 i (by simp [hi])
    have hlu : live u.length := h _ (by simpa using hp.2)
    rw [ite_eq_left (And.intro hju hlu)] at hj
    subst j
    exact (hj ⟨le_rfl, le_rfl⟩).elim
  · rfl

private theorem present_pathTree {live : ℕ → Prop} (h : ∀ d, live (d + 1) → live d)
    (u : Address) :
    Present (pathTree live h) u ↔
      (∀ j ∈ u, j = 1) ∧ ∀ d < u.length, live d := by
  classical
  induction u generalizing live with
  | nil => simp
  | cons j u ih =>
    rw [present_cons]
    have hd : degree (pathTree live h) = if live 0 then 1 else 0 := by
      simp [degree, pathTree]
    simp only [hd]
    by_cases hj : j = 1
    · subst j
      have hc : child (pathTree live h) 1 =
          pathTree (fun d => live (d + 1)) (fun d => h (d + 1)) := by
        apply Subtype.ext
        funext v
        simp [child, pathTree]
      rw [hc, ih]
      by_cases h₀ : live 0
      · simp only [h₀, ite_true, le_refl, List.mem_cons, forall_eq_or_imp, eq_self, true_and]
        constructor
        · rintro ⟨hu, hl⟩
          refine ⟨hu, fun i hi => ?_⟩
          cases i with
          | zero => exact h₀
          | succ i => exact hl i (by simpa using hi)
        · rintro ⟨hu, hl⟩
          exact ⟨hu, fun i hi => hl (i + 1) (by simpa using hi)⟩
      · constructor
        · rintro ⟨_, hb, _⟩
          simp only [h₀, ite_false] at hb
          omega
        · rintro ⟨_, hl⟩
          exact (h₀ (hl 0 (by simp))).elim
    · constructor
      · rintro ⟨hl, hr, _⟩
        by_cases h₀ : live 0
        · simp only [h₀, ite_true] at hr
          exact (hj (by omega)).elim
        · simp only [h₀, ite_false] at hr
          omega
      · rintro ⟨hall, _⟩
        exact (hj (hall j (by simp))).elim

private def zigMark (u : Address) : ℝ :=
  let a : ℝ := 1 / (((u.length - 1) / 2 : ℕ) + 3 : ℝ)
  if u.length % 2 = 1 then a else 1 - a

private def zigzag : EdgeMarkedTree ℝ := (pathTree (fun _ => True) (by simp), zigMark)

private def zigzagAt (n : ℕ) : EdgeMarkedTree ℝ :=
  (pathTree (· < n) (fun d hd => by omega), zigMark)

private theorem present_zigzag (u : Address) :
    Present zigzag.1 u ↔ u = List.replicate u.length 1 := by
  rw [List.eq_replicate_iff]
  simp [zigzag, present_pathTree]

private theorem present_zigzagAt (n : ℕ) (u : Address) :
    Present (zigzagAt n).1 u ↔ u = List.replicate u.length 1 ∧ u.length ≤ n := by
  rw [List.eq_replicate_iff]
  simp only [zigzagAt, present_pathTree, eq_self, true_and]
  exact and_congr_right fun _ => ⟨fun h => by
    by_contra! hn
    exact (Nat.lt_irrefl n) (h n hn), fun h d hd => hd.trans_le h⟩

private theorem zigzag_tendsto :
    Tendsto (fun n => pointedShape (zigzagAt n)) atTop (𝓝 (pointedShape zigzag)) := by
  apply continuous_pointedShape.continuousAt.tendsto.comp
  apply Tendsto.prodMk_nhds
  · apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro u
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop u.length] with n hn
    classical
    change (zigzagAt n).1.val u = zigzag.1.val u
    simp [zigzagAt, zigzag, pathTree, hn]
  · exact tendsto_const_nhds

private theorem zigzagAt_finite (n : ℕ) : FiniteVertices (zigzagAt n).1 := by
  apply ((Set.finite_Iic n).image (fun i => List.replicate i (1 : ℕ))).subset
  intro u hu
  exact ⟨u.length, ((present_zigzagAt n u).mp hu).2, ((present_zigzagAt n u).mp hu).1.symm⟩

private theorem zigzag_oneEnded : OneEnded zigzag.1 := by
  have heq (n : ℕ) : rayAddress (fun _ => 1) n = List.replicate n 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [rayAddress, ih, List.replicate_succ']
  refine ⟨fun _ => 1, fun n => (present_zigzag _).mpr (by simp [heq]),
    fun r hr => funext fun n => ?_⟩
  have hp := (present_zigzag _).mp (hr (n + 1))
  apply List.eq_of_mem_replicate
  rw [← hp, rayAddress]
  simp

private theorem zigMark_lt_half (u : Address) (h : u.length % 2 = 1) :
    zigMark u < 1 / 2 := by
  rw [zigMark, ite_eq_left h]
  apply (div_lt_iff₀ (by positivity)).mpr
  have hnon : (0 : ℝ) ≤ ((u.length - 1) / 2 : ℕ) := by positivity
  linarith

private theorem zigMark_half_lt (u : Address) (h : u.length % 2 ≠ 1) :
    1 / 2 < zigMark u := by
  rw [zigMark, ite_eq_right h]
  have ha : (1 : ℝ) / (((u.length - 1) / 2 : ℕ) + 3 : ℝ) < 1 / 2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have hnon : (0 : ℝ) ≤ ((u.length - 1) / 2 : ℕ) := by positivity
    linarith
  linarith

private theorem zigzag_distinct : GenuineLabelsDistinct zigzag := by
  intro u v hu hv hpu hpv hne he
  change zigMark u = zigMark v at he
  have hd : u.length ≠ v.length := by
    intro hl
    apply hne
    calc
      u = List.replicate u.length 1 := (present_zigzag u).mp hpu
      _ = List.replicate v.length 1 := by rw [hl]
      _ = v := ((present_zigzag v).mp hpv).symm
  have hpu' : 0 < u.length := List.length_pos_iff.mpr hu
  have hpv' : 0 < v.length := List.length_pos_iff.mpr hv
  have hindex (heq : (1 : ℝ) / (((u.length - 1) / 2 : ℕ) + 3 : ℝ) =
      1 / (((v.length - 1) / 2 : ℕ) + 3 : ℝ)) :
      (u.length - 1) / 2 = (v.length - 1) / 2 := by
    have hden : (((u.length - 1) / 2 : ℕ) + 3 : ℝ) =
        (((v.length - 1) / 2 : ℕ) + 3 : ℝ) :=
      inv_injective (by simpa only [one_div] using heq)
    have hnat : (↑((u.length - 1) / 2) : ℝ) = ↑((v.length - 1) / 2) := by linarith
    exact_mod_cast hnat
  by_cases hu₁ : u.length % 2 = 1 <;> by_cases hv₁ : v.length % 2 = 1
  · simp only [zigMark, hu₁, hv₁, ite_true] at he
    have hm := hindex he
    omega
  · linarith [zigMark_lt_half u hu₁, zigMark_half_lt v hv₁]
  · linarith [zigMark_half_lt u hu₁, zigMark_lt_half v hv₁]
  · simp only [zigMark, hu₁, hv₁, ite_false] at he
    have he₀ : (1 : ℝ) / (((u.length - 1) / 2 : ℕ) + 3 : ℝ) =
        1 / (((v.length - 1) / 2 : ℕ) + 3 : ℝ) := by linarith
    have hm := hindex he₀
    omega

private theorem zigzag_adjacent_lengths {u v : Address} (h : TreeAdjacent zigzag.1 u v) :
    u.length = v.length + 1 ∨ v.length = u.length + 1 := by
  rcases h.2.2 with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · left
    have hl := congrArg List.length hp
    have hpos := List.length_pos_iff.mpr hn
    simp only [List.length_dropLast] at hl
    omega
  · right
    have hl := congrArg List.length hp
    have hpos := List.length_pos_iff.mpr hn
    simp only [List.length_dropLast] at hl
    omega

private theorem zigzag_edgeLabel {u v : Address} (h : TreeAdjacent zigzag.1 u v) :
    edgeLabel zigzag u v = zigMark (List.replicate (max u.length v.length) 1) := by
  classical
  rw [edgeLabel, ite_eq_left h]
  split
  · rename_i hp
    have hl := congrArg List.length hp.2
    simp only [List.length_dropLast] at hl
    rw [max_eq_left (by omega)]
    exact congrArg zigMark ((present_zigzag u).mp h.1)
  · rename_i hn
    rcases zigzag_adjacent_lengths h with hlen | hlen
    · rcases h.2.2 with hu | ⟨_, hv⟩
      · exact (hn ⟨hu.1, hu.2.symm⟩).elim
      · have hl := congrArg List.length hv
        simp only [List.length_dropLast] at hl
        omega
    · rw [max_eq_right (by omega)]
      exact congrArg zigMark ((present_zigzag v).mp h.2.1)

private theorem zigzag_no_monotone {p : ℕ → Address} (hinj : Function.Injective p)
    (ha : ∀ n, TreeAdjacent zigzag.1 (p n) (p (n + 1))) :
    ¬ (∀ n, edgeLabel zigzag (p n) (p (n + 1)) <
      edgeLabel zigzag (p (n + 1)) (p (n + 2))) ∧
    ¬ (∀ n, edgeLabel zigzag (p (n + 1)) (p (n + 2)) <
      edgeLabel zigzag (p n) (p (n + 1))) := by
  have hne (i j : ℕ) (hij : i ≠ j) : (p i).length ≠ (p j).length := by
    intro hl
    apply hij
    apply hinj
    calc
      p i = List.replicate (p i).length 1 := (present_zigzag _).mp (ha i).1
      _ = List.replicate (p j).length 1 := by rw [hl]
      _ = p j := ((present_zigzag _).mp (ha j).1).symm
  let a := max (p 0).length (p 1).length
  let b := max (p 1).length (p 2).length
  let c := max (p 2).length (p 3).length
  have ha₀ := zigzag_adjacent_lengths (ha 0)
  have ha₁ := zigzag_adjacent_lengths (ha 1)
  have ha₂ := zigzag_adjacent_lengths (ha 2)
  norm_num at ha₀ ha₁ ha₂
  have hab := hne 0 2 (by decide)
  have hbc := hne 1 3 (by decide)
  have hp : a % 2 = c % 2 ∧ a % 2 ≠ b % 2 := by dsimp [a, b, c]; omega
  have hcompare :
      (zigMark (List.replicate a 1) < zigMark (List.replicate b 1) ∧
        zigMark (List.replicate c 1) < zigMark (List.replicate b 1)) ∨
      (zigMark (List.replicate b 1) < zigMark (List.replicate a 1) ∧
        zigMark (List.replicate b 1) < zigMark (List.replicate c 1)) := by
    by_cases h : a % 2 = 1
    · left
      have ha' := zigMark_lt_half (List.replicate a 1) (by simpa using h)
      have hb' := zigMark_half_lt (List.replicate b 1) (by simp; omega)
      have hc' := zigMark_lt_half (List.replicate c 1) (by simp; omega)
      exact ⟨ha'.trans hb', hc'.trans hb'⟩
    · right
      have ha' := zigMark_half_lt (List.replicate a 1) (by simpa using h)
      have hb' := zigMark_lt_half (List.replicate b 1) (by simp; omega)
      have hc' := zigMark_half_lt (List.replicate c 1) (by simp; omega)
      exact ⟨hb'.trans ha', hb'.trans hc'⟩
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    rw [zigzag_edgeLabel (ha 0), zigzag_edgeLabel (ha 1)] at h₀
    rw [zigzag_edgeLabel (ha 1), zigzag_edgeLabel (ha 2)] at h₁
    rcases hcompare with hlt | hlt
    · exact (not_lt_of_gt hlt.2) h₁
    · exact (not_lt_of_gt hlt.1) h₀
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    rw [zigzag_edgeLabel (ha 0), zigzag_edgeLabel (ha 1)] at h₀
    rw [zigzag_edgeLabel (ha 1), zigzag_edgeLabel (ha 2)] at h₁
    rcases hcompare with hlt | hlt
    · exact (not_lt_of_gt hlt.1) h₀
    · exact (not_lt_of_gt hlt.2) h₁

private theorem zigzag_hI : NoInfiniteIncreasingPath zigzag := by
  rintro ⟨p, hinj, hp⟩
  exact (zigzag_no_monotone hinj (fun n => (hp n).1)).1 (fun n => (hp n).2)

private theorem zigzag_hD : NoInfiniteDecreasingPath zigzag := by
  rintro ⟨p, hinj, hp⟩
  exact (zigzag_no_monotone hinj (fun n => (hp n).1)).2 (fun n => (hp n).2)

private theorem zigzagAt_size (n : ℕ) : vertexCount (zigzagAt n).1 = n + 1 := by
  let s := {u : Address | Present (zigzagAt n).1 u}
  have heq : s = (fun i => List.replicate i (1 : ℕ)) '' Set.Iic n := by
    ext u
    constructor
    · intro hu
      obtain ⟨he, hn⟩ := (present_zigzagAt n u).mp hu
      exact ⟨u.length, hn, he.symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact (present_zigzagAt n _).mpr (by simpa using hi)
  change s.ncard = n + 1
  rw [heq, Set.ncard_image_of_injective _ (fun i j h => by simpa using congrArg List.length h)]
  rw [show Set.Iic n = ↑(Finset.range (n + 1)) by
    ext j
    simp only [Set.mem_Iic, Finset.mem_coe, Finset.mem_range]
    omega]
  rw [Set.ncard_coe_finset, Finset.card_range]

private theorem zigzag_exploration_tendsto :
    Tendsto (fun n => pointedFindOFind ((n + 1) / 2) (n / 2) (pointedShape (zigzagAt n)))
      atTop (𝓝 (pointedFindOFindInfty (pointedShape zigzag))) := by
  have hd n : GenuineLabelsDistinct (zigzagAt n) := by
    intro u v hu hv hpu hpv hne
    exact zigzag_distinct u v hu hv
      ((present_zigzag u).mpr ((present_zigzagAt n u).mp hpu).1)
      ((present_zigzag v).mpr ((present_zigzagAt n v).mp hpv).1) hne
  refine tendsto_pointedFindOFind_of_tendsto zigzag_tendsto ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (pointedOneEnded_shape _).mpr zigzag_oneEnded
  · exact (pointedNoInfiniteIncreasingPath_shape _).mpr zigzag_hI
  · exact (pointedNoInfiniteDecreasingPath_shape _).mpr zigzag_hD
  · exact (pointedGenuineLabelsDistinct_shape _).mpr zigzag_distinct
  · exact fun n => (pointedFiniteVertices_shape _).mpr (zigzagAt_finite n)
  · exact fun n => (pointedGenuineLabelsDistinct_shape _).mpr (hd n)
  · apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (2 * m)] with n hn
    omega
  · apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (2 * m)] with n hn
    omega
  · intro n
    rw [pointedSize_shape, zigzagAt_size]
    omega

private theorem zigzag_neighbors (d : ℕ) (v : Address) :
    TreeAdjacent zigzag.1 (List.replicate d 1) v ↔
      (0 < d ∧ v = List.replicate (d - 1) 1) ∨ v = List.replicate (d + 1) 1 := by
  constructor
  · intro h
    have hlen := zigzag_adjacent_lengths h
    rw [List.length_replicate] at hlen
    have hv := (present_zigzag v).mp h.2.1
    rcases hlen with hl | hl
    · exact Or.inl ⟨by omega, hv.trans (congrArg (fun n => List.replicate n 1) (by omega))⟩
    · exact Or.inr (hv.trans (congrArg (fun n => List.replicate n 1) hl))
  · rintro (⟨hd, rfl⟩ | rfl)
    · refine ⟨(present_zigzag _).mpr (by simp), (present_zigzag _).mpr (by simp),
        Or.inl ⟨?_, by simp⟩⟩
      simpa using hd.ne'
    · exact ⟨(present_zigzag _).mpr (by simp), (present_zigzag _).mpr (by simp),
        Or.inr ⟨List.replicate_succ_ne_nil, by simp⟩⟩

private def zigEligible (inc : Bool) (b : Option ℝ) (v w : Address) : Prop :=
  TreeAdjacent zigzag.1 v w ∧ ∀ r, b = some r →
    if inc then r < edgeLabel zigzag v w else edgeLabel zigzag v w < r

private def zigCandidate (inc : Bool) (b : Option ℝ) (v w : Address) : Prop :=
  zigEligible inc b v w ∧ ∀ z, zigEligible inc b v z →
    if inc then edgeLabel zigzag v w ≤ edgeLabel zigzag v z
    else edgeLabel zigzag v z ≤ edgeLabel zigzag v w

private def zigTransition (inc : Bool) (s t : Option ℝ × Address) : Prop :=
  (∃! w, zigCandidate inc s.1 s.2 w) ∧ zigCandidate inc s.1 s.2 t.2 ∧
    t.1 = some (edgeLabel zigzag s.2 t.2)

private theorem zigTransition_of_one {inc : Bool} {b : Option ℝ} {v w : Address}
    (h : zigEligible inc b v w) (huniq : ∀ z, zigEligible inc b v z → z = w) :
    zigTransition inc (b, v) (some (edgeLabel zigzag v w), w) := by
  have hc : zigCandidate inc b v w := ⟨h, fun z hz => by
    rw [huniq z hz]
    cases inc <;> simp⟩
  exact ⟨⟨w, hc, fun z hz => huniq z hz.1⟩, hc, rfl⟩

private theorem zig_terminal_unique {inc : Bool} {p s t : Option ℝ × Address}
    (hs : Relation.ReflTransGen (zigTransition inc) p s)
    (ht : Relation.ReflTransGen (zigTransition inc) p t)
    (hs' : ∀ z, ¬zigEligible inc s.1 s.2 z)
    (ht' : ∀ z, ¬zigEligible inc t.1 t.2 z) : s = t := by
  induction hs using Relation.ReflTransGen.head_induction_on generalizing t with
  | refl =>
    rcases ht.cases_head with h | ⟨_, h, _⟩
    · exact h
    · exact (hs' _ h.2.1.1).elim
  | @head p q hp hq ih =>
    rcases ht.cases_head with rfl | ⟨b, hb, hbt⟩
    · exact (ht' _ hp.2.1.1).elim
    · obtain ⟨w, _, huniq⟩ := hp.1
      have hqb : q.2 = b.2 := (huniq _ hp.2.1).trans (huniq _ hb.2.1).symm
      have heq : q = b := Prod.ext (by rw [hp.2.2, hb.2.2, hqb]) hqb
      exact ih (heq.symm ▸ hbt) ht'

private theorem zig_initial (inc : Bool) :
    zigTransition inc (none, []) (some (edgeLabel zigzag [] [1]), [1]) := by
  apply zigTransition_of_one
  · exact ⟨(zigzag_neighbors 0 _).mpr (Or.inr rfl), by simp⟩
  · intro z hz
    simpa using (zigzag_neighbors 0 z).mp hz.1

private theorem zig_edge_01 : edgeLabel zigzag [] [1] = 1 / 3 := by
  have h : TreeAdjacent zigzag.1 [] [1] := (zigzag_neighbors 0 _).mpr (Or.inr rfl)
  rw [zigzag_edgeLabel h]
  norm_num [zigMark]

private theorem zig_edge_10 : edgeLabel zigzag [1] [] = 1 / 3 := by
  have h : TreeAdjacent zigzag.1 [1] [] := (zigzag_neighbors 1 _).mpr (Or.inl ⟨by decide, rfl⟩)
  rw [zigzag_edgeLabel h]
  norm_num [zigMark]

private theorem zig_edge_12 : edgeLabel zigzag [1] [1, 1] = 2 / 3 := by
  have h : TreeAdjacent zigzag.1 [1] [1, 1] := (zigzag_neighbors 1 _).mpr (Or.inr rfl)
  rw [zigzag_edgeLabel h]
  norm_num [zigMark]

private theorem zig_edge_21 : edgeLabel zigzag [1, 1] [1] = 2 / 3 := by
  have h : TreeAdjacent zigzag.1 [1, 1] [1] :=
    (zigzag_neighbors 2 _).mpr (Or.inl ⟨by decide, rfl⟩)
  rw [zigzag_edgeLabel h]
  norm_num [zigMark]

private theorem zig_edge_23 : edgeLabel zigzag [1, 1] [1, 1, 1] = 1 / 4 := by
  have h : TreeAdjacent zigzag.1 [1, 1] [1, 1, 1] := (zigzag_neighbors 2 _).mpr (Or.inr rfl)
  rw [zigzag_edgeLabel h]
  norm_num [zigMark]

private theorem zig_find_root : findStep zigzag [] = [1, 1] := by
  have hnext : zigTransition true (some (edgeLabel zigzag [] [1]), [1])
      (some (edgeLabel zigzag [1] [1, 1]), [1, 1]) := by
    apply zigTransition_of_one
    · refine ⟨(zigzag_neighbors 1 _).mpr (Or.inr rfl), ?_⟩
      rintro r hr
      obtain rfl := Option.some.inj hr
      norm_num [zig_edge_01, zig_edge_12]
    · intro z hz
      rcases (zigzag_neighbors 1 z).mp hz.1 with ⟨_, rfl⟩ | rfl
      · have h := hz.2 _ rfl
        norm_num [zig_edge_01, zig_edge_10] at h
      · rfl
  have hchain : Relation.ReflTransGen (zigTransition true) (none, [])
      (some (edgeLabel zigzag [1] [1, 1]), [1, 1]) :=
    ((Relation.ReflTransGen.single (zig_initial true)).tail hnext)
  have hstop : ∀ z, ¬zigEligible true (some (edgeLabel zigzag [1] [1, 1])) [1, 1] z := by
    intro z hz
    have h := hz.2 _ rfl
    rcases (zigzag_neighbors 2 z).mp hz.1 with ⟨_, rfl⟩ | rfl
    · norm_num [zig_edge_12, zig_edge_21] at h
    · norm_num [zig_edge_12, zig_edge_23] at h
  have hreach : FindReaches zigzag [] [1, 1] := (findReaches_iff _ _ _).mpr
    ⟨_, hchain, (present_zigzag _).mpr rfl, hstop⟩
  refine findStep_eq ⟨_, hreach, fun z hz => ?_⟩ hreach
  obtain ⟨r, hzc, _, hzs⟩ := (findReaches_iff _ _ _).mp hz
  exact congrArg Prod.snd (zig_terminal_unique (inc := true) hzc hchain hzs hstop)

private theorem zig_ofind_root : ofindStep zigzag [] = [1] := by
  have hchain : Relation.ReflTransGen (zigTransition false) (none, [])
      (some (edgeLabel zigzag [] [1]), [1]) := Relation.ReflTransGen.single (zig_initial false)
  have hstop : ∀ z, ¬zigEligible false (some (edgeLabel zigzag [] [1])) [1] z := by
    intro z hz
    have h := hz.2 _ rfl
    rcases (zigzag_neighbors 1 z).mp hz.1 with ⟨_, rfl⟩ | rfl
    · norm_num [zig_edge_01, zig_edge_10] at h
    · norm_num [zig_edge_01, zig_edge_12] at h
  have hreach : OFindReaches zigzag [] [1] := (ofindReaches_iff _ _ _).mpr
    ⟨_, hchain, (present_zigzag _).mpr rfl, hstop⟩
  refine ofindStep_eq ⟨_, hreach, fun z hz => ?_⟩ hreach
  obtain ⟨r, hzc, _, hzs⟩ := (ofindReaches_iff _ _ _).mp hz
  exact congrArg Prod.snd (zig_terminal_unique (inc := false) hzc hchain hzs hstop)

private theorem zig_label_root : findOFindLabelInfty zigzag [] = some 1 := by
  classical
  have h : ∃ i, (findStep zigzag)^[i] [] = [] := ⟨0, rfl⟩
  have hz : Nat.find h = 0 := (Nat.find_eq_zero h).mpr rfl
  simp [findOFindLabelInfty, findLabelInfty, h, hz]

private theorem zig_label_one : findOFindLabelInfty zigzag [1] = some 0 := by
  classical
  have h : ∃ i, (ofindStep zigzag)^[i + 1] [] = [1] := ⟨0, by simpa using zig_ofind_root⟩
  have hz : Nat.find h = 0 := (Nat.find_eq_zero h).mpr (by simpa using zig_ofind_root)
  have he : ofindLabelInfty zigzag [1] = some 0 := by
    rw [ofindLabelInfty, dite_eq_left h, hz]
    rfl
  obtain ⟨_, hlabel, _⟩ := findOFindInfty_label_exists_unique zigzag zigzag_oneEnded
    zigzag_hI zigzag_hD zigzag_distinct (u := [1]) ((present_zigzag _).mpr rfl)
  rcases hlabel with ⟨_, hnone⟩ | ⟨hnone, _⟩
  · rw [he] at hnone
    cases hnone
  · simp [findOFindLabelInfty, hnone, he]

private theorem zig_label_two : findOFindLabelInfty zigzag [1, 1] = some 2 := by
  classical
  have h : ∃ i, (findStep zigzag)^[i] [] = [1, 1] := ⟨1, by simpa using zig_find_root⟩
  have hz : Nat.find h = 1 := by
    refine (Nat.find_eq_iff h).mpr ⟨by simpa using zig_find_root, fun i hi => ?_⟩
    have hi₀ : i = 0 := by omega
    subst i
    simp
  simp [findOFindLabelInfty, findLabelInfty, h, hz]

private def zigLabelRadiusTwo (u : Address) : VertexLabel :=
  if u = [] then some 1 else if u = [1] then some 0 else some 2

private theorem zigzag_radiusTwo :
    pointedEVTruncate 2 (pointedFindOFindInfty (pointedShape zigzag)) =
      pointedEVTruncate 2 (pointedEVShape zigLabelRadiusTwo zigzag) := by
  rw [pointedFindOFindInfty_shape]
  change (_, pointedPlaneShape (markedTruncate 2 _)) = (_, pointedPlaneShape (markedTruncate 2 _))
  apply Prod.ext
  · exact zig_label_root
  · let t := truncate 2 zigzag.1
    change pointedPlaneMk ⟨t, edgeMarkVector t (fun u =>
      (zigzag.2 u, if u = [] then none else findOFindLabelInfty zigzag u))⟩ =
      pointedPlaneMk ⟨t, edgeMarkVector t (fun u =>
        (zigzag.2 u, if u = [] then none else zigLabelRadiusTwo u))⟩
    apply congrArg (fun v => pointedPlaneMk ⟨t, v⟩)
    apply edgeMarkVector_congr
    intro u hu
    let v := PlaneTree.positiveAddress u
    have huv := (PlaneTree.mem_vertices_iff _ _).mp (List.mem_of_mem_tail hu)
    obtain ⟨hv, hlen⟩ := (pointed_isVertex_truncate_iff zigzag.1 2 u).mp huv
    have hrep := (present_zigzag v).mp hv
    have hlen' : v.length ≤ 2 := by simpa [v, PlaneTree.positiveAddress] using hlen
    have he : v = [] ∨ v = [1] ∨ v = [1, 1] := by
      have hh : v.length = 0 ∨ v.length = 1 ∨ v.length = 2 := by omega
      rcases hh with hh | hh | hh
      · exact Or.inl (hrep.trans (by rw [hh]; rfl))
      · exact Or.inr (Or.inl (hrep.trans (by rw [hh]; rfl)))
      · exact Or.inr (Or.inr (hrep.trans (by rw [hh]; rfl)))
    change (zigzag.2 v, if v = [] then none else findOFindLabelInfty zigzag v) =
      (zigzag.2 v, if v = [] then none else zigLabelRadiusTwo v)
    rcases he with h | h | h <;> rw [h] <;>
      simp [zigLabelRadiusTwo, zig_label_one, zig_label_two]

example :
    Tendsto (fun n =>
      pointedEVTruncate 2 (pointedFindOFind ((n + 1) / 2) (n / 2) (pointedShape (zigzagAt n))))
      atTop (𝓝 (pointedEVTruncate 2 (pointedEVShape zigLabelRadiusTwo zigzag))) := by
  rw [← zigzag_radiusTwo]
  exact ((tendsto_pointedEV_iff (pointedFindOFindInfty (pointedShape zigzag))).mp
    zigzag_exploration_tendsto).2 2



private def increasingMark (u : Address) : ℝ :=
  1 - 1 / (u.length + 1 : ℝ)

private def increasingRay : EdgeMarkedTree ℝ :=
  (pathTree (fun _ => True) (by simp), increasingMark)

private theorem increasing_neighbors (d : ℕ) (v : Address) :
    TreeAdjacent increasingRay.1 (List.replicate d 1) v ↔
      (0 < d ∧ v = List.replicate (d - 1) 1) ∨ v = List.replicate (d + 1) 1 :=
  zigzag_neighbors d v

private theorem increasing_edge (d : ℕ) :
    edgeLabel increasingRay (List.replicate d 1) (List.replicate (d + 1) 1) =
      increasingMark (List.replicate (d + 1) 1) := by
  have h := (increasing_neighbors d (List.replicate (d + 1) 1)).mpr (Or.inr rfl)
  have hne : ¬(List.replicate d 1 ≠ [] ∧
      List.replicate (d + 1) 1 = (List.replicate d 1).dropLast) := by
    rintro ⟨-, heq⟩
    have hl := congrArg List.length heq
    simp at hl
    omega
  rw [edgeLabel, ite_eq_left h, ite_eq_right hne]
  rfl

private theorem increasing_edge_reverse (d : ℕ) :
    edgeLabel increasingRay (List.replicate (d + 1) 1) (List.replicate d 1) =
      increasingMark (List.replicate (d + 1) 1) := by
  have h : TreeAdjacent increasingRay.1 (List.replicate (d + 1) 1) (List.replicate d 1) :=
    (increasing_neighbors (d + 1) (List.replicate d 1)).mpr
      (Or.inl ⟨Nat.succ_pos d, by simp⟩)
  have hc : List.replicate (d + 1) 1 ≠ [] ∧
      List.replicate d 1 = (List.replicate (d + 1) 1).dropLast :=
    ⟨List.replicate_succ_ne_nil, by simp⟩
  rw [edgeLabel, ite_eq_left h, ite_eq_left hc]
  rfl

private theorem increasing_strict (d : ℕ) :
    increasingMark (List.replicate d 1) < increasingMark (List.replicate (d + 1) 1) := by
  have hd : (d + 1 : ℝ) < d + 2 := by exact_mod_cast Nat.lt_succ_self (d + 1)
  have hi : 1 / (d + 2 : ℝ) < 1 / (d + 1 : ℝ) :=
    one_div_lt_one_div_of_lt (by positivity) hd
  simp only [increasingMark, List.length_replicate, Nat.cast_add, Nat.cast_one]
  convert sub_lt_sub_left hi (1 : ℝ) using 1
  all_goals norm_num [increasingMark]
  all_goals ring

private def increasingEligible (b : Option ℝ) (v w : Address) : Prop :=
  TreeAdjacent increasingRay.1 v w ∧ ∀ r, b = some r → r < edgeLabel increasingRay v w

private def increasingCandidate (b : Option ℝ) (v w : Address) : Prop :=
  increasingEligible b v w ∧ ∀ z, increasingEligible b v z →
    edgeLabel increasingRay v w ≤ edgeLabel increasingRay v z

private def increasingTransition (s t : Option ℝ × Address) : Prop :=
  (∃! w, increasingCandidate s.1 s.2 w) ∧ increasingCandidate s.1 s.2 t.2 ∧
    t.1 = some (edgeLabel increasingRay s.2 t.2)

private def increasingState (d : ℕ) : Option ℝ × Address :=
  (if d = 0 then none else some (increasingMark (List.replicate d 1)),
    List.replicate d 1)

private theorem increasing_eligible_next (d : ℕ) :
    increasingEligible (increasingState d).1 (List.replicate d 1)
      (List.replicate (d + 1) 1) := by
  refine ⟨(increasing_neighbors d _).mpr (Or.inr rfl), ?_⟩
  intro r hr
  by_cases hd : d = 0
  · subst d
    simp [increasingState] at hr
  · have hb : some (increasingMark (List.replicate d 1)) = some r := by
      simpa [increasingState, hd] using hr
    obtain rfl := Option.some.inj hb
    rw [increasing_edge]
    exact increasing_strict d

private theorem increasing_eligible_unique (d : ℕ) (z : Address)
    (hz : increasingEligible (increasingState d).1 (List.replicate d 1) z) :
    z = List.replicate (d + 1) 1 := by
  rcases (increasing_neighbors d z).mp hz.1 with ⟨hd, rfl⟩ | rfl
  · have hb : (increasingState d).1 =
        some (increasingMark (List.replicate d 1)) := by
      simp [increasingState, Nat.ne_of_gt hd]
    have hlt : _ < _ := hz.2 _ hb
    have he := increasing_edge_reverse (d - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at he
    rw [he] at hlt
    exact (lt_irrefl _ hlt).elim
  · rfl

private theorem increasing_transition_next (d : ℕ) :
    increasingTransition (increasingState d) (increasingState (d + 1)) := by
  have hc : increasingCandidate (increasingState d).1 (List.replicate d 1)
      (List.replicate (d + 1) 1) := by
    refine ⟨increasing_eligible_next d, fun z hz => ?_⟩
    rw [increasing_eligible_unique d z hz]
  have hu : ∃! w, increasingCandidate (increasingState d).1 (List.replicate d 1) w :=
    ⟨List.replicate (d + 1) 1, hc, fun z hz => increasing_eligible_unique d z hz.1⟩
  refine ⟨hu, hc, ?_⟩
  simp [increasingState, increasing_edge]

private theorem increasingTransition_deterministic {s t u : Option ℝ × Address}
    (ht : increasingTransition s t) (hu : increasingTransition s u) : t = u := by
  obtain ⟨w, _, huniq⟩ := ht.1
  have haddr : t.2 = u.2 := (huniq _ ht.2.1).trans (huniq _ hu.2.1).symm
  apply Prod.ext
  · rw [ht.2.2, hu.2.2, haddr]
  · exact haddr

example : ¬∃ w, FindReaches increasingRay [] w := by
  rintro ⟨w, h⟩
  obtain ⟨b, hchain, _, hstop⟩ := (findReaches_iff _ _ _).mp h
  change Relation.ReflTransGen increasingTransition (increasingState 0) (b, w) at hchain
  have hstate : ∀ {t : Option ℝ × Address},
      Relation.ReflTransGen increasingTransition (increasingState 0) t →
        ∃ d, t = increasingState d := by
    intro t ht
    induction ht with
    | refl => exact ⟨0, rfl⟩
    | @tail a b hab hstep ih =>
      obtain ⟨d, rfl⟩ := ih
      exact ⟨d + 1, increasingTransition_deterministic hstep (increasing_transition_next d)⟩
  obtain ⟨d, hd⟩ := hstate hchain
  cases hd
  exact hstop _ (increasing_eligible_next d)

example : findStep increasingRay [] = [] := by
  apply findStep_eq_self
  intro h
  exact (show ¬∃ w, FindReaches increasingRay [] w from by
    rintro ⟨w, hw⟩
    obtain ⟨b, hchain, _, hstop⟩ := (findReaches_iff _ _ _).mp hw
    change Relation.ReflTransGen increasingTransition (increasingState 0) (b, w) at hchain
    have hstate : ∀ {t : Option ℝ × Address},
        Relation.ReflTransGen increasingTransition (increasingState 0) t →
          ∃ d, t = increasingState d := by
      intro t ht
      induction ht with
      | refl => exact ⟨0, rfl⟩
      | @tail a b hab hstep ih =>
        obtain ⟨d, rfl⟩ := ih
        exact ⟨d + 1, increasingTransition_deterministic hstep (increasing_transition_next d)⟩
    obtain ⟨d, hd⟩ := hstate hchain
    cases hd
    exact hstop _ (increasing_eligible_next d)) h.exists

example : ¬NoInfiniteIncreasingPath increasingRay := by
  intro h
  apply h
  refine ⟨fun d => List.replicate d 1, ?_, fun d => ?_⟩
  · intro i j hij
    simpa using congrArg List.length hij
  · refine ⟨(increasing_neighbors d _).mpr (Or.inr rfl), ?_⟩
    rw [increasing_edge d, increasing_edge (d + 1)]
    exact increasing_strict (d + 1)

private theorem replantPresent_finite (t : PlaneTree) (u : Address) :
    Present t.toLocallyFinite u ↔ u ∈ t.vertices.map PlaneTree.positiveAddress := by
  constructor
  · intro h
    obtain ⟨v, rfl⟩ := PlaneTree.exists_positiveAddress_of_present h
    exact List.mem_map.mpr ⟨v, (PlaneTree.mem_vertices_iff _ _).mpr
      ((PlaneTree.present_toLocallyFinite _ _).mp h), rfl⟩
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact (PlaneTree.present_toLocallyFinite _ _).mpr ((PlaneTree.mem_vertices_iff _ _).mp hv)

private def replantFixturePlane : PlaneTree := .node [.leaf, .node [.leaf]]
private def replantFixtureReversePlane : PlaneTree := .node [.node [.leaf], .leaf]

private def replantFixture : EdgeMarkedTree ℝ := (replantFixturePlane.toLocallyFinite, fun _ => 1)
private def replantFixtureReverse : EdgeMarkedTree ℝ :=
  (replantFixtureReversePlane.toLocallyFinite, fun _ => 1)

private def replantFixtureSwap : Address → Address
  | 1 :: u => 2 :: u
  | 2 :: u => 1 :: u
  | u => u

private def replantFixtureEquiv : Address ≃ Address where
  toFun := replantFixtureSwap
  invFun := replantFixtureSwap
  left_inv u := by
    rcases u with _ | ⟨i, u⟩
    · rfl
    · cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i =>
          cases i with
          | zero => rfl
          | succ i => rfl
  right_inv u := by
    rcases u with _ | ⟨i, u⟩
    · rfl
    · cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i =>
          cases i with
          | zero => rfl
          | succ i => rfl

private theorem replantFixture_present (u : Address) :
    Present replantFixture.1 u ↔ u = [] ∨ u = [1] ∨ u = [2] ∨ u = [2, 1] := by
  change Present replantFixturePlane.toLocallyFinite u ↔ _
  rw [replantPresent_finite]
  simp [replantFixturePlane, PlaneTree.positiveAddress]

private theorem replantFixtureReverse_present (u : Address) :
    Present replantFixtureReverse.1 u ↔ u = [] ∨ u = [1] ∨ u = [1, 1] ∨ u = [2] := by
  change Present replantFixtureReversePlane.toLocallyFinite u ↔ _
  rw [replantPresent_finite]
  simp [replantFixtureReversePlane, PlaneTree.positiveAddress]

private theorem replantFixtureMarkedIso : PointedMarkedIso replantFixture
    replantFixtureReverse := by
  have hp (u : Address) : Present replantFixture.1 u ↔
      Present replantFixtureReverse.1 (replantFixtureSwap u) := by
    rw [replantFixture_present, replantFixtureReverse_present]
    rcases u with _ | ⟨i, u⟩
    · simp [replantFixtureSwap]
    · cases i with
      | zero => simp [replantFixtureSwap]
      | succ i =>
        cases i with
        | zero => simp [replantFixtureSwap]
        | succ i =>
          cases i with
          | zero => simp [replantFixtureSwap]
          | succ i => simp [replantFixtureSwap]
  let e := replantFixtureEquiv.subtypeEquiv hp
  refine ⟨e, ?_, ?_⟩
  · constructor
    · apply Subtype.ext
      rfl
    · rintro ⟨u, hu⟩ ⟨v, hv⟩
      change TreeAdjacent replantFixture.1 u v ↔ TreeAdjacent replantFixtureReverse.1
        (replantFixtureSwap u) (replantFixtureSwap v)
      rw [replantFixture_present] at hu
      rw [replantFixture_present] at hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        simp [replantFixtureSwap, TreeAdjacent] <;>
        norm_num [replantFixture, replantFixtureReverse, replantFixturePlane,
          replantFixtureReversePlane, degree, child, PlaneTree.toLocallyFinite,
          PlaneTree.offspringAt, PlaneTree.rootDegree]
  · intro u hu hne
    rfl

private theorem replantFixture_shape :
    pointedShape replantFixtureReverse = pointedShape replantFixture :=
  (pointedShape_eq_iff _ _).mpr (by
    obtain ⟨e, he, _⟩ := replantFixtureMarkedIso
    refine ⟨e.symm, ⟨?_, ?_⟩, fun _ _ _ => rfl⟩
    · apply e.injective
      rw [e.apply_symm_apply]
      exact he.1.symm
    · intro u v
      have huv := he.2 (e.symm u) (e.symm v)
      rw [e.apply_symm_apply u, e.apply_symm_apply v] at huv
      exact huv.symm)

private theorem replantFixture_truncate_ne :
    truncate 2 replantFixtureReverse.1 ≠ truncate 2 replantFixture.1 := by
  intro h
  have hc := congrArg (fun t : PlaneTree => t.children[0]?.map PlaneTree.rootDegree) h
  have hrev : child replantFixtureReverse.1 1 =
      (PlaneTree.node [PlaneTree.leaf]).toLocallyFinite := by
    apply PlaneTree.child_toLocallyFinite 0
    rfl
  have hbase : child replantFixture.1 1 = PlaneTree.leaf.toLocallyFinite := by
    apply PlaneTree.child_toLocallyFinite 0
    rfl
  norm_num [replantFixtureReverse, replantFixture, replantFixtureReversePlane,
    replantFixturePlane, truncate, PlaneTree.rootDegree] at hc
  change degree (child replantFixtureReverse.1 1) = degree (child replantFixture.1 1) at hc
  rw [hrev, hbase] at hc
  norm_num at hc

example : ∃ z : ℕ → EdgeMarkedTree ℝ,
    (∀ᶠ n in atTop, PointedMarkedIso (z n) replantFixtureReverse) ∧
    (∀ᶠ n in atTop, truncate 2 (z n).1 = truncate 2 replantFixture.1) ∧
    (∀ u, Tendsto (fun n => (z n).2 u) atTop (𝓝 (replantFixture.2 u))) ∧
    ∃ n, z n ≠ replantFixtureReverse := by
  have hq : Tendsto (fun _ : ℕ => pointedShape replantFixtureReverse) atTop
      (𝓝 (pointedShape replantFixture)) := by
    rw [← replantFixture_shape]
    exact tendsto_const_nhds
  obtain ⟨z, hi, ht, hm⟩ := exists_replant_tendsto_of_tendsto_pointedShape hq 2
  refine ⟨z, hi, ht, hm, ?_⟩
  obtain ⟨n, hn⟩ := ht.exists
  refine ⟨n, fun heq => replantFixture_truncate_ne ?_⟩
  rw [← heq]
  exact hn

end BGW.Spine

end
