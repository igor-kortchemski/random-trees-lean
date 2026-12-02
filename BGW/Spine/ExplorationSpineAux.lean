/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.OneEnded
import BGW.Spine.ExplorationCore
import all BGW.Spine.ExplorationCycleAux
import all BGW.Spine.ExplorationFiniteCycleAux
import all BGW.Spine.ExplorationCrossingAux

/-!
# Finite cuts along the unique ray

Every cut at a ray edge leaves finitely many vertices on the root side.
Finite cycle coverage and local determination then give coverage in the infinite tree.
-/

noncomputable section

open Set BGW BGW.LocallyFinite

namespace BGW.Spine

private theorem rayCut_length (r : ℕ → ℕ) (n : ℕ) : (rayAddress r n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rayAddress, ih]

private theorem rayCut_present_append (T : Tree) (u v : Address) :
    Present T (u ++ v) ↔ Present T u ∧ Present (subtree T u) v := by
  induction u generalizing T with
  | nil => simp
  | cons j u ih =>
    simp only [List.cons_append, present_cons, ih]
    change (1 ≤ j ∧ j ≤ degree T ∧ Present (child T j) u ∧
        Present (subtree (child T j) u) v) ↔
      (1 ≤ j ∧ j ≤ degree T ∧ Present (child T j) u) ∧
        Present (subtree (child T j) u) v
    simp only [and_assoc]

private theorem rayCut_offSpine_finite {T : Tree} {r : ℕ → ℕ}
    (hr : IsInfiniteRay T r) (huniq : ∀ s, IsInfiniteRay T s → s = r)
    (n j : ℕ) (hj : j ≠ r n) (hp : Present T (rayAddress r n ++ [j])) :
    FiniteVertices (subtree T (rayAddress r n ++ [j])) := by
  by_contra hf
  obtain ⟨s, hs⟩ := (exists_infiniteRay_iff_not_finiteVertices _).mpr hf
  let t : ℕ → ℕ := fun d => if d < n then r d else if d = n then j else s (d - (n + 1))
  have hpre : ∀ d ≤ n, rayAddress t d = rayAddress r d := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [rayAddress, rayAddress, ih (by omega)]
      simp [t, show d < n by omega]
  have ht₀ : t n = j := by simp [t]
  have hpost (k : ℕ) : rayAddress t (n + 1 + k) =
      (rayAddress r n ++ [j]) ++ rayAddress s k := by
    induction k with
    | zero => simp [rayAddress, hpre n le_rfl, ht₀]
    | succ k ih =>
      rw [Nat.add_succ, rayAddress, rayAddress, ih, List.append_assoc]
      have htk : t (n + 1 + k) = s k := by
        simp [t, show ¬n + 1 + k < n by omega, show n + 1 + k ≠ n by omega,
          show n + 1 + k - (n + 1) = k by omega]
      rw [htk]
  have ht : IsInfiniteRay T t := by
    intro d
    by_cases hd : d ≤ n
    · rw [hpre d hd]
      exact hr d
    · rw [show d = n + 1 + (d - (n + 1)) by omega, hpost]
      exact (rayCut_present_append T _ _).mpr ⟨hp, hs _⟩
  exact hj (ht₀.symm.trans (congrFun (huniq t ht) n))

private theorem finite_rootSide {T : Tree} (hone : OneEnded T)
    {r : ℕ → ℕ} (hr : IsInfiniteRay T r) (n : ℕ) :
    {u : Address | Present T u ∧ ¬ rayAddress r n <+: u}.Finite := by
  induction n with
  | zero => simp [rayAddress]
  | succ n ih =>
    let a := rayAddress r n
    let J := {j : ℕ | Present T (a ++ [j]) ∧ j ≠ r n}
    let branches : ℕ → Set Address := fun j =>
      (fun v => a ++ j :: v) '' {v | Present (subtree T (a ++ [j])) v}
    have hJ : J.Finite := (Set.finite_Iic (degree (subtree T a))).subset fun j hj =>
      ((rayCut_present_append T a [j]).mp hj.1).2.2.1
    have hB : (⋃ j ∈ J, branches j).Finite := hJ.biUnion fun j hj => by
      have huniq : ∀ s, IsInfiniteRay T s → s = r := by
        obtain ⟨t, _, ht⟩ := hone
        exact fun s hs => (ht s hs).trans (ht r hr).symm
      exact (rayCut_offSpine_finite hr huniq n j hj.2 hj.1).image _
    apply ((ih.union (Set.finite_singleton a)).union hB).subset
    intro u hu
    change Present T u ∧ ¬ (a ++ [r n]) <+: u at hu
    by_cases hpre : a <+: u
    · obtain ⟨v, rfl⟩ := hpre
      cases v with
      | nil => exact Or.inl (Or.inr (by simp))
      | cons j v =>
        apply Or.inr
        have happ := (rayCut_present_append T a (j :: v)).mp hu.1
        have hj : j ∈ J := ⟨(rayCut_present_append T a [j]).mpr
          ⟨happ.1, happ.2.1, happ.2.2.1, trivial⟩,
          fun h => hu.2 ⟨v, by simp [h, List.append_assoc]⟩⟩
        have hv : Present (subtree T (a ++ [j])) v :=
          ((rayCut_present_append T (a ++ [j]) v).mp
            (by simpa only [List.append_assoc, List.singleton_append] using hu.1)).2
        exact Set.mem_iUnion₂.mpr ⟨j, hj, v, hv, rfl⟩
    · exact Or.inl (Or.inl ⟨hu.1, hpre⟩)

private def explorationTruncate (R : ℕ) (x : EdgeMarkedTree ℝ) : EdgeMarkedTree ℝ :=
  ((truncate R x.1).toLocallyFinite, x.2)

private theorem explorationTruncate_preserves {x : EdgeMarkedTree ℝ} {r R : ℕ} (hr : r ≤ R) :
    SamePresentWithin r x.1 (explorationTruncate R x).1 := by
  intro u hu
  exact ⟨fun h => present_truncate_of_present_of_length_le h (hu.trans hr),
    present_of_present_truncate⟩

private theorem explorationTruncate_large {x : EdgeMarkedTree ℝ} {r : ℕ → ℕ}
    (hr : IsInfiniteRay x.1 r) (R : ℕ) :
    R < vertexCount (explorationTruncate R x).1 := by
  let y := explorationTruncate R x
  let f : Fin (R + 1) → {u : Address // Present y.1 u} := fun i =>
    ⟨rayAddress r i.1, present_truncate_of_present_of_length_le (hr i.1)
      (by rw [rayCut_length]; omega)⟩
  have hfi : Function.Injective f := by
    intro i j h
    apply Fin.ext
    simpa only [f, Function.comp_apply, rayCut_length] using
      congrArg (List.length ∘ Subtype.val) h
  let hf := PlaneTree.finiteVertices_toLocallyFinite (truncate R x.1)
  let : Fintype {u : Address // Present y.1 u} := hf.fintype
  have hn := Fintype.card_le_of_injective f hfi
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← vertexCount_eq_natCard] at hn
  exact hn

private theorem findOrbit_covers {x : EdgeMarkedTree ℝ} (hone : OneEnded x.1)
    (hI : NoInfiniteIncreasingPath x) (hD : NoInfiniteDecreasingPath x)
    (hd : GenuineLabelsDistinct x) {u : Address} (hu : Present x.1 u) :
    (∃ i, (findStep x)^[i] [] = u) ∨ (∃ i, (ofindStep x)^[i + 1] [] = u) := by
  classical
  obtain ⟨r, hr⟩ := ExistsUnique.exists hone
  let n := u.length
  let a := rayAddress r n
  let S := {v : Address | Present x.1 v ∧ ¬ (a ++ [r n]) <+: v}
  have hS : S.Finite := finite_rootSide hone hr (n + 1)
  obtain ⟨R₁, h₁⟩ := locallyDetermined_iterates (inc := true)
    (no_infinite_findChain x hI) (S.ncard + 1)
  obtain ⟨R₂, h₂⟩ := locallyDetermined_iterates (inc := false)
    (no_infinite_ofindChain x hD) (S.ncard + 1)
  let R := max (max R₁ R₂) n
  let y := explorationTruncate R x
  have hR₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR₂ : R₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hfp : FiniteVertices y.1 := PlaneTree.finiteVertices_toLocallyFinite _
  have hyd : GenuineLabelsDistinct y := fun v w hv hw hp hq hne =>
    hd v w hv hw (present_of_present_truncate hp) (present_of_present_truncate hq) hne
  have hyu : Present y.1 u :=
    present_truncate_of_present_of_length_le hu (le_max_right _ _)
  have hu₀ : ¬ (a ++ [r n]) <+: u := by
    intro hp
    have hl := hp.length_le
    simp only [a, List.length_append, rayCut_length, List.length_singleton, n] at hl
    omega
  have hsub : ∀ v, Present y.1 v → ¬ (a ++ [r n]) <+: v → v ∈ S :=
    fun v hv hpre => ⟨present_of_present_truncate hv, hpre⟩
  rcases finite_findOrbit_near_root hfp hyd hS hsub hyu hu₀ with
    ⟨i, hi, hvisit⟩ | ⟨i, hi0, hi, hvisit⟩
  · left
    have heq := h₁ y (explorationTruncate_preserves hR₁) (fun _ _ _ _ => Iff.rfl) i (by omega)
    exact ⟨i, heq.symm.trans hvisit⟩
  · right
    have heq := h₂ y (explorationTruncate_preserves hR₂) (fun _ _ _ _ => Iff.rfl) i (by omega)
    exact ⟨i - 1, by rw [Nat.sub_add_cancel (by omega)]; exact heq.symm.trans hvisit⟩

private theorem findOrbit_disjoint {x : EdgeMarkedTree ℝ} {r : ℕ → ℕ}
    (hr : IsInfiniteRay x.1 r) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hd : GenuineLabelsDistinct x)
    (i j : ℕ) :
    (findStep x)^[i] [] ≠ (ofindStep x)^[j + 1] [] := by
  obtain ⟨R₁, h₁⟩ := locallyDetermined_iterates (inc := true)
    (no_infinite_findChain x hI) (i + 1)
  obtain ⟨R₂, h₂⟩ := locallyDetermined_iterates (inc := false)
    (no_infinite_ofindChain x hD) (j + 2)
  let R := max (max R₁ R₂) (i + j + 1)
  let y := explorationTruncate R x
  have hR₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR₂ : R₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hfp : FiniteVertices y.1 := PlaneTree.finiteVertices_toLocallyFinite _
  have hyd : GenuineLabelsDistinct y := fun v w hv hw hp hq hne =>
    hd v w hv hw (present_of_present_truncate hp) (present_of_present_truncate hq) hne
  have hN : i + j + 1 < vertexCount y.1 :=
    lt_of_le_of_lt (le_max_right _ _) (explorationTruncate_large hr R)
  intro heq
  have hf := h₁ y (explorationTruncate_preserves hR₁) (fun _ _ _ _ => Iff.rfl) i (by omega)
  have ho := h₂ y (explorationTruncate_preserves hR₂) (fun _ _ _ _ => Iff.rfl)
    (j + 1) (by omega)
  change (findStep y)^[i] [] = (findStep x)^[i] [] at hf
  change (ofindStep y)^[j + 1] [] = (ofindStep x)^[j + 1] [] at ho
  rw [← hf, ← ho] at heq
  exact finite_find_ofind_ne hfp hyd i j hN heq

end BGW.Spine

end
