/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.Cactus
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Parity counts in plane trees

Private parent–child and parity decompositions used by the scoop component-tree proofs.
-/

@[expose] public section

noncomputable section

open BGW.PlaneTree BGW.Looptrees

namespace BGW.RandomMaps

open scoped Classical in
private def whiteBlackEquiv (t : PlaneTree) : WhiteVertex t ⊕ BlackVertex t ≃ t.Vertex :=
  let E : {v : t.Vertex // ¬ Even v.1.length} ≃ BlackVertex t :=
    Equiv.subtypeEquivRight fun _ => Nat.not_even_iff_odd
  (Equiv.sumCongr (Equiv.refl (WhiteVertex t)) E.symm :
    WhiteVertex t ⊕ BlackVertex t ≃
      {v : t.Vertex // Even v.1.length} ⊕ {v : t.Vertex // ¬ Even v.1.length}).trans
    (Equiv.sumCompl fun v : t.Vertex => Even v.1.length)

open scoped Classical in
private def whiteChild (t : PlaneTree) (w : WhiteVertex t)
    (i : Fin (childCount t w.1.1)) : BlackVertex t :=
  ⟨⟨w.1.1 ++ [(i : ℕ)], by
    obtain ⟨s, hs⟩ := w.1.2
    apply (isVertex_append_singleton_iff hs (i : ℕ)).2
    have hi := i.isLt
    unfold childCount at hi
    simpa only [hs, Option.map_some, Option.getD_some] using hi⟩, by
    simpa only [List.length_append, List.length_singleton] using w.2.add_one⟩

open scoped Classical in
private def whiteChildBlackEquiv (t : PlaneTree) :
    (Σ w : WhiteVertex t, Fin (childCount t w.1.1)) ≃ BlackVertex t where
  toFun x := whiteChild t x.1 x.2
  invFun b :=
    let hne : b.1.1 ≠ [] := by
      intro h
      have hb := b.2
      rw [h] at hb
      simp at hb
    let i := b.1.1.getLast hne
    ⟨blackParent t b, ⟨i, by
      have hbv : t.IsVertex (b.1.1.dropLast ++ [i]) := by
        rw [List.dropLast_append_getLast hne]
        exact b.1.2
      obtain ⟨s, hs⟩ := (blackParent t b).1.2
      have hi := (isVertex_append_singleton_iff hs i).1 hbv
      simpa [childCount, hs] using hi⟩⟩
  left_inv := by
    rintro ⟨w, i⟩
    dsimp
    have hw : blackParent t (whiteChild t w i) = w := by
      apply Subtype.ext
      apply Subtype.ext
      simp [blackParent, whiteChild]
    apply Sigma.ext hw
    apply (Fin.heq_ext_iff (congrArg (fun w : WhiteVertex t => childCount t w.1.1) hw)).2
    simp [whiteChild]
  right_inv := by
    intro b
    let hne : b.1.1 ≠ [] := by
      intro h
      have hb := b.2
      rw [h] at hb
      simp at hb
    apply Subtype.ext
    apply Subtype.ext
    change b.1.1.dropLast ++ [b.1.1.getLast hne] = b.1.1
    exact List.dropLast_append_getLast hne

private theorem finsum_childCount_whiteVertex_aux (t : PlaneTree) :
    ∑ᶠ w : WhiteVertex t, childCount t w.1.1 = Nat.card (BlackVertex t) := by
  classical
  let _ : Finite (WhiteVertex t) :=
    Finite.of_injective (fun w : WhiteVertex t => w.1) Subtype.val_injective
  let _ : Finite (BlackVertex t) :=
    Finite.of_injective (fun b : BlackVertex t => b.1) Subtype.val_injective
  let _ := Fintype.ofFinite (WhiteVertex t)
  let _ := Fintype.ofFinite (BlackVertex t)
  have hc := Fintype.card_congr (whiteChildBlackEquiv t)
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  simpa only [Fintype.card_sigma, Fintype.card_fin] using hc

private theorem finsum_one_add_childCount_whiteVertex_aux (t : PlaneTree) :
    ∑ᶠ w : WhiteVertex t, (1 + childCount t w.1.1) = t.size := by
  classical
  let _ : Finite (WhiteVertex t) :=
    Finite.of_injective (fun w : WhiteVertex t => w.1) Subtype.val_injective
  let _ : Finite (BlackVertex t) :=
    Finite.of_injective (fun b : BlackVertex t => b.1) Subtype.val_injective
  let _ := Fintype.ofFinite (WhiteVertex t)
  rw [finsum_add_distrib (Set.finite_univ.subset (Set.subset_univ _))
    (Set.finite_univ.subset (Set.subset_univ _)), finsum_childCount_whiteVertex_aux]
  have hone : (∑ᶠ _ : WhiteVertex t, (1 : ℕ)) = Nat.card (WhiteVertex t) := by
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
    simp
  rw [hone]
  have hc := Nat.card_congr (whiteBlackEquiv t)
  rw [Nat.card_sum] at hc
  have hcard : Nat.card t.Vertex = t.size := by
    rw [Nat.card_eq_fintype_card]
    exact BGW.ContinuumTrees.FiniteTree.card_vertex t
  rw [← hcard]
  exact hc


private theorem finsum_childCount_vertex_aux (t : PlaneTree) :
    ∑ᶠ v : t.Vertex, childCount t v.1 = t.size - 1 := by
  classical
  rw [finsum_eq_sum_of_fintype]
  have hsum :
      (∑ v : t.Vertex, childCount t v.1) = t.degrees.sum := by
    rw [← (Equiv.sum_comp t.dfsEquiv (fun v => childCount t v.1))]
    calc
      _ = ∑ i : Fin t.size, t.degrees[i.1]'(by
          simpa only [length_degrees] using i.2) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact childCount_dfsEquiv t i
      _ = ∑ i : Fin t.degrees.length, t.degrees[i.1] := by
        apply Fintype.sum_equiv (finCongr (length_degrees t).symm)
        intro i
        rfl
      _ = (List.ofFn fun i : Fin t.degrees.length => t.degrees[i.1]).sum :=
        List.sum_ofFn.symm
      _ = t.degrees.sum := by rw [List.ofFn_getElem]
  have h := t.sum_degrees_add_one
  omega

private theorem finsum_one_add_childCount_vertex_aux (t : PlaneTree) :
    ∑ᶠ v : t.Vertex, (1 + childCount t v.1) = t.size + (t.size - 1) := by
  classical
  rw [finsum_add_distrib (Set.finite_univ.subset (Set.subset_univ _))
    (Set.finite_univ.subset (Set.subset_univ _)), finsum_childCount_vertex_aux]
  congr 1
  rw [finsum_eq_sum_of_fintype]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    BGW.ContinuumTrees.FiniteTree.card_vertex, Nat.cast_id]

private theorem finsum_one_add_childCount_blackVertex_aux (t : PlaneTree) :
    ∑ᶠ b : BlackVertex t, (childCount t b.1.1 + 1) = t.size - 1 := by
  classical
  let _ : Finite (WhiteVertex t) :=
    Finite.of_injective (fun w : WhiteVertex t => w.1) Subtype.val_injective
  let _ : Finite (BlackVertex t) :=
    Finite.of_injective (fun b : BlackVertex t => b.1) Subtype.val_injective
  let _ := Fintype.ofFinite (WhiteVertex t)
  let _ := Fintype.ofFinite (BlackVertex t)
  have hpartition :
      (∑ᶠ w : WhiteVertex t, (1 + childCount t w.1.1)) +
        ∑ᶠ b : BlackVertex t, (childCount t b.1.1 + 1) =
        ∑ᶠ v : t.Vertex, (1 + childCount t v.1) := by
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype]
    rw [← Equiv.sum_comp (whiteBlackEquiv t) (fun v => 1 + childCount t v.1)]
    simp only [Fintype.sum_sum_type]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro w hw
      rfl
    · apply Finset.sum_congr rfl
      intro b hb
      exact Nat.add_comm _ _
  have hwhite := finsum_one_add_childCount_whiteVertex_aux t
  have hall := finsum_one_add_childCount_vertex_aux t
  rw [hwhite, hall] at hpartition
  omega

end BGW.RandomMaps

end
