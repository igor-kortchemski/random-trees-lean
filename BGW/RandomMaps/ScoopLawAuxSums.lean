/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Auxiliary sums over finite products

Product formulas used when summing independently over filling choices.
-/

public section

noncomputable section

open scoped ENNReal BigOperators Classical

namespace BGW.RandomMaps

private theorem tsum_optionScoopLaw {α : Type*} (f : Option α → ℝ≥0∞) :
    (∑' M : Option α, f M) = f none + ∑' M : α, f (some M) := by
  classical
  let E : {M : Option α // M ≠ none} ≃ α :=
    { toFun := fun M => M.1.get (by simpa [Option.isSome_iff_ne_none] using M.2)
      invFun := fun M => ⟨some M, by simp⟩
      left_inv := by
        rintro ⟨(_ | M), hM⟩
        · exact (hM rfl).elim
        · rfl
      right_inv := fun _ => rfl }
  rw [ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  calc
    (∑' M : Option α, @ite ℝ≥0∞ (M = none)
        (Classical.propDecidable (M = none)) 0 (f M)) =
        ∑' M : Option α, Set.indicator {none}ᶜ f M := by
      apply tsum_congr
      intro M
      simp [Set.indicator]
    _ = ∑' M : {M : Option α // M ≠ none}, f M.1 := by
      exact (tsum_subtype {none}ᶜ f).symm
    _ = ∑' M : α, f (some M) := by
      simpa [E] using E.tsum_eq (fun M => f (some M))

private theorem tsum_fin_prod {n : ℕ} (M : Fin n → Type*)
    (v : ∀ i, M i → ℝ≥0∞) :
    (∑' f : (∀ i, M i), ∏ i, v i (f i)) = ∏ i, ∑' x : M i, v i x := by
  classical
  induction n with
  | zero =>
    let f : ∀ i : Fin 0, M i := fun i => (Fin.elim0 i : M i)
    rw [tsum_eq_single f (fun g hg => absurd (Subsingleton.elim g f) hg)]
    simp
  | succ n ih =>
    let E := (Fin.consEquiv M).symm
    calc
      (∑' f : (∀ i : Fin (n + 1), M i), ∏ i, v i (f i)) =
          ∑' p : M 0 × (∀ i : Fin n, M i.succ),
            v 0 p.1 * ∏ i, v i.succ (p.2 i) := by
        rw [← E.tsum_eq (fun p => v 0 p.1 * ∏ i, v i.succ (p.2 i))]
        apply tsum_congr
        intro f
        simp [E, Fin.prod_univ_succ, Fin.tail]
      _ = (∑' x : M 0, v 0 x) *
          ∑' p : (∀ i : Fin n, M i.succ), ∏ i, v i.succ (p i) := by
        rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
        calc
          _ = ∑' p : (∀ i : Fin n, M i.succ),
              (∑' x : M 0, v 0 x) * ∏ i, v i.succ (p i) := by
            apply tsum_congr
            intro p
            simpa using (ENNReal.tsum_mul_right (f := fun x : M 0 => v 0 x)
              (a := ∏ i, v i.succ (p i)))
          _ = _ := ENNReal.tsum_mul_left
      _ = _ := by rw [ih, Fin.prod_univ_succ]

private theorem tsum_pi_prod {ι : Type*} [Fintype ι] (M : ι → Type*)
    (v : ∀ i, M i → ℝ≥0∞) :
    (∑' f : (∀ i, M i), ∏ i, v i (f i)) = ∏ i, ∑' x : M i, v i x := by
  classical
  let e := (Fintype.equivFin ι).symm
  let E := Equiv.piCongrLeft M e
  calc
    (∑' f : (∀ j, M j), ∏ j, v j (f j)) =
        ∑' f : (∀ i, M (e i)), ∏ j, v j ((E f) j) :=
      (E.tsum_eq (fun g => ∏ j, v j (g j))).symm
    _ = ∑' f : (∀ i, M (e i)), ∏ i, v (e i) (f i) := by
      apply tsum_congr
      intro f
      rw [← e.prod_comp]
      apply Finset.prod_congr rfl
      intro i _
      rw [Equiv.piCongrLeft_apply_apply]
    _ = ∏ i, ∑' x : M (e i), v (e i) x := tsum_fin_prod _ _
    _ = _ := e.prod_comp (fun j => ∑' x : M j, v j x)

end BGW.RandomMaps

end
