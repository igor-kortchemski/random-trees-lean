/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-! Product laws for disjoint windows and choices based on the terminal window. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open MeasureTheory

lemma disjoint_window_law {ι : Type*} [Fintype ι] (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (width : ι → ℕ) (ix : (i : ι) × Fin (width i) → ℕ) (hix : Function.Injective ix) :
    (Measure.infinitePi fun _ : ℕ => ν).map (fun ω i j => ω (ix ⟨i, j⟩)) =
      Measure.pi fun i => Measure.pi fun _ : Fin (width i) => ν := by
  let flat : (ℕ → ℤ) → ((i : ι) × Fin (width i) → ℤ) := fun ω j => ω (ix j)
  let curry := MeasurableEquiv.piCurry (fun i (_ : Fin (width i)) => ℤ)
  have hf : Measurable flat := by fun_prop
  change (Measure.infinitePi fun _ : ℕ => ν).map (curry ∘ flat) = _
  rw [← Measure.map_map curry.measurable hf, show
    (Measure.infinitePi fun _ : ℕ => ν).map flat =
      Measure.infinitePi (fun _ : (i : ι) × Fin (width i) => ν) from
      Measure.map_infinitePi_infinitePi_of_inj hix]
  rw [show (Measure.infinitePi (fun _ : (i : ι) × Fin (width i) => ν)).map curry =
      Measure.infinitePi (fun i => Measure.infinitePi (fun _ : Fin (width i) => ν)) from
    Measure.infinitePi_map_piCurry (fun i (_ : Fin (width i)) => ν)]
  simp only [Measure.infinitePi_eq_pi]

/-- Choosing a window from its terminal data preserves the common law of the fixed choices. -/
lemma map_select_window {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (Q : Measure A) (chooseIndex : A → ℕ) (window : ℕ → Ω → A)
    (hmI : Measurable chooseIndex) (hmW : ∀ i, Measurable (window i))
    (hindex : ∀ i x, chooseIndex (window i x) = chooseIndex (window 0 x))
    (hlaw : ∀ i, P.map (window i) = Q) :
    P.map (fun x => window (chooseIndex (window 0 x)) x) = Q := by
  let F (x : Ω) := window (chooseIndex (window 0 x)) x
  let I (i : ℕ) : Set A := {y | chooseIndex y = i}
  have hmI' (i : ℕ) : MeasurableSet (I i) :=
    (measurableSet_singleton i).preimage hmI
  have hdecomp (s : Set A) :
      F ⁻¹' s = ⋃ i : ℕ, window i ⁻¹' (s ∩ I i) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, I, Set.mem_ofPred_eq, hindex]
    constructor
    · intro h
      exact ⟨chooseIndex (window 0 x), h, rfl⟩
    · rintro ⟨i, hi, he⟩
      simpa only [F, he] using hi
  have hmF : Measurable F := by
    intro s hs
    rw [hdecomp]
    exact MeasurableSet.iUnion fun i => (hs.inter (hmI' i)).preimage (hmW i)
  ext s hs
  have hdisj : Pairwise fun i j =>
      Disjoint (window i ⁻¹' (s ∩ I i)) (window j ⁻¹' (s ∩ I j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨_, (hi : chooseIndex (window i x) = i)⟩
      ⟨_, (hj : chooseIndex (window j x) = j)⟩
    exact hij ((hi.symm.trans (hindex i x)).trans ((hindex j x).symm.trans hj))
  have hdisj' : Pairwise fun i j => Disjoint (s ∩ I i) (s ∩ I j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro y ⟨_, (hi : chooseIndex y = i)⟩ ⟨_, (hj : chooseIndex y = j)⟩
    exact hij (hi.symm.trans hj)
  have hs' : s = ⋃ i : ℕ, s ∩ I i := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff, I, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨chooseIndex y, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  calc
    P.map F s = ∑' i, P (window i ⁻¹' (s ∩ I i)) := by
      rw [Measure.map_apply hmF hs, hdecomp, measure_iUnion hdisj]
      exact fun i => (hs.inter (hmI' i)).preimage (hmW i)
    _ = ∑' i, Q (s ∩ I i) := by
      apply tsum_congr
      intro i
      rw [← Measure.map_apply (hmW i) (hs.inter (hmI' i)), hlaw i]
    _ = Q s := by rw [← measure_iUnion hdisj' (fun i => hs.inter (hmI' i)), ← hs']

end BGW.LocallyFinite.NongenericHeight
