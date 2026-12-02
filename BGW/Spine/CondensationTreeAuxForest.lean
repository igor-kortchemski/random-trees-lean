/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericInvariance
public import BGW.Tree.ForestCycle
import all BGW.LocallyFinite.NongenericLocationAuxConcentration
import all BGW.LocallyFinite.NongenericLocationAuxWalkProbability

/-!
# Free forest words for condensation

The middle iid block decodes into a forest with enough components that the terminal spine degree
strictly exceeds all degrees in the free forest and the fixed parts of the decoration.
-/

@[expose] public section

namespace BGW.Spine.CondensationTreeAux

open BGW.LocallyFinite BGW.Probability.WordStatistics
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

/-- A decodable free forest whose root of attachment strictly dominates the other degrees. -/
def FreeForestWord (ds : List ℕ) (q : ℕ) {n : ℕ} (z : Fin n → ℤ) : Prop :=
  ∃ f : PlaneForest, 0 < f.length ∧ PlaneForest.increments f = List.ofFn z ∧
    ∀ d ∈ ds ++ PlaneForest.degrees f, d < q + f.length

private theorem forest_steps (f : PlaneForest) :
    PlaneForest.increments f = f.degrees.map (fun d : ℕ => (d : ℤ) - 1) := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    change t.increments ++ PlaneForest.increments f =
      (t.degrees ++ PlaneForest.degrees f).map (fun d : ℕ => (d : ℤ) - 1)
    rw [List.map_append, ih]
    rfl

private theorem support_code {n : ℕ} {z : Fin n → ℤ} (hz : ∀ i, -1 ≤ z i) {ℓ : ℕ}
    (hsum : (List.ofFn z).sum = -(ℓ : ℤ)) :
    reverseNegativeInt z ↔ IsForestCode ℓ (List.ofFn z) := by
  let ω (i : Fin n) := (z i + 1).toNat
  have hω (i : Fin n) : (ω i : ℤ) - 1 = z i := by
    dsimp [ω]
    have := hz i
    omega
  have hword : stepWord ω = List.ofFn z := by simp [stepWord, hω]
  have hneg : reverseNegative ω ↔ reverseNegativeInt z := by
    unfold reverseNegative reverseNegativeInt
    rw [List.map_reverse, List.map_ofFn, show (fun d : ℕ => (d : ℤ) - 1) ∘ ω = z from funext hω]
  rw [← hneg, ← hword]
  exact reverseNegative_iff_isForestCode ω (hword.symm ▸ hsum)

private theorem free_subset_reverse {ds : List ℕ} {q n : ℕ} :
    {z : Fin n → ℤ | FreeForestWord ds q z} ⊆ {z | reverseNegativeInt z} := by
  rintro z ⟨f, hf, hword, -⟩
  have hs : ∀ i, -1 ≤ z i := by
    intro i
    have hi : z i ∈ PlaneForest.increments f := hword.symm ▸ List.mem_ofFn.mpr ⟨i, rfl⟩
    rw [forest_steps] at hi
    obtain ⟨d, -, hd⟩ := List.mem_map.mp hi
    omega
  have hcode : IsForestCode f.length (List.ofFn z) :=
    (PlaneForest.isForestCode_iff_existsUnique (by omega) _).2
      ⟨f, ⟨rfl, hword⟩, fun g hg => PlaneForest.increments_injective (hg.2.trans hword.symm)⟩
  exact (support_code hs hcode.2.1).2 hcode

private theorem free_of_bounds {n q : ℕ} {ds : List ℕ} {z : Fin n → ℤ} (hz : ∀ i, -1 ≤ z i)
    (hneg : reverseNegativeInt z) {a : ℝ} (ha : 0 ≤ a)
    (hsum : a < -(∑ i, (z i : ℝ))) (hfixed : ∀ d ∈ ds, (d : ℝ) ≤ a)
    (hmax : ∀ i, (z i : ℝ) + 1 ≤ a) : FreeForestWord ds q z := by
  let s := (List.ofFn z).sum
  have hs : (s : ℝ) = ∑ i, (z i : ℝ) := by simp [s, List.sum_ofFn]
  have hslt : s < 0 := by
    have : (s : ℝ) < 0 := by linarith
    exact_mod_cast this
  let ℓ := (-s).toNat
  have hℓ : (ℓ : ℤ) = -s := Int.toNat_of_nonneg (by omega)
  have hℓpos : 0 < ℓ := by omega
  have hℓa : a < (ℓ : ℝ) := by
    have hcast : (ℓ : ℝ) = -(s : ℝ) := by exact_mod_cast hℓ
    linarith
  have hcode := (support_code hz (show (List.ofFn z).sum = -(ℓ : ℤ) by omega)).mp hneg
  obtain ⟨f, ⟨hf, hword⟩, -⟩ :=
    (PlaneForest.isForestCode_iff_existsUnique (by omega : 1 ≤ ℓ) _).mp hcode
  refine ⟨f, hf ▸ hℓpos, hword, fun d hd => ?_⟩
  suffices hd' : (d : ℝ) ≤ a by
    have : (d : ℝ) < f.length := by rw [hf]; exact hd'.trans_lt hℓa
    exact (show d < f.length by exact_mod_cast this).trans_le (Nat.le_add_left _ _)
  rcases List.mem_append.mp hd with hd | hd
  · exact hfixed d hd
  · have hm : (d : ℤ) - 1 ∈ List.ofFn z := by
      rw [← hword, forest_steps]
      exact List.mem_map_of_mem hd
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
    have hi' : (z i : ℝ) = (d : ℝ) - 1 := by exact_mod_cast hi
    linarith [hmax i]

/-- Strict dominance costs asymptotically zero mass in the free forest block. -/
theorem freeForestWord_limit {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ γ : ℝ} {L : ℝ → ℝ}
    (hμ : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) (hγpos : 0 < γ)
    (ds : List ℕ) (q : ℕ) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => incrementLaw μ).real
      {z | FreeForestWord ds q z}) atTop (𝓝 γ) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  let M (n : ℕ) := Measure.pi fun _ : Fin n => incrementLaw μ
  let A (n : ℕ) : Set (Fin n → ℤ) := {z | reverseNegativeInt z}
  let G (n : ℕ) : Set (Fin n → ℤ) := {z | FreeForestWord ds q z}
  let a (n : ℕ) : ℝ := (γ / 4) * ((n + 1 : ℕ) : ℝ)
  let B (n : ℕ) : Set (Fin n → ℤ) := {z | a n < |∑ i, ((z i : ℝ) + γ)|}
  let E (n : ℕ) : Set (Fin n → ℤ) := {z | ∃ i, a n < (z i : ℝ) + 1}
  have hAt : Tendsto (fun n => (M n).real (A n)) atTop (𝓝 γ) :=
    reverseNegativeInt_limit hμ hγ
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hBt : Tendsto (fun n => (M n).real (B n)) atTop (𝓝 0) := by
    simpa [M, B, a, Function.comp_def] using
      (tendsto_iid_centered_sum hμ hγ (show 0 < γ / 4 by positivity)).comp hshift
  have hEt : Tendsto (fun n => (M n).real (E n)) atTop (𝓝 0) := by
    simpa [M, E, a, Function.comp_def] using
      (tendsto_iid_large_count hμ (show 0 < γ / 4 by positivity)).comp hshift
  have hsupport (n : ℕ) : ∀ᵐ z ∂M n, ∀ i, -1 ≤ z i := by
    change ∀ᵐ z ∂(Measure.pi fun _ : Fin n => incrementLaw μ), ∀ i, -1 ≤ z i
    rw [← map_count_increments μ n, ae_map_iff (measurable_of_countable _).aemeasurable
      (Set.to_countable {z : Fin n → ℤ | ∀ i, -1 ≤ z i}).measurableSet]
    exact Filter.Eventually.of_forall fun ω i => by omega
  have hlarge : ∀ᶠ n in atTop, (listMaxDegree ds : ℝ) ≤ a n := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((listMaxDegree ds : ℝ) / (γ / 4))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hN' := (div_lt_iff₀ (show 0 < γ / 4 by positivity)).mp hN
    have hnn : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn.trans (Nat.le_succ n)
    dsimp [a]
    nlinarith
  have hbound : ∀ᶠ n in atTop, (M n).real (A n) - ((M n).real (B n) + (M n).real (E n))
      ≤ (M n).real (G n) := by
    filter_upwards [hlarge, eventually_ge_atTop 2] with n hn hn2
    have hinc : ∀ᵐ z ∂M n, z ∈ A n \ (B n ∪ E n) → z ∈ G n := by
      filter_upwards [hsupport n] with z hz hzA
      have hN : reverseNegativeInt z := hzA.1
      have hsum : |∑ i, ((z i : ℝ) + γ)| ≤ a n := by
        exact le_of_not_gt fun h => hzA.2 (Or.inl h)
      have hmax : ∀ i, (z i : ℝ) + 1 ≤ a n := fun i =>
        le_of_not_gt fun hi => hzA.2 (Or.inr ⟨i, hi⟩)
      have hfix (d : ℕ) (hd : d ∈ ds) : (d : ℝ) ≤ a n :=
        (by exact_mod_cast le_listMaxDegree_of_mem hd : (d : ℝ) ≤ listMaxDegree ds).trans hn
      refine free_of_bounds hz hN (by dsimp [a]; positivity) ?_ hfix hmax
      have hlow := (abs_le.mp hsum).2
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hlow
      have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      dsimp [a] at *
      push_cast at *
      nlinarith
    have hm : (M n).real (A n \ (B n ∪ E n)) ≤ (M n).real (G n) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hinc)
    have hadd := measureReal_sdiff_add_inter (μ := M n) (s := A n)
      ((Set.to_countable (B n)).measurableSet.union (Set.to_countable (E n)).measurableSet)
    have hi : (M n).real (A n ∩ (B n ∪ E n)) ≤ (M n).real (B n) + (M n).real (E n) :=
      (measureReal_mono Set.inter_subset_right (measure_ne_top _ _)).trans
        (measureReal_union_le _ _)
    linarith
  have hlow := hAt.sub (hBt.add hEt)
  simp only [add_zero, sub_zero] at hlow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hAt hbound
    (.of_forall fun n => measureReal_mono free_subset_reverse (measure_ne_top _ _))

private def blockEquiv (p q : ℕ) : ((Fin p → ℤ) × (Fin q → ℤ)) ≃ᵐ (Fin (p + q) → ℤ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => ℤ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (p + q) => ℤ) finSumFinEquiv)

private theorem blockEquiv_apply {p q : ℕ} (x : Fin p → ℤ) (y : Fin q → ℤ) :
    blockEquiv p q (x, y) = Fin.append x y := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [Fin.append_left, ← finSumFinEquiv_apply_left]
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin (p + q) => ℤ) finSumFinEquiv _ (Sum.inl k)
  · rw [Fin.append_right, ← finSumFinEquiv_apply_right]
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin (p + q) => ℤ) finSumFinEquiv _ (Sum.inr k)

private theorem blockEquiv_mass (ρ : Measure ℤ) [IsProbabilityMeasure ρ] (p q : ℕ)
    (U : Set (Fin p → ℤ)) (V : Set (Fin q → ℤ)) :
    (Measure.pi fun _ : Fin (p + q) => ρ) (blockEquiv p q '' (U ×ˢ V)) =
      (Measure.pi fun _ : Fin p => ρ) U * (Measure.pi fun _ : Fin q => ρ) V := by
  have hp : MeasurePreserving (blockEquiv p q)
      ((Measure.pi fun _ : Fin p => ρ).prod (Measure.pi fun _ : Fin q => ρ))
      (Measure.pi fun _ : Fin (p + q) => ρ) :=
    (measurePreserving_piCongrLeft (α := fun _ : Fin (p + q) => ℤ)
      (μ := fun _ : Fin (p + q) => ρ) finSumFinEquiv).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin p ⊕ Fin q => ρ))
  rw [← hp.map_eq, Measure.map_apply (blockEquiv p q).measurable
    (Set.to_countable _).measurableSet, Set.preimage_image_eq _ (blockEquiv p q).injective,
    Measure.prod_prod]

/-- A word with fixed end blocks and a middle block in the specified event at its length. -/
def WordBlock (x w : List ℤ) (H : (k : ℕ) → Set (Fin k → ℤ)) {n : ℕ} (y : Fin n → ℤ) : Prop :=
  ∃ k, ∃ z ∈ H k, List.ofFn y = x ++ List.ofFn z ++ w

private theorem wordBlock_eq (x w : List ℤ) (H : (k : ℕ) → Set (Fin k → ℤ)) (k : ℕ) :
    {y : Fin (x.length + k + w.length) → ℤ | WordBlock x w H y} =
      blockEquiv (x.length + k) w.length ''
        ((blockEquiv x.length k '' ({x.get} ×ˢ H k)) ×ˢ {w.get}) := by
  ext y
  constructor
  · rintro ⟨l, z, hz, hy⟩
    have hl : l = k := by
      have hlen := congrArg List.length hy
      simp only [List.length_append, List.length_ofFn] at hlen
      omega
    subst l
    refine ⟨(blockEquiv x.length k (x.get, z), w.get), ⟨⟨(x.get, z), ⟨rfl, hz⟩, rfl⟩, rfl⟩, ?_⟩
    apply List.ofFn_injective
    simpa only [blockEquiv_apply, List.ofFn_fin_append, List.ofFn_get] using hy.symm
  · rintro ⟨⟨_, _⟩, ⟨⟨⟨l, z⟩, ⟨hl, hz⟩, rfl⟩, hw⟩, rfl⟩
    change l = x.get at hl
    subst l
    refine ⟨k, z, hz, ?_⟩
    simp only [Set.mem_singleton_iff] at hw
    rw [hw, blockEquiv_apply, blockEquiv_apply, List.ofFn_fin_append, List.ofFn_fin_append,
      List.ofFn_get, List.ofFn_get]

private theorem wordAtom (ρ : Measure ℤ) [IsProbabilityMeasure ρ] (x : List ℤ) :
    (Measure.pi fun _ : Fin x.length => ρ) {x.get} = (x.map fun d => ρ {d}).prod := by
  rw [Measure.pi_singleton, ← List.prod_ofFn]
  exact congrArg List.prod (List.ofFn_getElem_eq_map x (fun d => ρ {d}))

/-- The limiting mass of fixed end blocks is their iid atom product times the middle limit. -/
theorem wordBlock_limit (ρ : Measure ℤ) [IsProbabilityMeasure ρ]
    (x w : List ℤ) (H : (k : ℕ) → Set (Fin k → ℤ)) {γ : ℝ}
    (hh : Tendsto (fun k => (Measure.pi fun _ : Fin k => ρ).real (H k)) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ρ).real {y | WordBlock x w H y})
      atTop (𝓝 (((x.map fun d => ρ {d}).prod).toReal * γ *
        ((w.map fun d => ρ {d}).prod).toReal)) := by
  let u := ((x.map fun d => ρ {d}).prod).toReal
  let v := ((w.map fun d => ρ {d}).prod).toReal
  let m (k : ℕ) := (Measure.pi fun _ : Fin k => ρ).real (H k)
  have hs := ((tendsto_const_nhds (x := u)).mul hh).mul (tendsto_const_nhds (x := v))
  apply (hs.comp (tendsto_sub_atTop_nat (x.length + w.length))).congr'
  filter_upwards [eventually_ge_atTop (x.length + w.length)] with n hn
  let k := n - (x.length + w.length)
  have he : n = x.length + k + w.length := by dsimp [k]; omega
  change u * m k * v = (Measure.pi fun _ : Fin n => ρ).real {y | WordBlock x w H y}
  rw [he, Measure.real, wordBlock_eq, blockEquiv_mass, blockEquiv_mass, wordAtom, wordAtom]
  simp only [ENNReal.toReal_mul, Measure.real, m, u, v]

/-- A countable disjoint decomposition of the limiting event gives a lower bound by finite sums. -/
private theorem eventually_lt_mass_of_blocks {ι X : Type*} {Y : ℕ → Type*} [Countable ι]
    [MeasurableSpace X] [∀ n, MeasurableSpace (Y n)] (ν : Measure X) [IsFiniteMeasure ν]
    (I : (n : ℕ) → Measure (Y n)) [∀ n, IsFiniteMeasure (I n)]
    (C : ι → Set X) (B : (n : ℕ) → ι → Set (Y n)) (J : (n : ℕ) → Set (Y n))
    (hC : ∀ s, MeasurableSet (C s)) (hCd : Pairwise (Function.onFun Disjoint C))
    (hB : ∀ n s, MeasurableSet (B n s)) (hBd : ∀ n, Pairwise (Function.onFun Disjoint (B n)))
    (hsub : ∀ n s, B n s ⊆ J n)
    (ht : ∀ s, Tendsto (fun n => (I n).real (B n s)) atTop (𝓝 (ν.real (C s))))
    {x : ℝ} (hx : x < ν.real (⋃ s, C s)) : ∀ᶠ n in atTop, x < (I n).real (J n) := by
  classical
  have hmass := measure_iUnion (μ := ν) hCd hC
  have hsum : Summable (fun s => ν.real (C s)) := ENNReal.summable_toReal (by
    rw [← hmass]
    exact measure_ne_top _ _)
  have hlim : Tendsto (fun t : Finset ι => ∑ s ∈ t, ν.real (C s)) atTop
      (𝓝 (ν.real (⋃ s, C s))) := by
    have h := hsum.hasSum
    rwa [show (∑' s, ν.real (C s)) = ν.real (⋃ s, C s) by
      rw [Measure.real, hmass, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
      rfl] at h
  obtain ⟨t, ht'⟩ := (hlim.eventually (Ioi_mem_nhds hx)).exists
  have hfin : Tendsto (fun n => ∑ s ∈ t, (I n).real (B n s)) atTop
      (𝓝 (∑ s ∈ t, ν.real (C s))) := tendsto_finsetSum _ fun s _ => ht s
  filter_upwards [hfin.eventually (Ioi_mem_nhds ht')] with n hn
  refine hn.trans_le ?_
  rw [← measureReal_biUnion_finset (μ := I n)
    (fun i _ j _ hij => hBd n hij) (fun s _ => hB n s)]
  exact measureReal_mono (Set.iUnion₂_subset fun s _ => hsub n s) (measure_ne_top _ _)

/-- Matching block lower bounds for an event and its complement determine its limit. -/
theorem tendsto_of_marked_blocks {ι X : Type*} {Y : ℕ → Type*} [Countable ι]
    [MeasurableSpace X] [∀ n, MeasurableSpace (Y n)] (ν : Measure X) [IsProbabilityMeasure ν]
    (I : (n : ℕ) → Measure (Y n)) [∀ n, IsProbabilityMeasure (I n)]
    (C : ι → Set X) (B : (n : ℕ) → ι → Set (Y n)) (D : Set X) (J : (n : ℕ) → Set (Y n))
    (hD : MeasurableSet D) (hJ : ∀ n, MeasurableSet (J n))
    (hC : ∀ s, MeasurableSet (C s)) (hCd : Pairwise (Function.onFun Disjoint C))
    (hB : ∀ n s, MeasurableSet (B n s)) (hBd : ∀ n, Pairwise (Function.onFun Disjoint (B n)))
    (ht : ∀ s, Tendsto (fun n => (I n).real (B n s)) atTop (𝓝 (ν.real (C s))))
    (mark : ι → Prop)
    (hZ : ∀ᵐ z ∂ν, ∃ s, z ∈ C s)
    (hCmark : ∀ s z, z ∈ C s → (z ∈ D ↔ mark s))
    (hBmark : ∀ n s y, y ∈ B n s → (y ∈ J n ↔ mark s)) :
    Tendsto (fun n => (I n).real (J n)) atTop (𝓝 (ν.real D)) := by
  have lower {E : Set X} {K : (n : ℕ) → Set (Y n)} {p : ι → Prop}
      (hE : ∀ s z, z ∈ C s → (z ∈ E ↔ p s))
      (hK : ∀ n s y, y ∈ B n s → (y ∈ K n ↔ p s))
      {x : ℝ} (hx : x < ν.real E) : ∀ᶠ n in atTop, x < (I n).real (K n) := by
    have he : E =ᵐ[ν] ⋃ s : {s // p s}, C s.val := by
      filter_upwards [hZ] with z hz
      apply propext
      constructor
      · intro hzE
        obtain ⟨s, hs⟩ := hz
        exact Set.mem_iUnion.mpr ⟨⟨s, (hE s z hs).mp hzE⟩, hs⟩
      · intro hzE
        obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hzE
        exact (hE s.val z hs).mpr s.property
    have hxe : x < ν.real (⋃ s : {s // p s}, C s.val) := by
      simpa only [Measure.real, measure_congr he] using hx
    exact eventually_lt_mass_of_blocks ν I (fun s : {s // p s} => C s.val)
      (fun n s => B n s.val) K (fun s => hC s) (fun _ _ h => hCd (Subtype.val_injective.ne h))
      (fun n s => hB n s) (fun n _ _ h => hBd n (Subtype.val_injective.ne h))
      (fun n s y hy => (hK n s y hy).mpr s.property) (fun s => ht s) hxe
  refine tendsto_order.2 ⟨fun _ hx => lower hCmark hBmark hx, ?_⟩
  intro x hx
  have hc : 1 - x < ν.real Dᶜ := by rw [measureReal_compl hD]; simpa using hx
  have h := lower (E := Dᶜ) (K := fun n => (J n)ᶜ) (p := fun s => ¬ mark s)
    (fun s z hz => not_congr (hCmark s z hz)) (fun n s y hy => not_congr (hBmark n s y hy)) hc
  filter_upwards [h] with n hn
  rwa [measureReal_compl (hJ n), probReal_univ, sub_lt_sub_iff_left] at hn

end

end BGW.Spine.CondensationTreeAux
