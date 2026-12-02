/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxWeightedExit

/-!
# Higher moments of weighted exit sums

Implementation helpers for the subcritical fixed-start AHZ asymptotic. With deterministic litters
of size `d`, the `(m + 1)`-st power of the root recursion `S = Σ_i S^{(i)}` is at most the sum of
the `(m + 1)`-st powers plus `momentConstant d m` times the cross terms `(S^{(i)})^m S^{(i')}`,
`i ≠ i'`, whose means factor by the independence of the root subfields. Hence a supersolution
absorbing the cross terms of the `m`-th and first moments bounds the `(m + 1)`-st moment of the
weighted exit sum ([AidekonHuZindy2013], proof of Lemma 19(iii), in the analytic form of the
analytic form). The combinatorial inequalities and the pair splitting are private versions of the
corresponding helpers in `SubcriticalProgenyEstimatesAuxTree`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite SubcriticalProgenyEstimatesAux

/-! ## Copied helpers -/

-- Copied from the private `SubcriticalProgenyEstimatesAux.ae_forall_count_eq`.
private theorem ae_forall_count_eq_pow (R : Measure Reproduction) [IsProbabilityMeasure R] (d : ℕ)
    (hR : R.map Prod.fst = Measure.dirac d) :
    ∀ᵐ ω ∂fieldLaw R, ∀ u, (ω u).1 = d := by
  rw [ae_all_iff]
  intro u
  have hu : (fieldLaw R).map (fun ω => ω u) = R := Measure.infinitePi_map_eval _ u
  have hmap : (fieldLaw R).map (fun ω => (ω u).1) = Measure.dirac d := by
    rw [show (fun ω : ReproductionField => (ω u).1) = Prod.fst ∘ (fun ω => ω u) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply u), hu, hR]
  have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have hs : MeasurableSet {k : ℕ | k = d} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs, hmap, ae_dirac_iff hs]

-- Copied from the private `SubcriticalProgenyEstimatesAux.lintegral_pi_pair`.
private theorem lintegral_pi_pair' {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {i j : Fin d} (hij : i ≠ j) {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ p, f (p i) * g (p j) ∂Measure.pi fun _ : Fin d => P) =
      (∫⁻ ω, f ω ∂P) * ∫⁻ ω, g ω ∂P := by
  have hmap : (Measure.pi fun _ : Fin d => P).map (fun p => (p i, p j)) = P.prod P := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_eval_prod hij
  calc
    (∫⁻ p, f (p i) * g (p j) ∂Measure.pi fun _ : Fin d => P) =
        ∫⁻ z, f z.1 * g z.2 ∂(Measure.pi fun _ : Fin d => P).map (fun p => (p i, p j)) := by
      rw [lintegral_map (by fun_prop) (by fun_prop)]
    _ = _ := by rw [hmap, lintegral_prod_mul hf.aemeasurable hg.aemeasurable]

private theorem pow_term_le' (x y : ℝ≥0∞) {m k : ℕ} (hk : k ≤ m) :
    y ^ (k + 1) * x ^ (m - k) ≤ x ^ m * y + y ^ (m + 1) := by
  rcases le_total x y with hxy | hyx
  · calc y ^ (k + 1) * x ^ (m - k) ≤ y ^ (k + 1) * y ^ (m - k) := by gcongr
      _ = y ^ (m + 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := le_add_self
  · calc y ^ (k + 1) * x ^ (m - k) = y * (y ^ k * x ^ (m - k)) := by ring
      _ ≤ y * (x ^ k * x ^ (m - k)) := by gcongr
      _ = x ^ m * y := by rw [← pow_add, Nat.add_sub_cancel' hk, mul_comm]
      _ ≤ _ := le_self_add

/-- A binomial bound keeping the leading power with coefficient one. -/
private theorem add_pow_le' (x y : ℝ≥0∞) (m : ℕ) :
    (x + y) ^ (m + 1) ≤ x ^ (m + 1) + 2 ^ (m + 1) * (x ^ m * y + y ^ (m + 1)) := by
  have hterm : ∀ k ∈ Finset.range (m + 1),
      y ^ (k + 1) * x ^ (m + 1 - (k + 1)) * ((m + 1).choose (k + 1) : ℝ≥0∞) ≤
        ((m + 1).choose (k + 1) : ℝ≥0∞) * (x ^ m * y + y ^ (m + 1)) := by
    intro k hk
    rw [mul_comm, Nat.add_sub_add_right]
    gcongr
    exact pow_term_le' x y (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hchoose : (∑ k ∈ Finset.range (m + 1), ((m + 1).choose (k + 1) : ℝ≥0∞)) ≤
      2 ^ (m + 1) := by
    have h := Nat.sum_range_choose (m + 1)
    rw [Finset.sum_range_succ'] at h
    have h' : ∑ k ∈ Finset.range (m + 1), (m + 1).choose (k + 1) ≤ 2 ^ (m + 1) := by omega
    exact_mod_cast h'
  calc (x + y) ^ (m + 1) = x ^ (m + 1) + ∑ k ∈ Finset.range (m + 1),
        y ^ (k + 1) * x ^ (m + 1 - (k + 1)) * ((m + 1).choose (k + 1) : ℝ≥0∞) := by
        rw [add_comm x y, add_pow, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        exact add_comm _ _
    _ ≤ x ^ (m + 1) + ∑ k ∈ Finset.range (m + 1),
        ((m + 1).choose (k + 1) : ℝ≥0∞) * (x ^ m * y + y ^ (m + 1)) :=
        add_le_add le_rfl (Finset.sum_le_sum hterm)
    _ = x ^ (m + 1) + (∑ k ∈ Finset.range (m + 1), ((m + 1).choose (k + 1) : ℝ≥0∞)) *
        (x ^ m * y + y ^ (m + 1)) := by rw [Finset.sum_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_left hchoose _)

/-- A crude power-mean bound. -/
private theorem sum_pow_le' {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0∞) {m : ℕ} (hm : m ≠ 0) :
    (∑ i ∈ s, c i) ^ m ≤ (s.card : ℝ≥0∞) ^ m * ∑ i ∈ s, c i ^ m := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [zero_pow hm]
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image c hs
  calc (∑ i ∈ s, c i) ^ m ≤ ((s.card : ℝ≥0∞) * c i₀) ^ m := by
        apply pow_le_pow_left' _ m
        calc ∑ i ∈ s, c i ≤ ∑ _i ∈ s, c i₀ := Finset.sum_le_sum fun i hi => hmax i hi
          _ = s.card * c i₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (s.card : ℝ≥0∞) ^ m * c i₀ ^ m := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_right
        (Finset.single_le_sum (f := fun i => c i ^ m) (fun _ _ => zero_le) hi₀) _

private theorem sum_erase_swap' {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ι → ℝ≥0∞) :
    ∑ i ∈ s, ∑ i' ∈ s.erase i, f i i' = ∑ i ∈ s, ∑ i' ∈ s.erase i, f i' i := by
  rw [Finset.sum_comm' (t' := s) (s' := fun i' => s.erase i')]
  intro i i'
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨hi, hne, hi'⟩
    exact ⟨⟨Ne.symm hne, hi⟩, hi'⟩
  · rintro ⟨⟨hne, hi⟩, hi'⟩
    exact ⟨hi, Ne.symm hne, hi'⟩

/-- The `(m + 1)`-st power of a finite sum: the diagonal terms with coefficient one and the
cross terms over ordered pairs of distinct indices. -/
private theorem sum_pow_succ_le' {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ≥0∞)
    {m : ℕ} (hm : m ≠ 0) :
    (∑ i ∈ s, c i) ^ (m + 1) ≤ ∑ i ∈ s, c i ^ (m + 1) +
      2 ^ m * (1 + (s.card : ℝ≥0∞) ^ m) *
        ∑ i ∈ s, ∑ i' ∈ s.erase i, c i ^ m * c i' := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hi (i : ι) (hi : i ∈ s) : c i * (∑ j ∈ s, c j) ^ (m' + 1) ≤
      c i ^ (m' + 1 + 1) + 2 ^ (m' + 1) * (∑ i' ∈ s.erase i, c i ^ (m' + 1) * c i' +
        (s.card : ℝ≥0∞) ^ (m' + 1) * ∑ i' ∈ s.erase i, c i * c i' ^ (m' + 1)) := by
    rw [← Finset.add_sum_erase s c hi]
    have h1 := add_pow_le' (c i) (∑ j ∈ s.erase i, c j) m'
    have h2 : (∑ j ∈ s.erase i, c j) ^ (m' + 1) ≤
        (s.card : ℝ≥0∞) ^ (m' + 1) * ∑ i' ∈ s.erase i, c i' ^ (m' + 1) := by
      calc (∑ j ∈ s.erase i, c j) ^ (m' + 1) ≤
            ((s.erase i).card : ℝ≥0∞) ^ (m' + 1) * ∑ i' ∈ s.erase i, c i' ^ (m' + 1) :=
            sum_pow_le' _ _ (Nat.succ_ne_zero m')
        _ ≤ _ := by
            gcongr
            exact Finset.erase_subset i s
    calc c i * (c i + ∑ j ∈ s.erase i, c j) ^ (m' + 1) ≤
          c i * (c i ^ (m' + 1) + 2 ^ (m' + 1) * (c i ^ m' * ∑ j ∈ s.erase i, c j +
            (∑ j ∈ s.erase i, c j) ^ (m' + 1))) := mul_le_mul_right h1 _
      _ = c i ^ (m' + 1 + 1) + 2 ^ (m' + 1) * (c i ^ (m' + 1) * ∑ j ∈ s.erase i, c j +
            c i * (∑ j ∈ s.erase i, c j) ^ (m' + 1)) := by ring
      _ ≤ c i ^ (m' + 1 + 1) + 2 ^ (m' + 1) * (c i ^ (m' + 1) * ∑ j ∈ s.erase i, c j +
            c i * ((s.card : ℝ≥0∞) ^ (m' + 1) * ∑ i' ∈ s.erase i, c i' ^ (m' + 1))) := by
          gcongr
      _ = _ := by
          have hA : c i ^ (m' + 1) * ∑ j ∈ s.erase i, c j =
              ∑ i' ∈ s.erase i, c i ^ (m' + 1) * c i' := Finset.mul_sum _ _ _
          have hB : c i * ((s.card : ℝ≥0∞) ^ (m' + 1) * ∑ i' ∈ s.erase i, c i' ^ (m' + 1)) =
              (s.card : ℝ≥0∞) ^ (m' + 1) * ∑ i' ∈ s.erase i, c i * c i' ^ (m' + 1) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          rw [hA, hB]
  calc (∑ i ∈ s, c i) ^ (m' + 1 + 1) = ∑ i ∈ s, c i * (∑ j ∈ s, c j) ^ (m' + 1) := by
        rw [pow_succ, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ ≤ ∑ i ∈ s, (c i ^ (m' + 1 + 1) + 2 ^ (m' + 1) * (∑ i' ∈ s.erase i, c i ^ (m' + 1) * c i' +
        (s.card : ℝ≥0∞) ^ (m' + 1) * ∑ i' ∈ s.erase i, c i * c i' ^ (m' + 1))) :=
        Finset.sum_le_sum hi
    _ = ∑ i ∈ s, c i ^ (m' + 1 + 1) + 2 ^ (m' + 1) *
        (∑ i ∈ s, ∑ i' ∈ s.erase i, c i ^ (m' + 1) * c i' + (s.card : ℝ≥0∞) ^ (m' + 1) *
          ∑ i ∈ s, ∑ i' ∈ s.erase i, c i * c i' ^ (m' + 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := by
        rw [sum_erase_swap' s (fun i i' => c i * c i' ^ (m' + 1))]
        have h : ∑ i ∈ s, ∑ i' ∈ s.erase i, c i' * c i ^ (m' + 1) =
            ∑ i ∈ s, ∑ i' ∈ s.erase i, c i ^ (m' + 1) * c i' := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro i' _
          ring
        rw [h]
        ring


/-! ## The higher-moment recursion for exits -/

private theorem sum_pow_succ_le_moment {d m : ℕ} (hm : m ≠ 0) (c : Fin d → ℝ≥0∞) :
    (∑ i, c i) ^ (m + 1) ≤ ∑ i, c i ^ (m + 1) + momentConstant d m *
      ∑ i, ∑ i' ∈ Finset.univ.erase i, c i ^ m * c i' := by
  have h := sum_pow_succ_le' (Finset.univ : Finset (Fin d)) c hm
  simp only [Finset.card_univ, Fintype.card_fin] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul_left ?_ _))
  unfold momentConstant
  exact mul_le_mul_left (pow_le_pow_right₀ one_le_two (Nat.le_succ m)) _

private theorem lintegral_children_pow_le' {R : Measure Reproduction} [IsProbabilityMeasure R]
    {d : ℕ} (hR : R.map Prod.fst = Measure.dirac d) {C : ℝ → ReproductionField → ℝ≥0∞}
    (hmC : Measurable (fun p : ℝ × ReproductionField => C p.1 p.2)) {m : ℕ} (hm : m ≠ 0)
    {M₁ Mm G : ℝ → ℝ≥0∞} (hM₁ : Measurable M₁) (hMm : Measurable Mm) (hG : Measurable G)
    (h₁ : ∀ z, (∫⁻ ω, C z ω ∂fieldLaw R) ≤ M₁ z)
    (hmom : ∀ z, (∫⁻ ω, C z ω ^ m ∂fieldLaw R) ≤ Mm z)
    (ih : ∀ z, (∫⁻ ω, C z ω ^ (m + 1) ∂fieldLaw R) ≤ G z) (x : ℝ) :
    (∫⁻ ω, (∑ i : Fin d, C (x + (ω []).2 i.val) (subfield ω (i.val + 1))) ^ (m + 1)
      ∂fieldLaw R) ≤
      (∫⁻ u, G (x + u) ∂intensity R) + momentConstant d m *
        ∫⁻ r, ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
          Mm (x + r.2 i.val) * M₁ (x + r.2 i'.val) ∂R := by
  let c (i : Fin d) (p : Reproduction × (Fin d → ReproductionField)) :=
    C (x + p.1.2 i.val) (p.2 i)
  have hc (i : Fin d) : Measurable (c i) := hmC.comp
    (show Measurable (fun p : Reproduction × (Fin d → ReproductionField) =>
      (x + p.1.2 i.val, p.2 i)) by fun_prop)
  rw [lintegral_splitField'' hR (F := fun p => (∑ i, c i p) ^ (m + 1))
    ((Finset.measurable_fun_sum _ fun i _ => hc i).pow_const _)]
  have hinner (r : Reproduction) :
      (∫⁻ f, (∑ i, c i (r, f)) ^ (m + 1) ∂(Measure.pi fun _ : Fin d => fieldLaw R)) ≤
        ∑ i : Fin d, G (x + r.2 i.val) + momentConstant d m *
          ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
            Mm (x + r.2 i.val) * M₁ (x + r.2 i'.val) := by
    let g (i : Fin d) := C (x + r.2 i.val)
    have hg (i : Fin d) : Measurable (g i) := hmC.comp (measurable_const.prodMk measurable_id)
    have hgi (i : Fin d) : Measurable (fun f : Fin d → ReproductionField => g i (f i)) :=
      (hg i).comp (measurable_pi_apply i)
    change (∫⁻ f, (∑ i, g i (f i)) ^ (m + 1)
      ∂(Measure.pi fun _ : Fin d => fieldLaw R)) ≤ _
    have hmarg (i : Fin d) (k : ℕ) :
        (∫⁻ f, g i (f i) ^ k ∂(Measure.pi fun _ : Fin d => fieldLaw R)) =
          ∫⁻ ω, g i ω ^ k ∂fieldLaw R := by
      rw [← lintegral_map ((hg i).pow_const k) (measurable_pi_apply i),
        (measurePreserving_eval (fun _ : Fin d => fieldLaw R) i).map_eq]
    have hA : Measurable (fun f : Fin d → ReproductionField => ∑ i, g i (f i) ^ (m + 1)) :=
      Finset.measurable_fun_sum _ fun i _ => (hgi i).pow_const _
    have hgg (i i' : Fin d) : Measurable (fun f : Fin d → ReproductionField =>
        g i (f i) ^ m * g i' (f i')) := ((hgi i).pow_const m).mul (hgi i')
    have hgs (i : Fin d) : Measurable (fun f : Fin d → ReproductionField =>
        ∑ i' ∈ Finset.univ.erase i, g i (f i) ^ m * g i' (f i')) :=
      Finset.measurable_fun_sum _ fun i' _ => hgg i i'
    have hX : Measurable (fun f : Fin d → ReproductionField =>
        ∑ i, ∑ i' ∈ Finset.univ.erase i, g i (f i) ^ m * g i' (f i')) :=
      Finset.measurable_fun_sum _ fun i _ => hgs i
    have hIA : (∫⁻ f, ∑ i, g i (f i) ^ (m + 1) ∂(Measure.pi fun _ : Fin d => fieldLaw R)) ≤
        ∑ i : Fin d, G (x + r.2 i.val) := by
      rw [lintegral_finsetSum _ (fun i _ => (hgi i).pow_const _)]
      exact Finset.sum_le_sum fun i _ => (hmarg i (m + 1)).trans_le (ih _)
    have hIX : (∫⁻ f, ∑ i, ∑ i' ∈ Finset.univ.erase i, g i (f i) ^ m * g i' (f i')
        ∂(Measure.pi fun _ : Fin d => fieldLaw R)) ≤
        ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i, Mm (x + r.2 i.val) * M₁ (x + r.2 i'.val) := by
      rw [lintegral_finsetSum _ (fun i _ => hgs i)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [lintegral_finsetSum _ (fun i' _ => hgg i i')]
      refine Finset.sum_le_sum fun i' hi' => ?_
      have hp := lintegral_pi_pair' (fieldLaw R) (Finset.ne_of_mem_erase hi').symm
        (f := fun ω => g i ω ^ m) (g := g i') ((hg i).pow_const m) (hg i')
      rw [hp]
      exact mul_le_mul' (hmom _) (h₁ _)
    calc (∫⁻ f, (∑ i, g i (f i)) ^ (m + 1) ∂(Measure.pi fun _ : Fin d => fieldLaw R))
        ≤ ∫⁻ f, ((∑ i, g i (f i) ^ (m + 1)) + momentConstant d m *
            ∑ i, ∑ i' ∈ Finset.univ.erase i, g i (f i) ^ m * g i' (f i'))
            ∂(Measure.pi fun _ : Fin d => fieldLaw R) :=
          lintegral_mono fun f => sum_pow_succ_le_moment hm (fun i => g i (f i))
      _ = (∫⁻ f, ∑ i, g i (f i) ^ (m + 1) ∂(Measure.pi fun _ : Fin d => fieldLaw R)) +
            momentConstant d m * ∫⁻ f, ∑ i, ∑ i' ∈ Finset.univ.erase i,
              g i (f i) ^ m * g i' (f i') ∂(Measure.pi fun _ : Fin d => fieldLaw R) := by
          rw [lintegral_add_left hA, lintegral_const_mul _ hX]
      _ ≤ _ := add_le_add hIA (mul_le_mul_right hIX _)
  refine (lintegral_mono hinner).trans ?_
  have hGs : Measurable (fun r : Reproduction => ∑ i : Fin d, G (x + r.2 i.val)) :=
    Finset.measurable_fun_sum _ fun i _ => hG.comp (by fun_prop)
  have hXs : Measurable (fun r : Reproduction => ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
      Mm (x + r.2 i.val) * M₁ (x + r.2 i'.val)) :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun i' _ =>
      (hMm.comp (by fun_prop)).mul (hM₁.comp (by fun_prop))
  rw [lintegral_add_left hGs, lintegral_const_mul _ hXs, lintegral_root_sum hR x hG]

/-- A supersolution absorbing the cross terms of the `m`-th and first moments, and dominating the
`(m + 1)`-st power of the weight on the exit set, bounds the `(m + 1)`-st moments of the weighted
exit sums from a box into a disjoint exit set. -/
theorem lintegral_wExitSum_pow_le {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {box exit : Set ℝ} (hbox : MeasurableSet box)
    (hexit : MeasurableSet exit) (hdisj : Disjoint box exit) {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {m : ℕ} (hm : m ≠ 0) {M₁ Mm G : ℝ → ℝ≥0∞} (hM₁ : Measurable M₁) (hMm : Measurable Mm)
    (hG : Measurable G)
    (h₁ : ∀ n z, (∫⁻ ω, wExitSum box exit w n z ω ∂fieldLaw R) ≤ M₁ z)
    (hmom : ∀ n z, (∫⁻ ω, wExitSum box exit w n z ω ^ m ∂fieldLaw R) ≤ Mm z)
    (hexitG : ∀ y ∈ exit, w y ^ (m + 1) ≤ G y)
    (hstep : ∀ x ∈ box, (∫⁻ u, G (x + u) ∂intensity R) + momentConstant d m *
      ∫⁻ r, ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
        Mm (x + r.2 i.val) * M₁ (x + r.2 i'.val) ∂R ≤ G x)
    (n : ℕ) (x : ℝ) :
    (∫⁻ ω, wExitSum box exit w n x ω ^ (m + 1) ∂fieldLaw R) ≤ G x := by
  classical
  have hmeas := measurable_wExitSum hbox hexit hw
  induction n generalizing x with
  | zero =>
    simp only [wExitSum_zero]
    split_ifs with hx
    · simp only [lintegral_const, measure_univ, mul_one]
      exact hexitG x hx
    · simp [zero_pow (Nat.succ_ne_zero m)]
  | succ n ih =>
    by_cases hb : x ∈ box
    · have hnx : x ∉ exit := Set.disjoint_left.mp hdisj hb
      have hC : (fun ω => wExitSum box exit w (n + 1) x ω ^ (m + 1)) =ᵐ[fieldLaw R] fun ω =>
          (∑ i : Fin d, wExitSum box exit w n (x + (ω []).2 i.val)
            (subfield ω (i.val + 1))) ^ (m + 1) := by
        filter_upwards [ae_forall_count_eq_pow R d hR] with ω hω
        simp [wExitSum_succ_of_count (hω []), hb, hnx]
      rw [lintegral_congr_ae hC]
      exact (lintegral_children_pow_le' hR (hmeas n) hm hM₁ hMm hG (h₁ n) (hmom n) ih x).trans
        (hstep x hb)
    · have hC : (fun ω => wExitSum box exit w (n + 1) x ω ^ (m + 1)) =ᵐ[fieldLaw R]
          fun _ => (if x ∈ exit then w x else 0) ^ (m + 1) := by
        filter_upwards [ae_forall_count_eq_pow R d hR] with ω hω
        simp [wExitSum_succ_of_count (hω []), hb]
      rw [lintegral_congr_ae hC, lintegral_const, measure_univ, mul_one]
      split_ifs with hx
      · exact hexitG x hx
      · simp [zero_pow (Nat.succ_ne_zero m)]

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
