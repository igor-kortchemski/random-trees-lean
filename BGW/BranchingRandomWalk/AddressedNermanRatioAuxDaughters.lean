/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxFrontier
public import Mathlib.Probability.Independence.InfinitePi
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxLocality

/-!
# The coming-generation decomposition at two times

At observation time `s`, the vertices born by the cut time `t` still contribute their
own marks. Every later birth belongs to the daughter tree of exactly one crossing child.
-/

@[expose] public section

noncomputable section

open BGW.LocallyFinite MeasureTheory
open scoped Classical ENNReal

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

variable {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)

/-- The marked process in the subtree at `u`, evaluated in time relative to that birth.
The real `tsum` has the zero default when its summand is not summable. -/
def daughterSum (χ : AddressedReproduction.Characteristic Ω) (u : Address) (s : ℝ) (ω : Ω) : ℝ :=
  let r (a : Address) := M.reproduction (u ++ a) ω
  ∑' v : Address, if Present (tree r) v then χ ω (u ++ v) (s - position 0 r v) else 0

private theorem birthTime_le_of_prefix {ω : Ω}
    (hpos : ∀ (u : Address) (i : ℕ), i < (M.reproduction u ω).1 →
      0 < (M.reproduction u ω).2 i)
    {u v : Address} (hv : Present (M.tree ω) v) (h : u <+: v) :
    M.birthTime ω u ≤ M.birthTime ω v := by
  induction v using List.reverseRecOn with
  | nil => simp_all
  | append_singleton a j ih =>
    rcases List.prefix_concat_iff.mp h with rfl | ha
    · exact le_rfl
    obtain ⟨hp, hj, hj'⟩ := (present_snoc _ _ _).mp hv
    refine (ih hp ha).trans ?_
    rw [M.tree_eq, count_eq_degree _ ((M.tree_eq ω) ▸ hp)] at hj'
    have hi := hpos a (j - 1) (by omega)
    rw [M.birthTime_eq, M.birthTime_eq, position_snoc]
    linarith

/-- Positive active ages make every present birth time nonnegative. -/
theorem birthTime_nonneg_of_present {ω : Ω}
    (hpos : ∀ u i, i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i)
    {u : Address} (hu : Present (M.tree ω) u) : 0 ≤ M.birthTime ω u := by
  simpa only [M.birthTime_eq ω [], position_nil] using
    birthTime_le_of_prefix M hpos hu List.nil_prefix

private theorem comingGeneration_prefix_eq {ω : Ω} {t : ℝ}
    (hpos : ∀ (u : Address) (i : ℕ), i < (M.reproduction u ω).1 →
      0 < (M.reproduction u ω).2 i)
    {u v : Address} (hu : u ∈ comingGeneration M t ω) (hv : v ∈ comingGeneration M t ω)
    (h : u <+: v) : u = v := by
  obtain ⟨a, j, rfl, hp, ha, _⟩ := hv
  rcases List.prefix_concat_iff.mp h with he | hpre
  · exact he
  obtain ⟨_, _, _, _, _, hu'⟩ := hu
  exact (hu'.not_ge ((birthTime_le_of_prefix M hpos ((present_snoc _ _ _).mp hp).1 hpre).trans
    ha)).elim

private theorem crossing_prefix_of_late_birth {ω : Ω} {t : ℝ} (ht : 0 ≤ t)
    {v : Address} (hp : Present (M.tree ω) v) (hv : t < M.birthTime ω v) :
    ∃ u ∈ comingGeneration M t ω, u <+: v := by
  induction v using List.reverseRecOn with
  | nil => simp [M.birthTime_eq, not_lt_of_ge ht] at hv
  | append_singleton a j ih =>
    by_cases h : M.birthTime ω a ≤ t
    · exact ⟨_, ⟨a, j, rfl, hp, h, hv⟩, List.prefix_refl _⟩
    obtain ⟨u, hu, hpre⟩ := ih ((present_snoc _ _ _).mp hp).1 (lt_of_not_ge h)
    exact ⟨u, hu, hpre.trans (List.prefix_append _ _)⟩

/-- The map indexing all potential descendants of the crossing children is injective. -/
theorem comingGeneration_append_injective {ω : Ω} {t : ℝ}
    (hpos : ∀ (u : Address) (i : ℕ), i < (M.reproduction u ω).1 →
      0 < (M.reproduction u ω).2 i) :
    Function.Injective (fun p : comingGeneration M t ω × Address => p.1.val ++ p.2) := by
  rintro ⟨u, a⟩ ⟨v, b⟩ he
  change u.val ++ a = v.val ++ b at he
  have h := List.prefix_or_prefix_of_prefix (List.prefix_append u.val a)
    (he ▸ List.prefix_append v.val b)
  have huv : u = v := Subtype.ext (h.elim (comingGeneration_prefix_eq M hpos u.2 v.2)
    (fun hvu => (comingGeneration_prefix_eq M hpos v.2 u.2 hvu).symm))
  subst v
  exact Prod.ext rfl (List.append_cancel_left he)

/-- At any observation time, partition a finitely supported sum into the individuals already
born by the cut time and the daughter processes of the crossing children. -/
theorem characteristicSum_eq_past_add_daughters (χ : AddressedReproduction.Characteristic Ω)
    {ω : Ω} {t s : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ (u : Address) (i : ℕ), i < (M.reproduction u ω).1 →
      0 < (M.reproduction u ω).2 i)
    (hzero : ∀ u x, x < 0 → χ ω u x = 0) (hfin : M.totalBirths s ω ≠ ⊤) :
    M.characteristicSum χ s ω =
      (∑' u : {v : Address // Present (M.tree ω) v ∧ M.birthTime ω v ≤ t},
        χ ω u (s - M.birthTime ω u)) +
      ∑' u : comingGeneration M t ω, daughterSum M χ u (s - M.birthTime ω u) ω := by
  let P := {v : Address | Present (M.tree ω) v ∧ M.birthTime ω v ≤ t}
  let D := comingGeneration M t ω
  let f (v : Address) := if Present (M.tree ω) v then χ ω v (s - M.birthTime ω v) else 0
  let g (p : D × Address) := p.1.val ++ p.2
  let e : P ⊕ (D × Address) → Address := Sum.elim Subtype.val g
  have hg : Function.Injective g := comingGeneration_append_injective M hpos
  have hdis (u : P) (p : D × Address) : u.val ≠ g p := by
    intro h
    have hp : p.1.val <+: u.val := ⟨p.2, h.symm⟩
    obtain ⟨_, _, _, _, _, hlate⟩ := p.1.property
    exact hlate.not_ge ((birthTime_le_of_prefix M hpos u.2.1 hp).trans u.2.2)
  have he : Function.Injective e := by
    rintro (u | a) (v | b) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hdis u b h).elim
    · exact (hdis v a h.symm).elim
    · exact congrArg Sum.inr (hg h)
  have hsf : Function.HasFiniteSupport f := by
    apply (finite_characteristic_support M χ s ω hzero hfin).subset
    intro u hu
    by_cases hp : Present (M.tree ω) u
    · exact ⟨hp, by simpa [Function.mem_support, f, hp] using hu⟩
    · simp [Function.mem_support, f, hp] at hu
  have hr : Function.support f ⊆ Set.range e := by
    intro v hv
    by_cases hp : Present (M.tree ω) v
    · by_cases hv' : M.birthTime ω v ≤ t
      · exact ⟨Sum.inl ⟨v, hp, hv'⟩, rfl⟩
      obtain ⟨u, hu, b, rfl⟩ := crossing_prefix_of_late_birth M ht hp (lt_of_not_ge hv')
      exact ⟨Sum.inr (⟨u, hu⟩, b), rfl⟩
    · simp [Function.mem_support, f, hp] at hv
  have hs : Summable f := summable_of_hasFiniteSupport hsf
  have hD := hs.comp_injective hg
  rw [M.characteristicSum_eq]
  change ∑' v, f v = _
  have hP : Summable (fun u : P => f u) := hs.comp_injective Subtype.val_injective
  rw [← he.tsum_eq hr, hP.tsum_sum (f := fun i => f (e i)) hD]
  congr 1
  · exact tsum_congr fun u => ite_eq_left u.property.1
  · change ∑' p, (f ∘ g) p = _
    rw [hD.tsum_prod]
    apply tsum_congr
    intro u
    apply tsum_congr
    intro b
    let r := fun a => M.reproduction a ω
    obtain ⟨_, _, _, hp, _, _⟩ := u.property
    rw [M.tree_eq] at hp
    simp only [Function.comp_apply, f, g, M.tree_eq, descendant_present, hp, true_and,
      M.birthTime_eq, descendant_position]
    have heq : criticalDescendantField r u = fun a => M.reproduction (u.val ++ a) ω :=
      funext fun a => criticalDescendantField_apply r u a
    simp only [sub_sub]
    rw [heq]

/-- For a characteristic supported in ages below the lag, only daughter processes survive
in the two-time decomposition. Strict inequality in the lag allows a mark at the endpoint. -/
theorem characteristicSum_eq_daughters_of_cutoff (χ : AddressedReproduction.Characteristic Ω)
    {ω : Ω} {t s A : ℝ} (ht : 0 ≤ t) (hgap : A < s - t)
    (hpos : ∀ (u : Address) (i : ℕ), i < (M.reproduction u ω).1 →
      0 < (M.reproduction u ω).2 i)
    (hzero : ∀ u x, x < 0 → χ ω u x = 0) (hold : ∀ u x, A < x → χ ω u x = 0)
    (hfin : M.totalBirths s ω ≠ ⊤) :
    M.characteristicSum χ s ω =
      ∑' u : comingGeneration M t ω, daughterSum M χ u (s - M.birthTime ω u) ω := by
  rw [characteristicSum_eq_past_add_daughters M χ ht hpos hzero hfin]
  have hz (u : {v : Address // Present (M.tree ω) v ∧ M.birthTime ω v ≤ t}) :
      χ ω u (s - M.birthTime ω u) = 0 := hold _ _ (hgap.trans_le (sub_le_sub_left u.2.2 s))
  simp [hz]

/-- Fix a possible past and its crossing children. After restriction by any measurable
observation of those past coordinates, the complete marked daughter arrays retain their
product law. The past can have arbitrary mass, including zero. -/
theorem past_daughter_product_on_restriction [IsProbabilityMeasure M.law]
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    {ω : Ω} (t : ℝ)
    (hpos : ∀ (u : Address) (i : ℕ), i < (M.reproduction u ω).1 →
      0 < (M.reproduction u ω).2 i) :
    let I := {u : Address | Present (M.tree ω) u ∧ M.birthTime ω u ≤ t}
    let D := comingGeneration M t ω
    let X := fun (u : Address) (η : Ω) => (M.reproduction u η, χ η u)
    let past := fun (η : Ω) (u : I) => X u η
    let daughters := fun (η : Ω) (p : D × Address) => X (p.1.val ++ p.2) η
    ∀ B, MeasurableSet B →
      (M.law.restrict (past ⁻¹' B)).map (fun η => (past η, daughters η)) =
        ((M.law.map past).restrict B).prod
          (Measure.infinitePi fun _ : D × Address => M.law.map (X [])) := by
  intro I D X past daughters B hB
  let g (p : D × Address) := p.1.val ++ p.2
  have hi := (regularCharacteristic_iff M χ).mp hχ
  have hm (u) : Measurable (X u) := hi.2.2.2.1 u
  have hind : ProbabilityTheory.iIndepFun X M.law := hi.2.2.2.2.1
  have hsame := (sameJointLaw_iff M χ).mp hi.2.2.2.2.2.1
  have hg : Function.Injective g := comingGeneration_append_injective M hpos
  have hdis : Disjoint I (Set.range g) := by
    rw [Set.disjoint_left]
    rintro _ hu ⟨p, rfl⟩
    obtain ⟨_, _, _, _, _, hl⟩ := p.1.property
    exact hl.not_ge ((birthTime_le_of_prefix M hpos hu.1 (List.prefix_append _ _)).trans hu.2)
  let readD (x : Set.range g → Reproduction × (ℝ → ℝ)) (p : D × Address) :=
    x ⟨g p, Set.mem_range_self p⟩
  have hmD : Measurable readD := Measurable.of_eval fun _ => measurable_pi_apply _
  have hPD : ProbabilityTheory.IndepFun past daughters M.law :=
    (hind.indepFun_set _ _ hdis hm).comp measurable_id hmD
  have hp : Measurable past := Measurable.of_eval fun u => hm u
  have hd : Measurable daughters := Measurable.of_eval fun p => hm (g p)
  have hmap : M.law.map daughters = Measure.infinitePi fun _ : D × Address => M.law.map (X []) := by
    rw [(hind.precomp hg).map_fun_eq_infinitePi_map (fun p => hm (g p))]
    exact congrArg Measure.infinitePi (funext fun p => hsame (g p))
  let F (η : Ω) := (past η, daughters η)
  have hpre : past ⁻¹' B = F ⁻¹' (B ×ˢ Set.univ) := by ext; simp [F]
  rw [hpre, ← Measure.restrict_map (hp.prodMk hd) (hB.prod MeasurableSet.univ),
    hPD.map_prod_eq_prod_map_map hp.aemeasurable hd.aemeasurable, hmap,
    Measure.restrict_prod_eq_prod_univ]

/-- The reproduction model reindexed below one address. The measure and intensity are
irrelevant for the pathwise identities. -/
def daughterReproduction (u : Address) : AddressedReproduction Ω where
  law := M.law
  reproduction v := M.reproduction (u ++ v)
  intensity := M.intensity

private theorem daughter_birthTime (ω : Ω) (u v : Address) :
    M.birthTime ω (u ++ v) =
      M.birthTime ω u + (daughterReproduction M u).birthTime ω v := by
  let r : ReproductionField := fun a => M.reproduction a ω
  have he : criticalDescendantField r u = fun a => (daughterReproduction M u).reproduction a ω :=
    funext fun a => criticalDescendantField_apply r u a
  rw [M.birthTime_eq, M.birthTime_eq, (daughterReproduction M u).birthTime_eq,
    descendant_position, he]

private theorem daughter_present (ω : Ω) {u : Address} (hu : Present (M.tree ω) u)
    (v : Address) :
    Present (M.tree ω) (u ++ v) ↔ Present ((daughterReproduction M u).tree ω) v := by
  let r : ReproductionField := fun a => M.reproduction a ω
  have he : criticalDescendantField r u = fun a => (daughterReproduction M u).reproduction a ω :=
    funext fun a => criticalDescendantField_apply r u a
  rw [M.tree_eq, descendant_present, he, ← M.tree_eq, ← (daughterReproduction M u).tree_eq]
  exact and_iff_right hu

/-- Before the root's birth the future consists of the root, with relative weight one. -/
def daughterFrontier (u : Address) (a : ℝ) (ω : Ω) : Set Address :=
  if a < 0 then {[]} else comingGeneration (daughterReproduction M u) a ω

/-- The weight of the coming generation in a daughter tree, extended by one at negative ages.
The real `tsum` has the zero default when its summand is not summable. -/
def daughterWeight (u : Address) (a : ℝ) (ω : Ω) : ℝ :=
  ∑' v : Address, (daughterFrontier M u a ω).indicator
    (fun v => Real.exp (-(daughterReproduction M u).birthTime ω v)) v

/-- The relative coming-generation weight of an unborn daughter is one. -/
theorem daughterWeight_of_neg (u : Address) (ω : Ω) {a : ℝ} (ha : a < 0) :
    daughterWeight M u a ω = 1 := by
  simp [daughterWeight, daughterFrontier, ha, (daughterReproduction M u).birthTime_eq]

private theorem comingGeneration_append_iff {ω : Ω} {t s : ℝ}
    (hpos : ∀ (u : Address) (i : ℕ), i < (M.reproduction u ω).1 →
      0 < (M.reproduction u ω).2 i) (hts : t ≤ s)
    {u : Address} (hu : u ∈ comingGeneration M t ω) (v : Address) :
    u ++ v ∈ comingGeneration M s ω ↔
      v ∈ daughterFrontier M u (s - M.birthTime ω u) ω := by
  obtain ⟨p, j, he, hpu, ht, _⟩ := hu
  cases v using List.reverseRecOn with
  | nil =>
    rw [List.append_nil, daughterFrontier]
    by_cases h : s < M.birthTime ω u
    · have hh : s - M.birthTime ω u < 0 := sub_neg.mpr h
      simp only [hh, ite_true, Set.mem_singleton_iff, iff_true]
      exact ⟨p, j, he, hpu, ht.trans hts, h⟩
    · have hh : ¬ s - M.birthTime ω u < 0 := fun hs => h (sub_neg.mp hs)
      simp only [hh, ite_false]
      constructor
      · rintro ⟨_, _, _, _, _, hl⟩
        exact (h hl).elim
      · rintro ⟨_, _, he, _, _, _⟩
        simp at he
  | append_singleton v i =>
    let a := s - M.birthTime ω u
    have hbase :
        (u ++ v) ++ [i] ∈ comingGeneration M s ω ↔
          v ++ [i] ∈ comingGeneration (daughterReproduction M u) a ω := by
      have hshape (x : Address) (j : ℕ) (N : AddressedReproduction Ω) (q : ℝ) :
          x ++ [j] ∈ comingGeneration N q ω ↔
            Present (N.tree ω) (x ++ [j]) ∧ N.birthTime ω x ≤ q ∧
              q < N.birthTime ω (x ++ [j]) := by
        constructor
        · rintro ⟨y, k, he, hp, ht, hl⟩
          obtain ⟨rfl, _⟩ := List.append_inj' he (by simp)
          exact ⟨hp, ht, hl⟩
        · rintro ⟨hp, ht, hl⟩
          exact ⟨x, j, rfl, hp, ht, hl⟩
      rw [hshape, hshape, List.append_assoc, daughter_present M ω hpu, daughter_birthTime,
        daughter_birthTime]
      simp only [a, le_sub_iff_add_le', sub_lt_iff_lt_add']
    rw [← List.append_assoc, hbase, daughterFrontier]
    split_ifs with h
    · suffices hn : v ++ [i] ∉ comingGeneration (daughterReproduction M u) a ω by
        simp [hn]
      rintro ⟨w, k, he, hp, ht, _⟩
      have hw := (present_snoc _ _ _).mp (he ▸ hp)
      have hp₀ : Present (M.tree ω) (u ++ w) := (daughter_present M ω hpu w).mpr hw.1
      have hpre := birthTime_le_of_prefix M hpos hp₀ (List.prefix_append u w)
      rw [daughter_birthTime] at hpre
      dsimp [a] at ht h
      linarith
    · rfl

/-- Nerman's two-time frontier identity. Each later crossing child belongs to exactly one
daughter of the earlier frontier. An unborn daughter retains its original weight. -/
theorem comingGenerationWeight_eq_daughterWeights {ω : Ω} {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hpos : ∀ (u : Address) (i : ℕ), i < (M.reproduction u ω).1 →
      0 < (M.reproduction u ω).2 i) (hfin : M.totalBirths s ω ≠ ⊤) :
    comingGenerationWeight M s ω =
      ∑' u : comingGeneration M t ω, Real.exp (-M.birthTime ω u) *
        daughterWeight M u (s - M.birthTime ω u) ω := by
  let f := (comingGeneration M s ω).indicator (fun v => Real.exp (-M.birthTime ω v))
  let g (p : comingGeneration M t ω × Address) := p.1.val ++ p.2
  have hg : Function.Injective g := comingGeneration_append_injective M hpos
  have hf : Summable f := summable_of_hasFiniteSupport
    ((finite_comingGeneration M s ω hfin).subset (Set.support_indicator_subset ..))
  have hr : Function.support f ⊆ Set.range g := by
    intro v hv
    have hh : v ∈ comingGeneration M s ω := Set.support_indicator_subset hv
    obtain ⟨_, _, _, hpres, _, hlate⟩ := hh
    obtain ⟨u, hu, b, rfl⟩ := crossing_prefix_of_late_birth M ht hpres (hts.trans_lt hlate)
    exact ⟨(⟨u, hu⟩, b), rfl⟩
  change (∑' v, f v) = _
  rw [← hg.tsum_eq hr]
  change (∑' p, (f ∘ g) p) = _
  rw [(hf.comp_injective hg).tsum_prod]
  apply tsum_congr
  intro u
  rw [daughterWeight, ← tsum_mul_left]
  apply tsum_congr
  intro v
  have he := comingGeneration_append_iff M hpos hts u.2 v
  change f (u.val ++ v) = _
  by_cases hv : u.val ++ v ∈ comingGeneration M s ω
  · simp only [f, Set.indicator_of_mem hv, Set.indicator_of_mem (he.mp hv),
      daughter_birthTime, neg_add, Real.exp_add]
  · simp [f, Set.indicator_of_notMem hv, Set.indicator_of_notMem (mt he.mpr hv)]

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
