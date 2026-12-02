/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Multitype.TwoType.ExceptionalRootTransferRatioAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRecordReverseAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferPacketAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferShiftedAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferCondLawAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferPathAux
import BGW.Multitype.TwoType.ExceptionalRootTransferRerootPathAux
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Packet coding of white-rooted trees

The white packets of a white-rooted tree, read at its even-depth vertices, are the pair words of
its packet coding. Exchanging the colours turns the white-rooted cell into a black-rooted one, so
the white-rooted trees with prescribed counts are exactly the excursion pair words with the
corresponding first-coordinate total. Independent packets with the colour-exchanged step weights
therefore give the excursion event the mass of the count normalizer, and the conditioned packet
law is the white-rooted count law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-! ### White packets are packet pairs -/

/-- Child and grandchild counts at an address. -/
private def packetAt (t : BGW.PlaneTree) (u : List ℕ) : ℕ × ℕ :=
  (childDegreeAt t u, grandchildDegreeAt t u)

/-- Packet pairs at the odd-depth vertices, in depth-first order. -/
private def oddWhitePackets (t : BGW.PlaneTree) : List (ℕ × ℕ) :=
  (oddDepthAddresses t).map (packetAt t)

private theorem packetAt_cons (ts : List BGW.PlaneTree) (i : ℕ) (u : List ℕ) :
    packetAt (.node ts) (i :: u) = packetAt (ts.getD i .leaf) u := by
  simp only [packetAt, childDegreeAt, grandchildDegreeAt, BGW.PlaneTree.fringe?_node_cons,
    List.getD_eq_getElem?_getD]
  cases h : ts[i]? with
  | some s => simp
  | none => cases u <;> simp [BGW.PlaneTree.leaf]

private theorem even_blocks_gen {β : Type*} (ts : List BGW.PlaneTree)
    (G : List ℕ → β) (F : ℕ → List ℕ → β) (r : ℕ) (hr : r < 2) (f : ℕ → ℕ)
    (hGF : ∀ i u, G (f i :: u) = F i u) :
    (((ts.mapIdx fun i t => t.vertices.map (List.cons (f i))).flatten).filter
      fun u => u.length % 2 = r).map G =
      (ts.mapIdx fun i s => (s.vertices.filter fun u =>
        u.length % 2 = (r + 1) % 2).map (F i)).flatten := by
  induction ts generalizing r F f with
  | nil => rfl
  | cons s ts ih =>
      simp only [List.mapIdx_cons, List.flatten_cons, List.filter_append, List.map_append]
      rw [ih (fun i => F (i + 1)) r hr (fun i => f (i + 1))
        (fun i u => hGF (i + 1) u)]
      congr 1
      have hp : (s.vertices.filter fun u => (f 0 :: u).length % 2 = r) =
          s.vertices.filter fun u => u.length % 2 = (r + 1) % 2 := by
        apply List.filter_congr
        intro u hu
        simp only [List.length_cons, decide_eq_decide]
        omega
      simp only [List.filter_map, Function.comp_def, hp, List.map_map]
      apply List.map_congr_left
      intro u hu
      exact hGF 0 u

private theorem mapIdx_packet_blocks (ts : List BGW.PlaneTree) (r : ℕ) :
    (ts.mapIdx fun i s => (s.vertices.filter fun u => u.length % 2 = (r + 1) % 2).map
      (packetAt (ts.getD i .leaf))).flatten =
      (ts.map fun s => (s.vertices.filter fun u => u.length % 2 = (r + 1) % 2).map
        (packetAt s)).flatten := by
  induction ts with
  | nil => rfl
  | cons s ts ih =>
      simp only [List.mapIdx_cons, List.flatten_cons, List.map_cons]
      congr 1

private theorem whitePackets_node (ts : List BGW.PlaneTree) :
    whitePackets (.node ts) = (ts.length, (ts.map BGW.PlaneTree.rootDegree).sum) ::
      (ts.map oddWhitePackets).flatten := by
  show (evenDepthAddresses (.node ts)).map (packetAt (.node ts)) = _
  simp only [evenDepthAddresses, BGW.PlaneTree.vertices_node, List.filter_cons,
    List.length_nil, Nat.zero_mod, decide_true, ite_true, List.map_cons]
  have hb := even_blocks_gen ts (packetAt (.node ts)) (fun i u => packetAt (ts.getD i .leaf) u)
    0 (by decide) id (fun i u => packetAt_cons ts i u)
  simp only [id_eq, Nat.zero_add, Nat.one_mod] at hb
  rw [mapIdx_packet_blocks ts 0] at hb
  rw [hb]
  congr 1
  simp only [packetAt, childDegreeAt, grandchildDegreeAt, BGW.PlaneTree.fringe?_nil,
    BGW.PlaneTree.children_node]
  rfl

private theorem oddWhitePackets_node (ts : List BGW.PlaneTree) :
    oddWhitePackets (.node ts) = (ts.map whitePackets).flatten := by
  simp only [oddWhitePackets, oddDepthAddresses, BGW.PlaneTree.vertices_node, List.filter_cons,
    List.length_nil, Nat.zero_mod, decide_eq_true_eq]
  rw [ite_eq_right (by decide)]
  have hb := even_blocks_gen ts (packetAt (.node ts)) (fun i u => packetAt (ts.getD i .leaf) u)
    1 (by decide) id (fun i u => packetAt_cons ts i u)
  simp only [id_eq] at hb
  rw [mapIdx_packet_blocks ts 1] at hb
  rw [hb]
  norm_num only [Nat.add_mod, Nat.one_mod, Nat.mod_self, Nat.zero_add]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro s hs
  rfl

private theorem whitePackets_eq_aux (t : BGW.PlaneTree) :
    whitePackets t = (evenPackets t).map packetPair ∧
      oddWhitePackets t = (oddPackets t).map packetPair := by
  induction t with
  | node ts ih =>
    have h1 : ts.map oddWhitePackets = ts.map fun s => (oddPackets s).map packetPair :=
      List.map_congr_left fun s hs => (ih s hs).2
    have h2 : ts.map whitePackets = ts.map fun s => (evenPackets s).map packetPair :=
      List.map_congr_left fun s hs => (ih s hs).1
    constructor
    · rw [whitePackets_node, evenPackets_node, h1, List.map_cons, List.map_flatten,
        List.map_map]
      congr 1
      simp [packetPair]
    · rw [oddWhitePackets_node, oddPackets_node, h2, List.map_flatten, List.map_map]
      rfl

private theorem whitePackets_eq (t : BGW.PlaneTree) :
    whitePackets t = (evenPackets t).map packetPair :=
  (whitePackets_eq_aux t).1

/-! ### White-rooted trees as pair words -/

private theorem evenPackets_eq_forestPackets (t : BGW.PlaneTree) :
    evenPackets t = forestPackets [t] := by
  rw [forestPackets_cons, forestPackets_nil, List.append_nil]

private theorem evenPackets_injective : Function.Injective evenPackets := by
  intro s t h
  rw [evenPackets_eq_forestPackets, evenPackets_eq_forestPackets] at h
  exact List.head_eq_of_cons_eq (forestPackets_injective h)

private theorem isForestCode_one_evenPackets (t : BGW.PlaneTree) :
    IsForestCode 1 (((evenPackets t).map packetPair).map pairCode) :=
  (isForestCode_iff_ofPackets? le_rfl _).mpr
    ⟨[t], by rw [evenPackets_eq_forestPackets, ofPackets?_forestPackets], rfl⟩

private theorem tsum_tree_eq_tsum_pairs (w : VertexType → ℕ → ℝ≥0)
    (Y : Set (List (ℕ × ℕ))) (hY : ∀ y ∈ Y, IsForestCode 1 (y.map pairCode)) :
    ∑' t : BGW.PlaneTree, {t | (evenPackets t).map packetPair ∈ Y}.indicator
        (fun t => (((evenPackets t).map (packetWeight w)).prod : ℝ≥0∞)) t =
      ∑' y, Y.indicator
        (fun y => (y.map fun p => (twoCoordinateStepWeight w p : ℝ≥0∞)).prod) y := by
  rw [← tsum_packets_eq_tsum_pairs, pk_tsum_indicator_comp evenPackets evenPackets_injective
    _ ?_]
  · refine tsum_congr fun t => ?_
    by_cases h : (evenPackets t).map packetPair ∈ Y
    · rw [Set.indicator_of_mem (show t ∈ {t | (evenPackets t).map packetPair ∈ Y} from h),
        Set.indicator_of_mem (show evenPackets t ∈ {ps : List (List ℕ) |
          ps.map packetPair ∈ Y} from h)]
    · rw [Set.indicator_of_notMem (show t ∉ {t | (evenPackets t).map packetPair ∈ Y} from h),
        Set.indicator_of_notMem (show evenPackets t ∉ {ps : List (List ℕ) |
          ps.map packetPair ∈ Y} from h)]
  · intro ps hps
    obtain ⟨ts, hts, hlen⟩ := (isForestCode_iff_ofPackets? le_rfl ps).mp (hY _ hps)
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨t, by rw [evenPackets_eq_forestPackets]; exact forestPackets_of_ofPackets? hts⟩

/-- Excursion pair words of the white-rooted cell, restricted by `S`. -/
private def whiteWordSet (N A : ℕ) (S : Set (List (ℕ × ℕ))) : Set (List (ℕ × ℕ)) :=
  {y | y ∈ S ∧ IsForestCode 1 (y.map pairCode) ∧ y.length = A ∧ (y.map Prod.fst).sum = N}

private theorem swap_fun_eq (w : VertexType → ℕ → ℝ≥0) :
    (fun c => w (if c = .even then .odd else .even)) = swapColours w := by
  funext c
  cases c <;> rfl

private theorem twoTypeWeight_odd_eq (w : VertexType → ℕ → ℝ≥0) (t : BGW.PlaneTree) :
    twoTypeWeight w ⟨t, .odd⟩ = ((evenPackets t).map (packetWeight (swapColours w))).prod := by
  rw [← twoTypeWeight_packets]
  show (parityWeights (w .even) (w .odd) t).2 = (parityWeights (w .odd) (w .even) t).1
  rw [parityWeights_snd_eq_prod_parityDegrees, parityWeights_fst_eq_prod_parityDegrees]

open scoped Classical in
private theorem sum_countCell_odd (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (S : Set (List (ℕ × ℕ))) :
    (∑ c : CountCell .odd N A, if whitePackets c.1.tree ∈ S then
        (twoTypeWeight w c.1 : ℝ≥0∞) else 0) =
      ∑' y, (whiteWordSet N A S).indicator (fun y => (y.map fun p =>
        (twoCoordinateStepWeight (swapColours w) p : ℝ≥0∞)).prod) y := by
  rw [← tsum_tree_eq_tsum_pairs (swapColours w) _ (fun y hy => hy.2.1)]
  have hκ : Function.Injective (fun c : CountCell .odd N A => c.1.tree) := by
    intro c d h
    exact Subtype.ext (TwoTypeTree.ext h (c.2.1.trans d.2.1.symm))
  rw [pk_tsum_indicator_comp (fun c : CountCell .odd N A => c.1.tree) hκ _ ?_, tsum_fintype]
  · refine Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨⟨tr, r⟩, hr, hN, hA⟩ := c
    dsimp only at hr
    subst hr
    have hcA : ((evenPackets tr).map packetPair).length = A := by
      rw [List.length_map, ← count_even_packets]
      exact hA
    have hcN : (((evenPackets tr).map packetPair).map Prod.fst).sum = N := by
      rw [List.map_map]
      change ((evenPackets tr).map List.length).sum = N
      rw [← count_odd_packets]
      exact hN
    by_cases hS : whitePackets tr ∈ S
    · rw [ite_eq_left hS, Set.indicator_of_mem (show tr ∈ {t | (evenPackets t).map packetPair ∈
          whiteWordSet N A S} from ⟨whitePackets_eq tr ▸ hS, isForestCode_one_evenPackets tr,
            hcA, hcN⟩), twoTypeWeight_odd_eq]
    · rw [ite_eq_right hS, Set.indicator_of_notMem (show tr ∉ {t | (evenPackets t).map packetPair ∈
          whiteWordSet N A S} from fun h => hS (by rw [whitePackets_eq]; exact h.1))]
  · rintro t ⟨-, -, hlen, hsum⟩
    refine ⟨⟨⟨t, .odd⟩, rfl, ?_, ?_⟩, rfl⟩
    · change count ⟨t, .even⟩ .odd = N
      rw [count_odd_packets, ← hsum, List.map_map]
      rfl
    · change count ⟨t, .even⟩ .even = A
      rw [count_even_packets, ← hlen, List.length_map]

/-! ### The independent packet walk -/

private theorem walkPath_eq_take (A : ℕ) (v : Fin A → ℕ × ℕ) (k : ℕ) (hk : k ≤ A)
    (z : ℕ → ℕ × ℕ) (hz : ∀ i : Fin A, z i = v i) :
    BGW.Probability.RandomWalk.walkPath (fun i => ((z i).2 : ℤ) - 1) k =
      (((List.ofFn v).map pairCode).take k).sum := by
  induction k with
  | zero => simp [BGW.Probability.RandomWalk.walkPath]
  | succ k ih =>
    rw [BGW.Probability.RandomWalk.walkPath, Finset.sum_range_succ,
      ← BGW.Probability.RandomWalk.walkPath, ih (by omega),
      List.sum_take_succ _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_ofFn, pairCode]
    rw [← hz ⟨k, by omega⟩]

private theorem mem_whitePacketExcursion_iff {Ω : Type*} (Z : ℕ → Ω → ℕ × ℕ)
    (N A : ℕ) (S : Set (List (ℕ × ℕ))) (ω : Ω) :
    ω ∈ whitePacketExcursion Z N A ∩ {ω | List.ofFn (fun i : Fin A => Z i.1 ω) ∈ S} ↔
      List.ofFn (fun i : Fin A => Z i.1 ω) ∈ whiteWordSet N A S := by
  have hw := fun k (hk : k ≤ A) => walkPath_eq_take A (fun i : Fin A => Z i.1 ω) k hk
    (fun i => Z i ω) (fun _ => rfl)
  have hfst : (∑ i ∈ Finset.range A, (Z i ω).1) =
      ((List.ofFn fun i : Fin A => Z i.1 ω).map Prod.fst).sum := by
    rw [List.map_ofFn, List.sum_ofFn, Finset.sum_range]
    rfl
  have hlen : ((List.ofFn fun i : Fin A => Z i.1 ω).map pairCode).length = A := by simp
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hS⟩
    refine ⟨hS, ⟨fun x hx => ?_, ?_, fun i hi => ?_⟩, List.length_ofFn, hfst ▸ h1⟩
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
      unfold pairCode
      omega
    · rw [hw A le_rfl, List.take_of_length_le hlen.le] at h2
      exact h2
    · have := h3 i (hlen ▸ hi)
      rw [hw i (hlen ▸ hi).le] at this
      omega
  · rintro ⟨hS, ⟨-, hsum, hpre⟩, -, hN⟩
    refine ⟨⟨hfst.trans hN, ?_, fun k hk => ?_⟩, hS⟩
    · rw [hw A le_rfl, List.take_of_length_le hlen.le]
      exact hsum
    · rw [hw k hk.le]
      have := hpre k (by rw [hlen]; exact hk)
      omega

private theorem measure_packet_vector {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : ℕ → Ω → ℕ × ℕ) (w : VertexType → ℕ → ℝ≥0) (A : ℕ)
    (hindep : iIndepFun Z μ)
    (hatom : ∀ k p, μ {ω | Z k ω = p} =
      (twoCoordinateStepWeight (fun c => w (if c = .even then .odd else .even)) p : ℝ≥0∞))
    (v : Fin A → ℕ × ℕ) :
    μ {ω | (fun i : Fin A => Z i.1 ω) = v} =
      ∏ i, (twoCoordinateStepWeight (swapColours w) (v i) : ℝ≥0∞) := by
  let v' : ℕ → ℕ × ℕ := fun i => if h : i < A then v ⟨i, h⟩ else (0, 0)
  have hset : {ω | (fun i : Fin A => Z i.1 ω) = v} =
      ⋂ i ∈ Finset.range A, Z i ⁻¹' {v' i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Set.mem_preimage,
      Set.mem_singleton_iff, v']
    constructor
    · rintro h i hi
      rw [dite_eq_left hi, ← h]
    · intro h
      funext i
      have := h i.1 i.2
      rwa [dite_eq_left i.2] at this
  rw [hset, hindep.measure_inter_preimage_eq_mul (Finset.range A)
    (fun i _ => measurableSet_singleton _), Finset.prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hv : v' i = v i := dite_eq_left i.2
  rw [hv, ← swap_fun_eq, ← hatom i (v i)]
  rfl

open scoped Classical in
private theorem measure_whitePacketExcursion_inter {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : ℕ → Ω → ℕ × ℕ) (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (hmeas : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z μ)
    (hatom : ∀ k p, μ {ω | Z k ω = p} =
      (twoCoordinateStepWeight (fun c => w (if c = .even then .odd else .even)) p : ℝ≥0∞))
    (S : Set (List (ℕ × ℕ))) :
    μ (whitePacketExcursion Z N A ∩ {ω | List.ofFn (fun i : Fin A => Z i.1 ω) ∈ S}) =
      ∑ c : CountCell .odd N A, if whitePackets c.1.tree ∈ S then
        (twoTypeWeight w c.1 : ℝ≥0∞) else 0 := by
  let V : Ω → (Fin A → ℕ × ℕ) := fun ω i => Z i.1 ω
  have hV : Measurable V := Measurable.of_eval fun (i : Fin A) => hmeas i.1
  let T : Set (Fin A → ℕ × ℕ) := {v | List.ofFn v ∈ whiteWordSet N A S}
  have hT : MeasurableSet T := (Set.to_countable T).measurableSet
  have hpre : whitePacketExcursion Z N A ∩ {ω | List.ofFn (fun i : Fin A => Z i.1 ω) ∈ S} =
      V ⁻¹' T := by
    ext ω
    exact mem_whitePacketExcursion_iff Z N A S ω
  rw [sum_countCell_odd, hpre, ← Measure.map_apply hV hT,
    ← Measure.tsum_indicator_apply_singleton _ T hT]
  have hinj : Function.Injective (fun v : Fin A → ℕ × ℕ => List.ofFn v) :=
    List.ofFn_injective
  rw [pk_tsum_indicator_comp (fun v : Fin A → ℕ × ℕ => List.ofFn v) hinj _ ?_]
  · refine tsum_congr fun v => ?_
    by_cases hv : List.ofFn v ∈ whiteWordSet N A S
    · rw [Set.indicator_of_mem (show v ∈ T from hv), Set.indicator_of_mem hv,
        Measure.map_apply hV (measurableSet_singleton v)]
      have hset : V ⁻¹' {v} = {ω | (fun i : Fin A => Z i.1 ω) = v} := rfl
      rw [hset, measure_packet_vector μ Z w A hindep hatom v, List.map_ofFn, List.prod_ofFn]
      rfl
    · rw [Set.indicator_of_notMem (show v ∉ T from hv), Set.indicator_of_notMem hv]
  · intro y hy
    obtain ⟨-, -, hlen, -⟩ := hy
    subst hlen
    exact ⟨fun i => y[i.1], List.ofFn_getElem⟩

/-- Colour-exchanged ordinary two-type excursion coding. Flatten the ordered black offspring
compositions under each white vertex. The resulting packet law uses the two-coordinate step
weights with the two colours exchanged. The probability-measure instance is kept from the source's
standing assumption although the atom computation does not use it. -/
@[nolint unusedArguments] private theorem whitePacketExcursionLaw_apply {Ω : Type*}
    [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℕ × ℕ) (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < countNormalizer w .odd N A)
    (hmeas : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z μ)
    (hatom : ∀ k p, μ {ω | Z k ω = p} =
      (twoCoordinateStepWeight (fun c => w (if c = .even then .odd else .even)) p : ℝ≥0∞))
    (S : Set (List (ℕ × ℕ))) :
    μ (whitePacketExcursion Z N A) = (countNormalizer w .odd N A : ℝ≥0∞) ∧
    (countPMF w .odd N A h).toOuterMeasure {t | whitePackets t.1.tree ∈ S} =
      μ (whitePacketExcursion Z N A ∩ {ω | List.ofFn (fun i : Fin A => Z i.1 ω) ∈ S}) /
        (countNormalizer w .odd N A : ℝ≥0∞) := by
  constructor
  · have h := measure_whitePacketExcursion_inter μ Z w N A hmeas hindep hatom Set.univ
    simp only [Set.mem_univ, Set.ofPred_true, Set.inter_univ, ite_true] at h
    rw [h, countNormalizer, ENNReal.ofNNReal_finsetSum]
  · rw [measure_whitePacketExcursion_inter μ Z w N A hmeas hindep hatom S,
      PMF.toOuterMeasure_apply, tsum_fintype, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hS : whitePackets c.1.tree ∈ S
    · rw [Set.indicator_of_mem (show c ∈ {t : CountCell .odd N A |
        whitePackets t.1.tree ∈ S} from hS), ite_eq_left hS, countPMF_apply, div_eq_mul_inv]
    · rw [Set.indicator_of_notMem (show c ∉ {t : CountCell .odd N A |
        whitePackets t.1.tree ∈ S} from hS), ite_eq_right hS, zero_mul]

end BGW.Multitype.TwoType
