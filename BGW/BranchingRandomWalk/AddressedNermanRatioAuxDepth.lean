/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxAbstract
import Mathlib.Probability.Independence.InfinitePi

/-!
# Iteration of fresh child samples on finite-depth address sets
-/

public section

noncomputable section

open BGW.LocallyFinite Filter Function MeasureTheory ProbabilityTheory

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

/-- Addresses of length at most a deterministic generation. -/
abbrev DepthAddress (n : ℕ) := {u : Address // u.length ≤ n}

private def rootAtDepth (n : ℕ) : DepthAddress n := ⟨[], Nat.zero_le _⟩

private def consAtDepth {n : ℕ} (j : ℕ) (u : DepthAddress n) : DepthAddress (n + 1) :=
  ⟨j :: u.val, Nat.succ_le_succ u.property⟩

private def assembleDepth {D : Type*} {n : ℕ} (x : D × (ℕ → DepthAddress n → D))
    (u : DepthAddress (n + 1)) : D :=
  match u with
  | ⟨[], _⟩ => x.1
  | ⟨j :: v, h⟩ => x.2 j ⟨v, Nat.le_of_succ_le_succ h⟩

private theorem measurable_assembleDepth {D : Type*} [MeasurableSpace D] (n : ℕ) :
    Measurable (assembleDepth (D := D) (n := n)) := by
  apply Measurable.of_eval
  intro u
  rcases u with ⟨u, hu⟩
  cases u with
  | nil => exact measurable_fst
  | cons j v =>
    exact (measurable_pi_apply (⟨v, Nat.le_of_succ_le_succ hu⟩ : DepthAddress n)).comp
      ((measurable_pi_apply j).comp measurable_snd)

private theorem iid_assembleDepth {D : Type*} [MeasurableSpace D]
    (ρ : Measure D) [IsProbabilityMeasure ρ] (n : ℕ) :
    (ρ.prod (Measure.infinitePi fun _ : ℕ =>
      Measure.infinitePi fun _ : DepthAddress n => ρ)).map assembleDepth =
      Measure.infinitePi (fun _ : DepthAddress (n + 1) => ρ) := by
  let P := Measure.infinitePi (fun _ : DepthAddress (n + 1) => ρ)
  let E (p : ℕ × DepthAddress n) := consAtDepth p.1 p.2
  let x := rootAtDepth (n + 1)
  let L (f : DepthAddress (n + 1) → D) := f x
  let R (f : DepthAddress (n + 1) → D) := fun p => f (E p)
  let T (f : DepthAddress (n + 1) → D) := fun j v => f (consAtDepth j v)
  let c := MeasurableEquiv.curry ℕ (DepthAddress n) D
  have hE : Injective E := by
    rintro ⟨j, u⟩ ⟨k, v⟩ h
    have he := List.cons.inj (congrArg Subtype.val h)
    exact Prod.ext he.1 (Subtype.ext he.2)
  have hdis : Disjoint ({x} : Set (DepthAddress (n + 1))) (Set.range E) := by
    rw [Set.disjoint_singleton_left]
    rintro ⟨⟨j, u⟩, h⟩
    exact List.cons_ne_nil _ _ (congrArg Subtype.val h)
  have hmL : Measurable L := measurable_pi_apply x
  have hmR : Measurable R := Measurable.of_eval fun _ => measurable_pi_apply _
  have hmT : Measurable T := c.measurable.comp hmR
  have hLT : IndepFun L T P := by
    have h := (iIndepFun_infinitePi (P := fun _ : DepthAddress (n + 1) => ρ)
      (X := fun _ (d : D) => d) (fun _ => measurable_id)).indepFun_set _ _ hdis
        (fun _ => measurable_pi_apply _)
    exact h.comp (measurable_pi_apply ⟨x, Set.mem_singleton _⟩)
      (c.measurable.comp (Measurable.of_eval fun p =>
        measurable_pi_apply (⟨E p, Set.mem_range_self p⟩ : Set.range E)))
  have hmap : P.map (fun f => (L f, T f)) =
      ρ.prod (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : DepthAddress n => ρ) := by
    rw [hLT.map_prod_eq_prod_map_map hmL.aemeasurable hmT.aemeasurable,
      show P.map L = ρ from Measure.infinitePi_map_eval _ x,
      show P.map T = (P.map R).map c from (Measure.map_map c.measurable hmR).symm,
      show P.map R = Measure.infinitePi (fun _ : ℕ × DepthAddress n => ρ) from
        Measure.map_infinitePi_infinitePi_of_inj hE]
    exact congrArg (ρ.prod)
      (Measure.infinitePi_map_curry fun (_ : ℕ) (_ : DepthAddress n) => ρ)
  rw [← hmap, Measure.map_map (measurable_assembleDepth n) (hmL.prodMk hmT)]
  have he : assembleDepth ∘ (fun f => (L f, T f)) = id := by
    funext f
    funext u
    obtain ⟨u, hu⟩ := u
    cases u <;> rfl
  rw [he, Measure.map_id]

/-- Fresh child laws on a countable partition iterate to bounded-depth joint laws. The
induction premise for an active child is the bounded-depth law at the previous depth. -/
theorem depthLaw_of_childLaws {W D I : Type*} [MeasurableSpace W] [MeasurableSpace D]
    [Countable I] (μ : Measure W) (ρ : Measure D) [IsProbabilityMeasure ρ]
    (cell : I → Set W) (hcell : ∀ i, MeasurableSet (cell i))
    (hdisjoint : Pairwise (Disjoint on cell)) (hcover : ∀ᵐ w ∂μ, w ∈ ⋃ i, cell i)
    (data : W → Address → D) (hm : ∀ u, Measurable (fun w => data w u))
    (hr : μ.map (fun w => data w []) = ρ)
    (child : I → W → ℕ → W) (hchild : ∀ i, Measurable (child i))
    (ν : I → ℕ → Measure W) [∀ i j, IsProbabilityMeasure (ν i j)]
    (hjoint : ∀ i, (μ.restrict (cell i)).map (fun w => (data w [], child i w)) =
      ((μ.restrict (cell i)).map (fun w => data w [])).prod (Measure.infinitePi (ν i)))
    (branch : I → ℕ → W → Address → D)
    (hmb : ∀ i j u, Measurable (fun w => branch i j w u))
    (hrec : ∀ i w, w ∈ cell i → ∀ j u, data w (j :: u) = branch i j (child i w j) u)
    (hbranch : ∀ n (_ : μ.map (fun w (u : DepthAddress n) => data w u.val) =
        Measure.infinitePi (fun _ : DepthAddress n => ρ)) i j,
      (ν i j).map (fun w (u : DepthAddress n) => branch i j w u.val) =
        Measure.infinitePi (fun _ : DepthAddress n => ρ)) :
    ∀ n, μ.map (fun w (u : DepthAddress n) => data w u.val) =
      Measure.infinitePi (fun _ : DepthAddress n => ρ) := by
  intro n
  induction n with
  | zero =>
    let fill (d : D) := fun _ : DepthAddress 0 => d
    let Z := Measure.infinitePi (fun _ : DepthAddress 0 => ρ)
    have hf : Measurable fill := Measurable.of_eval fun _ => measurable_id
    have hcomp : (fun w (u : DepthAddress 0) => data w u.val) = fill ∘ (fun w => data w []) := by
      funext w u
      have hu := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero u.property)
      simp [hu, fill]
    have hz : Z.map (fun f => f (rootAtDepth 0)) = ρ :=
      Measure.infinitePi_map_eval (fun _ : DepthAddress 0 => ρ) (rootAtDepth 0)
    rw [hcomp, ← Measure.map_map hf (hm []), hr]
    conv_lhs => rw [← hz, Measure.map_map hf (measurable_pi_apply (rootAtDepth 0))]
    have he : fill ∘ (fun f => f (rootAtDepth 0)) = id := by
      funext f u
      exact congrArg f (Subtype.ext (List.eq_nil_of_length_eq_zero
        (Nat.eq_zero_of_le_zero u.property))).symm
    rw [he, Measure.map_id]
  | succ n ih =>
    let Z := Measure.infinitePi (fun _ : DepthAddress n => ρ)
    let allChildren := Measure.infinitePi (fun _ : ℕ => Z)
    let d (w : W) (u : DepthAddress (n + 1)) := data w u.val
    have hd : Measurable d := Measurable.of_eval fun u => hm u.val
    let r (w : W) := data w []
    have hlocal (i : I) : (μ.restrict (cell i)).map d =
        ((((μ.restrict (cell i)).map r).prod allChildren).map assembleDepth) := by
      let F (w : W) := (r w, child i w)
      let B (j : ℕ) (w : W) (u : DepthAddress n) := branch i j w u.val
      let G (z : ℕ → W) := fun j => B j (z j)
      have hB (j : ℕ) : Measurable (B j) := Measurable.of_eval fun u => hmb i j u.val
      have hG : Measurable G := Measurable.of_eval fun j => (hB j).comp (measurable_pi_apply j)
      have hF : Measurable F := (hm []).prodMk (hchild i)
      have he : d =ᵐ[μ.restrict (cell i)] assembleDepth ∘ Prod.map id G ∘ F := by
        filter_upwards [self_mem_ae_restrict (hcell i)] with w hw
        funext u
        obtain ⟨u, hu⟩ := u
        cases u with
        | nil => rfl
        | cons j v => exact hrec i w hw j v
      rw [Measure.map_congr he, ← Measure.map_map (measurable_assembleDepth n)
        ((measurable_id.prodMap hG).comp hF),
        ← Measure.map_map (measurable_id.prodMap hG) hF, hjoint i,
        ← Measure.map_prod_map _ _ measurable_id hG, Measure.map_id,
        show (Measure.infinitePi (ν i)).map G = allChildren by
          rw [Measure.infinitePi_map_pi _ hB]
          exact congrArg Measure.infinitePi (funext (hbranch n ih i))]
    have hsum : μ = Measure.sum fun i => μ.restrict (cell i) := by
      rw [← Measure.restrict_iUnion hdisjoint hcell,
        Measure.restrict_eq_self_of_ae_mem hcover]
    calc
      μ.map d = Measure.sum fun i => (μ.restrict (cell i)).map d := by
        conv_lhs => rw [hsum, Measure.map_sum hd.aemeasurable]
      _ = Measure.sum (fun i =>
          ((((μ.restrict (cell i)).map r).prod allChildren).map assembleDepth)) :=
        congrArg Measure.sum (funext hlocal)
      _ = (ρ.prod allChildren).map assembleDepth := by
        rw [← Measure.map_sum (measurable_assembleDepth n).aemeasurable, ← Measure.prod_sum_left,
          ← Measure.map_sum (hm []).aemeasurable, ← hsum, hr]
      _ = _ := iid_assembleDepth ρ n

/-- Bounded-depth iid laws give independence on all addresses and the common marginal. -/
theorem independent_of_depthLaw {W D : Type*} [MeasurableSpace W] [MeasurableSpace D]
    (μ : Measure W) [IsProbabilityMeasure μ] (ρ : Measure D) [IsProbabilityMeasure ρ]
    (data : W → Address → D) (hm : ∀ u, Measurable (fun w => data w u))
    (h : ∀ n, μ.map (fun w (u : DepthAddress n) => data w u.val) =
      Measure.infinitePi (fun _ : DepthAddress n => ρ)) :
    iIndepFun (fun u w => data w u) μ ∧ ∀ u, μ.map (fun w => data w u) = ρ := by
  have hmap (u : Address) : μ.map (fun w => data w u) = ρ := by
    let v : DepthAddress u.length := ⟨u, le_rfl⟩
    have hm' : Measurable (fun w (i : DepthAddress u.length) => data w i.val) :=
      Measurable.of_eval fun i => hm i.val
    calc
      _ = (μ.map (fun w (i : DepthAddress u.length) => data w i.val)).map (fun f => f v) :=
        (Measure.map_map (measurable_pi_apply v) hm').symm
      _ = ρ := by rw [h]; exact Measure.infinitePi_map_eval _ _
  refine ⟨iIndepFun_iff_finset.mpr fun s => ?_, hmap⟩
  let n := s.sup List.length
  let e (u : s) : DepthAddress n := ⟨u.val, Finset.le_sup u.property⟩
  have he : Injective e := fun _ _ hh => Subtype.ext (congrArg (fun v : DepthAddress n => v.val) hh)
  have hind : iIndepFun (fun (u : DepthAddress n) w => data w u.val) μ :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map (fun (u : DepthAddress n) => hm u.val)).2
      (by simpa only [hmap] using h n)
  change iIndepFun (fun (u : s) w => data w u.val) μ
  exact hind.precomp (g := e) he

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
