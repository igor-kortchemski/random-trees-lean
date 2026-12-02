/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Cadlag
import all BGW.Laminations.DecoratedFacesAux
import BGW.Laminations.ChordCrossing
import BGW.Laminations.CadlagAux
import BGW.Skorokhod.StepApprox

/-!
# Decorated faces of a càdlàg lamination

For a càdlàg path `Z : D 1 ℝ` and a time-indexed labelling
`ℓ : unitInterval → unitInterval`, this module defines special vertices,
face boundaries, fans, decorated chord relations and their compact codings.
It proves endpoint and exact-level identities, closedness of face boundaries,
noncrossing and the geodesic-lamination property. Under the excursion hypotheses
and H1–H4, the decorated relation is closed, its compact coding equals the raw
chord union, and every compatible chord is contained in that coding.

Source: [KortchemskiMarzouk2015], subsection "Triangulated laminations".
-/

@[expose] public section

open Set Filter Topology
open TopologicalSpace
open BGW.Skorokhod

namespace BGW.Laminations

noncomputable section

open DecoratedFaces

/-! ## §A The special vertex of a jump -/

/-- [KortchemskiMarzouk2015], `p_u(x)` (eq:pu) for a label `x ∈ [0,1]`: the `unitInterval`
infimum of the times `r ≥ u` at which the path is at most the level `Z u - ΔZ(u) * x`. The hitting
condition is `≤`, as in `IsFirstReturn`; the empty hitting set has the junk value `sInf ∅ = 1`. -/
noncomputable def jumpLabelPoint (Z : D 1 ℝ) (u x : unitInterval) : unitInterval :=
  sInf {r : unitInterval | u ≤ r ∧
    Z r ≤ Z u - (Z u - Function.leftLim Z u) * (x : ℝ)}

/-- Label zero gives the jump time itself, with no hypothesis on the path: `u` hits the level
`Z u` and bounds every hitting time below. -/
@[simp]
theorem jumpLabelPoint_zero (Z : D 1 ℝ) (u : unitInterval) : jumpLabelPoint Z u 0 = u := by
  apply le_antisymm
  · exact sInf_le ⟨le_rfl, by simp⟩
  · exact le_sInf fun r hr => hr.1

/-- The special vertex never precedes the jump time. -/
theorem le_jumpLabelPoint (Z : D 1 ℝ) (u x : unitInterval) : u ≤ jumpLabelPoint Z u x := by
  exact le_sInf fun r hr => hr.1

/-- For a nonnegative jump at `u`, a larger label lowers the level and moves the special vertex
forward; in particular every special vertex precedes `jumpLabelPoint Z u 1`. -/
theorem monotone_jumpLabelPoint (Z : D 1 ℝ) {u : unitInterval}
    (hu : Function.leftLim Z u ≤ Z u) : Monotone (jumpLabelPoint Z u) := by
  intro x y hxy
  apply le_sInf
  intro r hr
  apply sInf_le
  refine ⟨hr.1, hr.2.trans ?_⟩
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hxy) (sub_nonneg.mpr hu)

/-- Label one at a positive jump gives the first return of the jump time
([KortchemskiMarzouk2015], face end `t`). Time `1` hits the level `Z(u-) ≥ 0`, so the infimum is
genuine, and right continuity at `u` separates it from `u`. Nonnegative jumps are not needed for
this identification. -/
theorem isFirstReturn_jumpLabelPoint_one (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    {u : unitInterval} (hu : 0 < Z u - Function.leftLim Z u) :
    IsFirstReturn Z u (jumpLabelPoint Z u 1) := by
  have hleft : 0 ≤ Function.leftLim Z u := leftLim_nonneg Z hZpos u
  have hne : {r : unitInterval | u ≤ r ∧
      Z r ≤ Z u - (Z u - Function.leftLim Z u) * (1 : ℝ)}.Nonempty := by
    refine ⟨1, le_top, ?_⟩
    simpa [hZ1] using hleft
  have hlt' : u < firstPassage Z u (Function.leftLim Z u) := by
    apply firstPassage_strict (q := Function.leftLim Z u)
    · intro h
      linarith
    · simpa using hne
  have hlt : u < jumpLabelPoint Z u 1 := by
    simpa [jumpLabelPoint, firstPassage] using hlt'
  refine ⟨hlt, ?_⟩
  have hsets : {r : unitInterval | u ≤ r ∧ Z r ≤ Function.leftLim Z u} =
      {r : unitInterval | u < r ∧ Z r ≤ Function.leftLim Z u} := by
    ext r
    constructor
    · intro hr
      refine ⟨lt_of_le_of_ne hr.1 ?_, hr.2⟩
      intro hur
      subst r
      exact (not_le_of_gt hu) (by simpa using hr.2)
    · exact fun hr => ⟨hr.1.le, hr.2⟩
  simp [jumpLabelPoint]
  rw [Set.Icc.coe_sInf zero_le_one (by simpa using hne), hsets]

/-- Exact-level identity for every label: the path takes exactly the level
`Z u - ΔZ(u) * x` at the special vertex. The hitting set is nonempty (time `1`), right continuity
gives `≤`, and the absence of downward jumps gives `≥` at passage. Without a positive jump at `u`
both sides are `Z u`. -/
theorem jumpLabelPoint_hit (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (u x : unitInterval) :
    Z (jumpLabelPoint Z u x) = Z u - (Z u - Function.leftLim Z u) * (x : ℝ) := by
  have hZu : 0 ≤ Z u := value_nonneg Z hZ1 hZpos u
  have hleft : 0 ≤ Function.leftLim Z u := leftLim_nonneg Z hZpos u
  have hx0 : (0 : ℝ) ≤ x := x.property.1
  have hx1 : (x : ℝ) ≤ 1 := x.property.2
  have hΔ : 0 ≤ Z u - Function.leftLim Z u := sub_nonneg.mpr (hjump u)
  have hq : 0 ≤ Z u - (Z u - Function.leftLim Z u) * (x : ℝ) := by
    have h₁ := mul_nonneg (sub_nonneg.mpr hx1) hZu
    have h₂ := mul_nonneg hx0 hleft
    nlinarith
  have hqu : Z u - (Z u - Function.leftLim Z u) * (x : ℝ) ≤ Z u := by
    nlinarith [mul_nonneg hΔ hx0]
  have hne : {r : unitInterval | u ≤ r ∧
      Z r ≤ Z u - (Z u - Function.leftLim Z u) * (x : ℝ)}.Nonempty := by
    exact ⟨1, le_top, by simpa [hZ1] using hq⟩
  exact firstPassage_eq Z u _ hqu hne hjump

/-- Equality formula of [KortchemskiMarzouk2015] (eq:pu): the `≤` first passage defining
`jumpLabelPoint` equals the first time at or after `u` at which the path equals the level. -/
theorem jumpLabelPoint_eq_sInf_level (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (u x : unitInterval) :
    jumpLabelPoint Z u x = sInf {r : unitInterval | u ≤ r ∧
      Z r = Z u - (Z u - Function.leftLim Z u) * (x : ℝ)} := by
  apply le_antisymm
  · apply le_sInf
    intro r hr
    by_contra hle
    have hlt : r < jumpLabelPoint Z u x := lt_of_not_ge hle
    have hgt := lt_of_lt_firstPassage (Z := Z) hr.1 hlt
    exact (not_lt_of_ge hr.2.le) hgt
  · apply sInf_le
    exact ⟨le_jumpLabelPoint Z u x, jumpLabelPoint_hit Z hZ1 hZpos hjump u x⟩

/-- Face end of [KortchemskiMarzouk2015] (592): at a positive jump, label one gives
`t = inf {r > u : Z r = Z(u-)}`. -/
theorem jumpLabelPoint_one_eq_sInf (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    {u : unitInterval} (hu : 0 < Z u - Function.leftLim Z u) :
    jumpLabelPoint Z u 1 =
      sInf {r : unitInterval | u < r ∧ Z r = Function.leftLim Z u} := by
  have hfr := isFirstReturn_jumpLabelPoint_one Z hZ1 hZpos hu
  have hhit := jumpLabelPoint_hit Z hZ1 hZpos hjump u 1
  apply le_antisymm
  · apply le_sInf
    intro r hr
    by_contra hle
    have hlt : r < firstPassage Z u (Function.leftLim Z u) := by
      simpa [jumpLabelPoint, firstPassage] using (lt_of_not_ge hle)
    have hgt := lt_of_lt_firstPassage (Z := Z) (q := Function.leftLim Z u) hr.1.le hlt
    exact (not_lt_of_ge hr.2.le) (by simpa using hgt)
  · exact sInf_le ⟨hfr.1, by simpa using hhit⟩

/-! ## §B The face boundary of a jump -/

/-- Face boundary `B_u` of [KortchemskiMarzouk2015] (eq:sommets_face), by the running-minimum
formula: the times `r ∈ [u, v]`, `v = jumpLabelPoint Z u 1`, at which `Z r` is the infimum of `Z`
over `[u, r]`. At a time without positive jump, `v = u` and the set is `{u}`
(`faceBoundary_eq_singleton`). -/
def faceBoundary (Z : D 1 ℝ) (u : unitInterval) : Set unitInterval :=
  {r | u ≤ r ∧ r ≤ jumpLabelPoint Z u 1 ∧ Z r = cadlagWindowInf Z (u : ℝ) (r : ℝ)}

/-- The jump time belongs to its face boundary, with no hypothesis on the path. -/
@[simp]
theorem left_mem_faceBoundary (Z : D 1 ℝ) (u : unitInterval) : u ∈ faceBoundary Z u := by
  refine ⟨le_rfl, le_jumpLabelPoint Z u 1, ?_⟩
  apply le_antisymm
  · apply le_cadlagWindowInf Z ⟨u, ⟨le_rfl, le_rfl⟩⟩
    intro t ht
    have htu : t = u := by
      apply Subtype.ext
      exact le_antisymm ht.2 ht.1
    exact le_of_eq (congrArg Z htu.symm)
  · exact cadlagWindowInf_le Z (t := u) ⟨le_rfl, le_rfl⟩

/-- At a time without positive jump the face boundary is the singleton `{u}`. First, `u` satisfies
the label-one inequality. Hence `jumpLabelPoint Z u 1 = u`. At a negative jump, `Z u` is strictly
below the level. No hypothesis on the path. -/
theorem faceBoundary_eq_singleton (Z : D 1 ℝ) {u : unitInterval}
    (h : Z u - Function.leftLim Z u ≤ 0) : faceBoundary Z u = {u} := by
  have hlevel : Z u ≤ Z u - (Z u - Function.leftLim Z u) * (1 : ℝ) := by
    simpa using h
  have hp : jumpLabelPoint Z u 1 = u := by
    apply le_antisymm
    · exact sInf_le ⟨le_rfl, hlevel⟩
    · exact le_jumpLabelPoint Z u 1
  ext r
  constructor
  · intro hr
    rw [Set.mem_singleton_iff]
    exact le_antisymm (hp ▸ hr.2.1) hr.1
  · intro hr
    rw [Set.mem_singleton_iff] at hr
    subst r
    exact left_mem_faceBoundary Z u

/-- [KortchemskiMarzouk2015] (609): every special vertex lies on the face boundary. Before the
special vertex the path stays strictly above its level, which it attains there. -/
theorem jumpLabelPoint_mem_faceBoundary (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (u x : unitInterval) :
    jumpLabelPoint Z u x ∈ faceBoundary Z u := by
  have hhit := jumpLabelPoint_hit Z hZ1 hZpos hjump u x
  refine ⟨le_jumpLabelPoint Z u x, monotone_jumpLabelPoint Z (hjump u) x.property.2, ?_⟩
  rw [hhit]
  apply le_antisymm
  · apply le_cadlagWindowInf Z
      ⟨u, le_rfl, le_jumpLabelPoint Z u x⟩
    intro r hr
    have hru : u ≤ r := by exact_mod_cast hr.1
    by_cases hrp : r = jumpLabelPoint Z u x
    · subst r
      rw [hhit]
    · have hlt : r < jumpLabelPoint Z u x := by
        apply lt_of_le_of_ne _ hrp
        exact_mod_cast hr.2
      exact (lt_of_lt_firstPassage (Z := Z) hru hlt).le
  · exact (cadlagWindowInf_le Z (t := jumpLabelPoint Z u x)
      ⟨le_jumpLabelPoint Z u x, le_rfl⟩).trans_eq hhit

/-- Every face boundary is closed, hence compact ([KortchemskiMarzouk2015], 628; line 633 concerns
compactness of the fan). Limits from the right keep the running-minimum identity by right
continuity; a limit from the left at a positive jump is excluded by H3, and time `1` carries no
positive jump under `hZ1 hZpos`. Without H3 a jump inside a running-minimum arc can cause
nonclosedness. -/
theorem isClosed_faceBoundary (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hbefore : DropsBeforePositiveJump Z) (u : unitInterval) :
    IsClosed (faceBoundary Z u) := by
  apply IsSeqClosed.isClosed
  intro w r hr hwr
  have hur : u ≤ r := (isClosed_Ici : IsClosed (Ici u)).mem_of_tendsto hwr
    (Eventually.of_forall fun n => (hr n).1)
  have hrv : r ≤ jumpLabelPoint Z u 1 :=
    (isClosed_Iic : IsClosed (Iic (jumpLabelPoint Z u 1))).mem_of_tendsto hwr
    (Eventually.of_forall fun n => (hr n).2.1)
  refine ⟨hur, hrv, ?_⟩
  have hinf_le : cadlagWindowInf Z (u : ℝ) (r : ℝ) ≤ Z r :=
    cadlagWindowInf_le Z (t := r) ⟨hur, le_rfl⟩
  apply le_antisymm _ hinf_le
  by_cases hleft : ∃ᶠ n in atTop, w n < r
  · obtain ⟨φ, hφ, hφr⟩ := extraction_of_frequently_atTop hleft
    have hwφ : Tendsto (fun n => w (φ n)) atTop (𝓝 r) := hwr.comp hφ.tendsto_atTop
    have hwithin : Tendsto (fun n => w (φ n)) atTop (𝓝[<] r) :=
      tendsto_nhdsWithin_iff.mpr ⟨hwφ, Eventually.of_forall hφr⟩
    have hZlim : Tendsto (fun n => Z (w (φ n))) atTop (𝓝 (Function.leftLim Z r)) :=
      ((isCadlag Z).tendsto_nhdsLT_leftLim r).comp hwithin
    have hleft_bound : ∀ t : unitInterval, (t : ℝ) ∈ Set.Icc (u : ℝ) (r : ℝ) →
        t < r → Function.leftLim Z r ≤ Z t := by
      intro t ht htr
      apply le_of_tendsto hZlim
      have hev : ∀ᶠ n in atTop, t ≤ w (φ n) :=
        (hwφ.eventually (Ioi_mem_nhds htr)).mono fun _ h => h.le
      filter_upwards [hev] with n hn
      rw [(hr (φ n)).2.2]
      exact cadlagWindowInf_le Z (t := t) ⟨ht.1, hn⟩
    have hnonpos : Z r - Function.leftLim Z r ≤ 0 := by
      by_cases hr1 : r = 1
      · subst r
        rw [hZ1]
        exact sub_nonpos.mpr (leftLim_nonneg Z hZpos 1)
      · have hr1' : r < 1 := lt_top_iff_ne_top.mpr hr1
        have hr0 : 0 < r := bot_le.trans_lt (hφr 0)
        by_contra h
        have hpos : 0 < Z r - Function.leftLim Z r := lt_of_not_ge h
        let ε : ℝ := (r : ℝ) - (w (φ 0) : ℝ)
        have hε : 0 < ε := sub_pos.mpr (hφr 0)
        have hεr : ε ≤ (r : ℝ) := sub_le_self _ (w (φ 0)).property.1
        have hdrop := hbefore r hr0 hr1' hpos ε hε hεr
        have hne : {t : unitInterval |
            (t : ℝ) ∈ Set.Icc ((r : ℝ) - ε) (r : ℝ)}.Nonempty :=
          ⟨r, by simp [hε.le]⟩
        obtain ⟨q, hq, hZq⟩ := exists_window_value_lt Z hne hdrop
        have hwq : w (φ 0) ≤ q := by
          change (w (φ 0) : ℝ) ≤ (q : ℝ)
          simpa only [ε, sub_sub_cancel] using hq.1
        have huq : u ≤ q := (hr (φ 0)).1.trans hwq
        have hqr : q < r := by
          apply lt_of_le_of_ne (by exact_mod_cast hq.2)
          intro hqr
          subst q
          linarith
        exact (not_lt_of_ge (hleft_bound q ⟨huq, hq.2⟩ hqr)) hZq
    apply le_cadlagWindowInf Z ⟨u, le_rfl, hur⟩
    intro t ht
    by_cases htr : t = r
    · subst t
      exact le_rfl
    · have htr' : t < r := by
        apply lt_of_le_of_ne _ htr
        exact_mod_cast ht.2
      exact (sub_nonpos.mp hnonpos).trans (hleft_bound t ht htr')
  · have hright : ∀ᶠ n in atTop, r ≤ w n :=
      not_frequently.mp hleft |>.mono fun _ hn => le_of_not_gt hn
    have hwithin : Tendsto w atTop (𝓝[Ici r] r) :=
      tendsto_nhdsWithin_iff.mpr ⟨hwr, hright⟩
    have hZlim : Tendsto (fun n => Z (w n)) atTop (𝓝 (Z r)) :=
      (rightContinuousWithinAt_Ici_aux Z r).tendsto.comp hwithin
    apply le_of_tendsto hZlim
    filter_upwards [hright] with n hn
    rw [(hr n).2.2]
    apply le_cadlagWindowInf Z ⟨u, le_rfl, hur⟩
    intro t ht
    exact cadlagWindowInf_le Z (t := t) ⟨ht.1, ht.2.trans hn⟩


/-! ## §C Fans, the decorated relation and its compact coding -/

/-- Fans `C_u(ℓ)` of [KortchemskiMarzouk2015] (eq:pu), as a chord relation: at every positive-jump
time `u`, both orientations of the pair joining the special vertex `jumpLabelPoint Z u (ℓ u)` to a
point of the face boundary. Values of `ℓ` off the positive-jump times are not read. -/
def faceFanRelation (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval) :
    Set (unitInterval × unitInterval) :=
  {p | ∃ u, 0 < Z u - Function.leftLim Z u ∧ ∃ r ∈ faceBoundary Z u,
    p = (jumpLabelPoint Z u (ℓ u), r) ∨ p = (r, jumpLabelPoint Z u (ℓ u))}

/-- Decorated chord relation `L(Z,ℓ)` of [KortchemskiMarzouk2015]
(eq:triangulation_stable_canonique): the first-return chords of `Z` together with all fans. -/
def triangulatedChordRelation (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval) :
    Set (unitInterval × unitInterval) :=
  cadlagChordRelation Z ∪ faceFanRelation Z ℓ

/-- The total nonempty compact closure coded by the decorated chord relation, following
`cadlagCompacts`. No raw-union or maximality claim is made here. -/
noncomputable def triangulatedCompacts (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval) :
    NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (triangulatedChordRelation Z ℓ)

/-- A fan chord from the special vertex: at a positive jump, the special vertex is joined to
every point of the face boundary. -/
theorem mem_faceFanRelation_of_mem_faceBoundary (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval)
    {u r : unitInterval} (hu : 0 < Z u - Function.leftLim Z u) (hr : r ∈ faceBoundary Z u) :
    (jumpLabelPoint Z u (ℓ u), r) ∈ faceFanRelation Z ℓ := by
  exact ⟨u, hu, r, hr, Or.inl rfl⟩

/-- Fan membership is invariant under exchanging the two endpoints. -/
theorem faceFanRelation_symm (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval)
    {s t : unitInterval} :
    (s, t) ∈ faceFanRelation Z ℓ ↔ (t, s) ∈ faceFanRelation Z ℓ := by
  constructor <;>
    rintro ⟨u, hu, r, hr, h | h⟩
  · exact ⟨u, hu, r, hr, Or.inr (congrArg Prod.swap h)⟩
  · exact ⟨u, hu, r, hr, Or.inl (congrArg Prod.swap h)⟩
  · exact ⟨u, hu, r, hr, Or.inr (congrArg Prod.swap h)⟩
  · exact ⟨u, hu, r, hr, Or.inl (congrArg Prod.swap h)⟩

/-- Decorated membership is invariant under exchanging the two endpoints. -/
theorem triangulatedChordRelation_symm (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval)
    {s t : unitInterval} :
    (s, t) ∈ triangulatedChordRelation Z ℓ ↔ (t, s) ∈ triangulatedChordRelation Z ℓ := by
  constructor <;> intro h
  · rcases h with h | h
    · exact Or.inl ((cadlagChordRelation_symm Z).mp h)
    · exact Or.inr ((faceFanRelation_symm Z ℓ).mp h)
  · rcases h with h | h
    · exact Or.inl ((cadlagChordRelation_symm Z).mpr h)
    · exact Or.inr ((faceFanRelation_symm Z ℓ).mpr h)

/-- Labellings that agree at every positive-jump time give the same fans. -/
theorem faceFanRelation_congr (Z : D 1 ℝ) {ℓ ℓ' : unitInterval → unitInterval}
    (h : ∀ u, 0 < Z u - Function.leftLim Z u → ℓ u = ℓ' u) :
    faceFanRelation Z ℓ = faceFanRelation Z ℓ' := by
  ext p
  constructor <;> rintro ⟨u, hu, r, hr, hp⟩
  · exact ⟨u, hu, r, hr, by simpa only [h u hu] using hp⟩
  · exact ⟨u, hu, r, hr, by simpa only [h u hu] using hp⟩

/-- Labellings that agree at every positive-jump time give the same decorated relation. -/
theorem triangulatedChordRelation_congr (Z : D 1 ℝ) {ℓ ℓ' : unitInterval → unitInterval}
    (h : ∀ u, 0 < Z u - Function.leftLim Z u → ℓ u = ℓ' u) :
    triangulatedChordRelation Z ℓ = triangulatedChordRelation Z ℓ' := by
  rw [triangulatedChordRelation, triangulatedChordRelation, faceFanRelation_congr Z h]

/-- Labellings that agree at every positive-jump time give the same compact coding. -/
theorem triangulatedCompacts_congr (Z : D 1 ℝ) {ℓ ℓ' : unitInterval → unitInterval}
    (h : ∀ u, 0 < Z u - Function.leftLim Z u → ℓ u = ℓ' u) :
    triangulatedCompacts Z ℓ = triangulatedCompacts Z ℓ' := by
  rw [triangulatedCompacts, triangulatedCompacts, triangulatedChordRelation_congr Z h]

private theorem faceBoundary_le_leftLim {Z : D 1 ℝ} {u r s : unitInterval}
    (hr : r ∈ faceBoundary Z u) (hus : u < s) (hsr : s ≤ r) :
    Z r ≤ Function.leftLim Z s := by
  let _ := nhdsLT_neBot_of_exists_lt ⟨u, hus⟩
  apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim s)
  filter_upwards [Ioo_mem_nhdsLT hus] with q hq
  rw [hr.2.2]
  exact cadlagWindowInf_le Z (t := q) ⟨hq.1.le, hq.2.le.trans (by exact_mod_cast hsr)⟩

private theorem nonCrossingPair_of_sorted_shared {a b c d : unitInterval}
    (hab : a < b) (hcd : c < d)
    (h : a = c ∨ a = d ∨ b = c ∨ b = d) : NonCrossingPair (a, b) (c, d) := by
  rcases h with rfl | rfl | rfl | rfl
  · rcases le_total b d with hbd | hdb
    · exact nonCrossingPair_of_ordered hab hcd (Or.inr (Or.inr (Or.inr ⟨le_rfl, hbd⟩)))
    · exact nonCrossingPair_of_ordered hab hcd (Or.inr (Or.inr (Or.inl ⟨le_rfl, hdb⟩)))
  · exact nonCrossingPair_of_ordered hab hcd (Or.inr (Or.inl le_rfl))
  · exact nonCrossingPair_of_ordered hab hcd (Or.inl le_rfl)
  · rcases le_total a c with hac | hca
    · exact nonCrossingPair_of_ordered hab hcd (Or.inr (Or.inr (Or.inl ⟨hac, le_rfl⟩)))
    · exact nonCrossingPair_of_ordered hab hcd (Or.inr (Or.inr (Or.inr ⟨hca, le_rfl⟩)))

private theorem faceBoundary_eq_right_of_mem_return_interval (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) {u u' v' r : unitInterval}
    (hu : 0 < Z u' - Function.leftLim Z u') (huu : u < u')
    (hfr : IsFirstReturn Z u' v') (hr : r ∈ faceBoundary Z u)
    (hu'r : u' ≤ r) (hrv : r < v') : r = v' := by
  have hfr' := (isFirstReturn_iff Z hjump).mp hfr
  by_cases hru : r = u'
  · subst r
    have hle := faceBoundary_le_leftLim hr huu le_rfl
    exact ((not_le_of_gt hu) (by simpa using hle)).elim
  · have hlt : u' < r := lt_of_le_of_ne hu'r (Ne.symm hru)
    have hle := faceBoundary_le_leftLim (s := u') hr huu hu'r
    exact ((not_lt_of_ge hle) (hfr'.2.2 r ⟨hlt, hrv⟩)).elim

private theorem nonCrossingPair_sorted_boundary_return (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    {u a b c d : unitInterval} (hu : 0 < Z u - Function.leftLim Z u)
    (hab : a < b) (hcd : c < d) (ha : a ∈ faceBoundary Z u) (hb : b ∈ faceBoundary Z u)
    (hfr : IsFirstReturn Z c d) : NonCrossingPair (a, b) (c, d) := by
  by_cases hbc : b ≤ c
  · exact nonCrossingPair_of_ordered hab hcd (Or.inl hbc)
  by_cases hda : d ≤ a
  · exact nonCrossingPair_of_ordered hab hcd (Or.inr (Or.inl hda))
  by_cases hac : a ≤ c
  · rcases hac.eq_or_lt with rfl | hac
    · exact nonCrossingPair_of_sorted_shared hab hcd (Or.inl rfl)
    · by_cases hdb : d ≤ b
      · exact nonCrossingPair_of_ordered hab hcd
          (Or.inr (Or.inr (Or.inl ⟨hac.le, hdb⟩)))
      · have hcb : c < b := lt_of_not_ge hbc
        have hbd : b < d := lt_of_not_ge hdb
        have hle := faceBoundary_le_leftLim hb (ha.1.trans_lt hac) hcb.le
        have hfr' := (isFirstReturn_iff Z hjump).mp hfr
        exact ((not_lt_of_ge hle) (hfr'.2.2 b ⟨hcb, hbd⟩)).elim
  · have hca : c < a := lt_of_not_ge hac
    have had : a < d := lt_of_not_ge hda
    · by_cases hbd : b ≤ d
      · exact nonCrossingPair_of_ordered hab hcd
          (Or.inr (Or.inr (Or.inr ⟨le_of_not_ge hac, hbd⟩)))
      · have hdb : d < b := lt_of_not_ge hbd
        have huc : u < c := by
          by_contra huc
          have huv := isFirstReturn_jumpLabelPoint_one Z hZ1 hZpos hu
          rcases firstReturn_order_cases_aux Z hjump huv hfr with hv | hd | ⟨huc', hd⟩ |
            ⟨hcu, hv⟩
          · have hcv : c < jumpLabelPoint Z u 1 :=
              hca.trans (had.trans (hdb.trans_le hb.2.1))
            exact (not_le_of_gt hcv) hv
          · exact (not_le_of_gt (ha.1.trans_lt had)) hd
          · have hcu : c = u := le_antisymm (le_of_not_gt huc) huc'
            subst c
            have heq := isFirstReturn_right_unique Z hfr huv
            have hdv : d < jumpLabelPoint Z u 1 := hdb.trans_le hb.2.1
            exact (ne_of_lt hdv) heq
          · have hdv : d < jumpLabelPoint Z u 1 := hdb.trans_le hb.2.1
            exact (not_le_of_gt hdv) hv
        have hle := faceBoundary_le_leftLim (s := c) ha huc hca.le
        have hfr' := (isFirstReturn_iff Z hjump).mp hfr
        exact ((not_lt_of_ge hle) (hfr'.2.2 a ⟨hca, had⟩)).elim

private theorem fan_pair_data (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) {a b : unitInterval}
    (hfan : (a, b) ∈ faceFanRelation Z ℓ) :
    ∃ u, 0 < Z u - Function.leftLim Z u ∧ a ∈ faceBoundary Z u ∧ b ∈ faceBoundary Z u ∧
      (a = jumpLabelPoint Z u (ℓ u) ∨ b = jumpLabelPoint Z u (ℓ u)) := by
  rcases hfan with ⟨u, hu, r, hr, hp | hp⟩
  · have ha : a = jumpLabelPoint Z u (ℓ u) := congrArg Prod.fst hp
    have hb : b = r := congrArg Prod.snd hp
    exact ⟨u, hu, by rw [ha]; exact jumpLabelPoint_mem_faceBoundary Z hZ1 hZpos hjump u (ℓ u),
      by rw [hb]; exact hr, Or.inl ha⟩
  · have ha : a = r := congrArg Prod.fst hp
    have hb : b = jumpLabelPoint Z u (ℓ u) := congrArg Prod.snd hp
    exact ⟨u, hu, by rw [ha]; exact hr,
      by rw [hb]; exact jumpLabelPoint_mem_faceBoundary Z hZ1 hZpos hjump u (ℓ u), Or.inr hb⟩

private theorem nonCrossingPair_sorted_fans_lt (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) {u u' a b c d : unitInterval}
    (hu' : 0 < Z u' - Function.leftLim Z u')
    (huu : u < u') (hab : a < b) (hcd : c < d)
    (ha : a ∈ faceBoundary Z u) (hb : b ∈ faceBoundary Z u)
    (hc : c ∈ faceBoundary Z u') (hd : d ∈ faceBoundary Z u') :
    NonCrossingPair (a, b) (c, d) := by
  have hfr' := isFirstReturn_jumpLabelPoint_one Z hZ1 hZpos hu'
  by_cases hv : jumpLabelPoint Z u 1 ≤ u'
  · exact nonCrossingPair_of_ordered hab hcd
      (Or.inl (hb.2.1.trans (hv.trans hc.1)))
  by_cases hbc : b ≤ c
  · exact nonCrossingPair_of_ordered hab hcd (Or.inl hbc)
  by_cases hda : d ≤ a
  · exact nonCrossingPair_of_ordered hab hcd (Or.inr (Or.inl hda))
  by_cases hac : a ≤ c
  · rcases hac.eq_or_lt with rfl | hac
    · exact nonCrossingPair_of_sorted_shared hab hcd (Or.inl rfl)
    · by_cases hdb : d ≤ b
      · exact nonCrossingPair_of_ordered hab hcd
          (Or.inr (Or.inr (Or.inl ⟨hac.le, hdb⟩)))
      · have hcb : c < b := lt_of_not_ge hbc
        have hbd : b < d := lt_of_not_ge hdb
        have hbv : b < jumpLabelPoint Z u' 1 := hbd.trans_le hd.2.1
        have hbeq := faceBoundary_eq_right_of_mem_return_interval Z hjump hu' huu hfr' hb
          (hc.1.trans hcb.le) hbv
        exact ((ne_of_lt hbv) hbeq).elim
  · have hca : c < a := lt_of_not_ge hac
    have had : a < d := lt_of_not_ge hda
    by_cases hbd : b ≤ d
    · exact nonCrossingPair_of_ordered hab hcd
        (Or.inr (Or.inr (Or.inr ⟨le_of_not_ge hac, hbd⟩)))
    · have hav : a < jumpLabelPoint Z u' 1 := had.trans_le hd.2.1
      have haeq := faceBoundary_eq_right_of_mem_return_interval Z hjump hu' huu hfr' ha
        (hc.1.trans hca.le) hav
      exact ((ne_of_lt hav) haeq).elim

private theorem nonCrossingPair_sorted_fans (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (ℓ : unitInterval → unitInterval)
    {a b c d : unitInterval} (hab : a < b) (hcd : c < d)
    (hp : (a, b) ∈ faceFanRelation Z ℓ) (hq : (c, d) ∈ faceFanRelation Z ℓ) :
    NonCrossingPair (a, b) (c, d) := by
  obtain ⟨u, hu, ha, hb, hap⟩ := fan_pair_data Z ℓ hZ1 hZpos hjump hp
  obtain ⟨u', hu', hc, hd, hcp⟩ := fan_pair_data Z ℓ hZ1 hZpos hjump hq
  rcases lt_trichotomy u u' with huu | rfl | huu
  · exact nonCrossingPair_sorted_fans_lt Z hZ1 hZpos hjump hu' huu hab hcd ha hb hc hd
  · apply nonCrossingPair_of_sorted_shared hab hcd
    rcases hap with rfl | rfl <;> rcases hcp with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · exact NonCrossingPair.symm
      (nonCrossingPair_sorted_fans_lt Z hZ1 hZpos hjump hu huu hcd hab hc hd ha hb)

private theorem nonCrossingPair_fan_return (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (ℓ : unitInterval → unitInterval)
    {a b c d : unitInterval} (hfan : (a, b) ∈ faceFanRelation Z ℓ)
    (hfr : IsFirstReturn Z c d) : NonCrossingPair (a, b) (c, d) := by
  rcases hfan with ⟨u, hu, r, hr, hp | hp⟩ <;>
    have hp' : jumpLabelPoint Z u (ℓ u) ∈ faceBoundary Z u :=
      jumpLabelPoint_mem_faceBoundary Z hZ1 hZpos hjump u (ℓ u)
  · have hpa : a = jumpLabelPoint Z u (ℓ u) := congrArg Prod.fst hp
    have hpb : b = r := congrArg Prod.snd hp
    have ha : a ∈ faceBoundary Z u := by rw [hpa]; exact hp'
    have hb : b ∈ faceBoundary Z u := by rw [hpb]; exact hr
    rcases lt_or_ge a b with hab | hba
    · exact nonCrossingPair_sorted_boundary_return Z hjump hZ1 hZpos hu hab hfr.1 ha hb hfr
    · rcases hba.eq_or_lt with rfl | hba
      · exact nonCrossingPair_diagonal_left b (c, d)
      · exact (nonCrossingPair_swap_left_aux (a, b) (c, d)).mp
          (nonCrossingPair_sorted_boundary_return Z hjump hZ1 hZpos hu hba hfr.1 hb ha hfr)
  · have hpa : a = r := congrArg Prod.fst hp
    have hpb : b = jumpLabelPoint Z u (ℓ u) := congrArg Prod.snd hp
    have ha : a ∈ faceBoundary Z u := by rw [hpa]; exact hr
    have hb : b ∈ faceBoundary Z u := by rw [hpb]; exact hp'
    rcases lt_or_ge a b with hab | hba
    · exact nonCrossingPair_sorted_boundary_return Z hjump hZ1 hZpos hu hab hfr.1 ha hb hfr
    · rcases hba.eq_or_lt with rfl | hba
      · exact nonCrossingPair_diagonal_left b (c, d)
      · exact (nonCrossingPair_swap_left_aux (a, b) (c, d)).mp
          (nonCrossingPair_sorted_boundary_return Z hjump hZ1 hZpos hu hba hfr.1 hb ha hfr)

private theorem nonCrossingPair_fan_fan (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (ℓ : unitInterval → unitInterval)
    {a b c d : unitInterval} (hp : (a, b) ∈ faceFanRelation Z ℓ)
    (hq : (c, d) ∈ faceFanRelation Z ℓ) : NonCrossingPair (a, b) (c, d) := by
  by_cases hab : a = b
  · subst b
    exact nonCrossingPair_diagonal_left a (c, d)
  by_cases hcd : c = d
  · subst d
    exact NonCrossingPair.symm (nonCrossingPair_diagonal_left c (a, b))
  rcases lt_or_gt_of_ne hab with hab | hba <;> rcases lt_or_gt_of_ne hcd with hcd | hdc
  · exact nonCrossingPair_sorted_fans Z hZ1 hZpos hjump ℓ hab hcd hp hq
  · exact (nonCrossingPair_swap_right_aux (a, b) (c, d)).mp
      (nonCrossingPair_sorted_fans Z hZ1 hZpos hjump ℓ hab hdc hp
        ((faceFanRelation_symm Z ℓ).mpr hq))
  · exact (nonCrossingPair_swap_left_aux (a, b) (c, d)).mp
      (nonCrossingPair_sorted_fans Z hZ1 hZpos hjump ℓ hba hcd
        ((faceFanRelation_symm Z ℓ).mpr hp) hq)
  · exact (nonCrossingPair_swap_left_aux (a, b) (c, d)).mp
      ((nonCrossingPair_swap_right_aux (b, a) (c, d)).mp
        (nonCrossingPair_sorted_fans Z hZ1 hZpos hjump ℓ hba hdc
          ((faceFanRelation_symm Z ℓ).mpr hp) ((faceFanRelation_symm Z ℓ).mpr hq)))

/-- [KortchemskiMarzouk2015], Proposition `prop:triangulation_stable_canonique`, noncrossing part
(622–626): for every labelling, the decorated chord relation is noncrossing. Only `hZ1 hZpos hjump`
are used; H1–H4 are not needed. -/
theorem nonCrossingFamily_triangulatedChordRelation (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (ℓ : unitInterval → unitInterval) :
    NonCrossingFamily (triangulatedChordRelation Z ℓ) := by
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hq
  rcases hp with hp | hp
  · rcases hq with hq | hq
    · exact nonCrossingFamily_cadlagChordRelation Z hjump (a, b) hp (c, d) hq
    · change a = b ∨ IsFirstReturn Z a b ∨ IsFirstReturn Z b a at hp
      rcases hp with rfl | hp | hp
      · exact nonCrossingPair_diagonal_left a (c, d)
      · exact NonCrossingPair.symm (nonCrossingPair_fan_return Z hZ1 hZpos hjump ℓ hq hp)
      · exact NonCrossingPair.symm ((nonCrossingPair_swap_right_aux (c, d) (a, b)).mp
          (nonCrossingPair_fan_return Z hZ1 hZpos hjump ℓ hq hp))
  · rcases hq with hq | hq
    · change c = d ∨ IsFirstReturn Z c d ∨ IsFirstReturn Z d c at hq
      rcases hq with rfl | hq | hq
      · exact NonCrossingPair.symm (nonCrossingPair_diagonal_left c (a, b))
      · exact nonCrossingPair_fan_return Z hZ1 hZpos hjump ℓ hp hq
      · exact (nonCrossingPair_swap_right_aux (a, b) (c, d)).mp
          (nonCrossingPair_fan_return Z hZ1 hZpos hjump ℓ hp hq)
    · exact nonCrossingPair_fan_fan Z hZ1 hZpos hjump ℓ hp hq

/-- For every labelling, the total closure coded by the decorated relation is a geodesic
lamination. Maximality (a triangulation) is proved separately. -/
theorem isGeodesicLamination_triangulatedCompacts (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (ℓ : unitInterval → unitInterval) :
    IsGeodesicLamination (triangulatedCompacts Z ℓ) := by
  exact isGeodesicLamination_codedCompactsOfRelation
    (nonCrossingFamily_triangulatedChordRelation Z hZ1 hZpos hjump ℓ)

/-- The decorated coding contains the coding of the first-return chords, with no hypothesis. -/
theorem cadlagCompacts_le_triangulatedCompacts (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval) :
    cadlagCompacts Z ≤ triangulatedCompacts Z ℓ := by
  change closure (codedSet (cadlagChordRelation Z)) ⊆
    closure (codedSet (triangulatedChordRelation Z ℓ))
  apply closure_mono
  apply Set.union_subset_union (Subset.refl _)
  intro z hz
  simp only [Set.mem_iUnion] at hz ⊢
  obtain ⟨p, hp, hz⟩ := hz
  exact ⟨p, Or.inl hp, hz⟩

/-! ## Closedness, the raw union, and maximality -/

private theorem eventually_jump_lt_of_no_frequent_time (Z : D 1 ℝ)
    {u : ℕ → unitInterval} (hu : ∀ r, ¬ ∃ᶠ n in atTop, u n = r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Z (u n) - Function.leftLim Z (u n) < ε := by
  let S := {t : unitInterval | ε / 2 < dist (Function.leftLim Z t) (Z t)}
  have hS : S.Finite := finite_setOf_jump_gt Z (half_pos hε)
  have he : ∀ᶠ n in atTop, u n ∉ S := by
    rw [← not_frequently]
    intro h
    have hfreq : ∃ᶠ n in atTop, ∃ r ∈ S, u n = r :=
      h.mono fun n hn => ⟨u n, hn, rfl⟩
    obtain ⟨r, -, hr⟩ := hS.frequently_exists.mp hfreq
    exact hu r hr
  filter_upwards [he] with n hn
  change ¬ ε / 2 < dist (Function.leftLim Z (u n)) (Z (u n)) at hn
  rw [dist_comm, Real.dist_eq] at hn
  exact (le_abs_self _).trans_lt ((le_of_not_gt hn).trans_lt (half_lt_self hε))

private theorem faceBoundary_limit_eq_endpoint (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hbefore : DropsBeforePositiveJump Z)
    {u w : ℕ → unitInterval} {s t r : unitInterval}
    (hw : Tendsto w atTop (𝓝 r)) (hfr : IsFirstReturn Z s t)
    (hvw : ∀ n, w n ∈ faceBoundary Z (u n)) (hsr : s ≤ r) (hrt : r ≤ t)
    (hZ : Tendsto (fun n => Z (u n)) atTop (𝓝 (Z t))) :
    r = s ∨ r = t := by
  by_contra! hne
  have hr : r ∈ Ioo s t := ⟨lt_of_le_of_ne hsr hne.1.symm, lt_of_le_of_ne hrt hne.2⟩
  obtain ⟨_, hlevel, hopen⟩ := (isFirstReturn_iff Z hjump).mp hfr
  have hopen' : ∀ x ∈ Ioo s t, Z t < Z x := by rw [hlevel]; exact hopen
  have hlower : Z t ≤ Function.leftLim Z r := by
    let _ := nhdsLT_neBot_of_exists_lt ⟨s, hr.1⟩
    apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim r)
    filter_upwards [Ioo_mem_nhdsLT hr.1] with x hx
    exact (hopen' x ⟨hx.1, hx.2.trans hr.2⟩).le
  have hleft : Z t < Function.leftLim Z r := by
    apply lt_of_le_of_ne hlower
    intro heq
    have hj : Function.leftLim Z r < Z r := by rw [← heq]; exact hopen' r hr
    obtain ⟨x, hx, hxZ⟩ := exists_lt_before_jump Z hjump hbefore hr.1 (hr.2.trans_le le_top) hj
    rw [← heq] at hxZ
    exact (hopen' x ⟨hx.1, hx.2.trans hr.2⟩).not_ge hxZ.le
  obtain ⟨c, htc, hcr⟩ := exists_between hleft
  have hnear : ∀ᶠ x in 𝓝 r, c < Z x := by
    rw [← nhdsLT_sup_nhdsGE r, Filter.eventually_sup]
    exact ⟨((isCadlag Z).tendsto_nhdsLT_leftLim r).eventually (Ioi_mem_nhds hcr),
      (rightContinuousWithinAt_Ici_aux Z r).tendsto.eventually
        (Ioi_mem_nhds (hcr.trans_le (hjump r)))⟩
  have hle (n : ℕ) : Z (w n) ≤ Z (u n) := by
    rw [(hvw n).2.2]
    exact cadlagWindowInf_le Z (t := u n) ⟨le_rfl, (hvw n).1⟩
  obtain ⟨n, hn, hcn⟩ := ((hw.eventually hnear).and (hZ.eventually (Iio_mem_nhds htc))).exists
  exact (hle n).not_gt (hcn.trans hn)

private theorem mem_fan_of_tendsto_of_fixed_jump (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hbefore : DropsBeforePositiveJump Z) {u : unitInterval}
    (hu : 0 < Z u - Function.leftLim Z u) {p : ℕ → unitInterval × unitInterval}
    {q : unitInterval × unitInterval} (hq : Tendsto p atTop (𝓝 q))
    (hp : ∀ n, (p n).1 ∈ faceBoundary Z u ∧ (p n).2 ∈ faceBoundary Z u ∧
      ((p n).1 = jumpLabelPoint Z u (ℓ u) ∨ (p n).2 = jumpLabelPoint Z u (ℓ u))) :
    q ∈ faceFanRelation Z ℓ := by
  let c := jumpLabelPoint Z u (ℓ u)
  have h := isClosed_faceBoundary Z hZ1 hZpos hbefore u
  have hclosed : IsClosed (({c} ×ˢ faceBoundary Z u) ∪ (faceBoundary Z u ×ˢ {c})) :=
    (isClosed_singleton.prod h).union (h.prod isClosed_singleton)
  have hm (n : ℕ) : p n ∈ ({c} ×ˢ faceBoundary Z u) ∪ (faceBoundary Z u ×ˢ {c}) := by
    obtain ⟨ha, hb, he | he⟩ := hp n
    · exact Or.inl ⟨Set.mem_singleton_iff.mpr he, hb⟩
    · exact Or.inr ⟨ha, Set.mem_singleton_iff.mpr he⟩
  rcases hclosed.isSeqClosed hm hq with hx | hx
  · exact ⟨u, hu, q.2, hx.2, Or.inl (Prod.ext (Set.mem_singleton_iff.mp hx.1) rfl)⟩
  · exact ⟨u, hu, q.1, hx.1, Or.inr (Prod.ext rfl (Set.mem_singleton_iff.mp hx.2))⟩

/-- Closedness in the endpoint square, strengthening the planar-union closedness of
[KortchemskiMarzouk2015], Proposition `prop:triangulation_stable_canonique`: under the basic
excursion hypotheses and H1--H4, the raw decorated chord relation is closed. -/
theorem isClosed_triangulatedChordRelation (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hmin : DistinctIntervalMinima Z)
    (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z) (ℓ : unitInterval → unitInterval) :
    IsClosed (triangulatedChordRelation Z ℓ) := by
  have hbase := isClosed_cadlagChordRelation Z hZ0 hZ1 hZpos hjump hmin hafter hbefore hlocal
  apply IsSeqClosed.isClosed
  intro p q hp hq
  by_cases hfreq : ∃ᶠ n in atTop, p n ∈ cadlagChordRelation Z
  · obtain ⟨φ, hφ, hφbase⟩ := extraction_of_frequently_atTop hfreq
    exact Or.inl (hbase.isSeqClosed hφbase (hq.comp hφ.tendsto_atTop))
  have hfan : ∃ᶠ n in atTop, p n ∈ faceFanRelation Z ℓ :=
    ((not_frequently.mp hfreq).mono fun n hn => (hp n).resolve_left hn).frequently
  obtain ⟨ψ, hψ, hψfan⟩ := extraction_of_frequently_atTop hfan
  choose u hu ha hb hap using fun n =>
    fan_pair_data Z ℓ hZ1 hZpos hjump (a := (p (ψ n)).1) (b := (p (ψ n)).2) (hψfan n)
  have hpψ : Tendsto (p ∘ ψ) atTop (𝓝 q) := hq.comp hψ.tendsto_atTop
  by_cases huRep : ∃ r, ∃ᶠ n in atTop, u n = r
  · obtain ⟨r, hr⟩ := huRep
    obtain ⟨φ, hφ, hφr⟩ := extraction_of_frequently_atTop hr
    have hpos : 0 < Z r - Function.leftLim Z r := hφr 0 ▸ hu (φ 0)
    apply Or.inr
    apply mem_fan_of_tendsto_of_fixed_jump Z ℓ hZ1 hZpos hbefore hpos
      (hpψ.comp hφ.tendsto_atTop)
    intro n
    rw [← hφr n]
    exact ⟨ha (φ n), hb (φ n), hap (φ n)⟩
  have huNo r (hr : ∃ᶠ n in atTop, u n = r) : False := huRep ⟨r, hr⟩
  let v n := jumpLabelPoint Z (u n) 1
  obtain ⟨⟨s, t⟩, φ, hφ, hst⟩ := CompactSpace.tendsto_subseq (fun n => (u n, v n))
  have hus : Tendsto (u ∘ φ) atTop (𝓝 s) := hst.fst_nhds
  have hvt : Tendsto (v ∘ φ) atTop (𝓝 t) := hst.snd_nhds
  have hpφ : Tendsto (p ∘ ψ ∘ φ) atTop (𝓝 q) := hpψ.comp hφ.tendsto_atTop
  have hfr (n : ℕ) : IsFirstReturn Z (u (φ n)) (v (φ n)) :=
    isFirstReturn_jumpLabelPoint_one Z hZ1 hZpos (hu (φ n))
  have hbounds {w : ℕ → unitInterval} {r : unitInterval} (hw : Tendsto w atTop (𝓝 r))
      (hm : ∀ n, w n ∈ faceBoundary Z (u (φ n))) : s ≤ r ∧ r ≤ t :=
    ⟨le_of_tendsto_of_tendsto hus hw (Eventually.of_forall fun n => (hm n).1),
      le_of_tendsto_of_tendsto hw hvt (Eventually.of_forall fun n => (hm n).2.1)⟩
  have hqa := hbounds hpφ.fst_nhds (fun n => ha (φ n))
  have hqb := hbounds hpφ.snd_nhds (fun n => hb (φ n))
  by_cases h : s = t
  · subst t
    exact Or.inl (Or.inl ((le_antisymm hqa.2 hqa.1).trans (le_antisymm hqb.2 hqb.1).symm))
  have hslt := lt_of_le_of_ne (hqa.1.trans hqa.2) h
  have hreturn : IsFirstReturn Z s t := by
    rcases hbase.isSeqClosed (fun n => Or.inr (Or.inl (hfr n))) hst with hd | hf | hr
    · exact (h hd).elim
    · exact hf
    · exact (hslt.not_gt hr.1).elim
  have hlevel := tendsto_return_level Z hZ1 hZpos hjump hbefore hfr hus hvt hslt
  have hj : Tendsto (fun n => Z (u n) - Function.leftLim Z (u n)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    exact ⟨fun _ hc => Eventually.of_forall fun n => hc.trans (hu n),
      fun _ hc => eventually_jump_lt_of_no_frequent_time Z huNo hc⟩
  have hZ : Tendsto (fun n => Z (u (φ n))) atTop (𝓝 (Z t)) := by
    have hsum := hlevel.add (hj.comp hφ.tendsto_atTop)
    rw [add_zero] at hsum
    apply hsum.congr
    intro n
    change Function.leftLim Z (u (φ n)) +
      (Z (u (φ n)) - Function.leftLim Z (u (φ n))) = Z (u (φ n))
    ring
  have he {w : ℕ → unitInterval} {r : unitInterval} (hw : Tendsto w atTop (𝓝 r))
      (hm : ∀ n, w n ∈ faceBoundary Z (u (φ n))) (hbnd : s ≤ r ∧ r ≤ t) : r = s ∨ r = t :=
    faceBoundary_limit_eq_endpoint Z hjump hbefore hw hreturn hm hbnd.1 hbnd.2 hZ
  have h₁ := he hpφ.fst_nhds (fun n => ha (φ n)) hqa
  have h₂ := he hpφ.snd_nhds (fun n => hb (φ n)) hqb
  rcases q with ⟨a, b⟩
  change a = s ∨ a = t at h₁
  change b = s ∨ b = t at h₂
  apply Or.inl
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hreturn)
  · exact Or.inr (Or.inr hreturn)
  · exact Or.inl rfl

/-- Raw-union part of [KortchemskiMarzouk2015], Proposition
`prop:triangulation_stable_canonique`: taking the compact closure and adding the degenerate zero
chord are redundant. The compact carrier is exactly the unclosed union coded by the raw decorated
relation. -/
theorem coe_triangulatedCompacts (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hmin : DistinctIntervalMinima Z)
    (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z) (ℓ : unitInterval → unitInterval) :
    (triangulatedCompacts Z ℓ : Set ClosedDisk) =
      codedSet (triangulatedChordRelation Z ℓ) := by
  have hclosed :=
    isClosed_triangulatedChordRelation Z hZ0 hZ1 hZpos hjump hmin hafter hbefore hlocal ℓ
  exact (isCompact_codedSet_of_isClosed hclosed).isClosed.closure_eq

private theorem mem_faceBoundary_of_record (Z : D 1 ℝ) {u r : unitInterval}
    (hur : u ≤ r) (hrv : r ≤ jumpLabelPoint Z u 1)
    (hmin : ∀ x ∈ Icc u r, Z r ≤ Z x) : r ∈ faceBoundary Z u :=
  ⟨hur, hrv, le_antisymm (le_cadlagWindowInf Z ⟨u, le_rfl, hur⟩ hmin)
    (cadlagWindowInf_le Z (t := r) ⟨hur, le_rfl⟩)⟩

private theorem faceBoundary_ordered_pair (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hmin : DistinctIntervalMinima Z)
    (hafter : DropsAfterPositiveJump Z) (hbefore : DropsBeforePositiveJump Z)
    {u a b : unitInterval} (hu : 0 < Z u - Function.leftLim Z u) (hab : a < b)
    (ha : a ∈ faceBoundary Z u) (hb : b ∈ faceBoundary Z u) (hbcont : Function.leftLim Z b = Z b)
    (hcompat : ∀ q ∈ triangulatedChordRelation Z ℓ, NonCrossingPair (a, b) q) :
    (a, b) ∈ triangulatedChordRelation Z ℓ := by
  let v := jumpLabelPoint Z u 1
  let c := jumpLabelPoint Z u (ℓ u)
  have hu0 := pos_of_positive_jump Z hu
  have hfr : IsFirstReturn Z u v := isFirstReturn_jumpLabelPoint_one Z hZ1 hZpos hu
  have hc := jumpLabelPoint_mem_faceBoundary Z hZ1 hZpos hjump u (ℓ u)
  have hv : v ∈ faceBoundary Z u := jumpLabelPoint_mem_faceBoundary Z hZ1 hZpos hjump u 1
  have hfan {r : unitInterval} (hr : r ∈ faceBoundary Z u) :
      (c, r) ∈ triangulatedChordRelation Z ℓ :=
    Or.inr (mem_faceFanRelation_of_mem_faceBoundary Z ℓ hu hr)
  by_cases hca : c = a
  · simpa only [hca] using hfan hb
  by_cases hcb : c = b
  · exact (triangulatedChordRelation_symm Z ℓ).mp (by simpa only [hcb] using hfan ha)
  by_cases hret : IsFirstReturn Z a b
  · exact Or.inl (Or.inr (Or.inl hret))
  have hrec {r : unitInterval} (hr : r ∈ faceBoundary Z u) :
      ∀ x ∈ Icc u r, Z r ≤ Z x := fun x hx => by
    rw [hr.2.2]
    exact cadlagWindowInf_le Z (t := x) ⟨hx.1, hx.2⟩
  have hba := hrec hb a ⟨ha.1, hab.le⟩
  have hlt : Z b < Z a := by
    apply lt_of_le_of_ne hba
    intro he
    have hua : u < a := by
      apply lt_of_le_of_ne ha.1
      intro h
      have hε : 0 < (b : ℝ) - u := sub_pos.mpr (h.trans_lt hab)
      have hε1 : (b : ℝ) - u ≤ 1 - (u : ℝ) := sub_le_sub_right b.property.2 _
      have hd := hafter u hu0 (hfr.1.trans_le le_top) hu _ hε hε1
      rw [show (u : ℝ) + ((b : ℝ) - u) = b by ring] at hd
      rw [← hb.2.2, he, h] at hd
      exact (lt_irrefl _) hd
    have hacont := leftLim_eq_of_running_min Z hjump hbefore hua (hab.trans_le le_top)
      (fun r hr => (hjump a).trans (hrec ha r ⟨hr.1.le, hr.2.le⟩))
    apply hret
    apply (isFirstReturn_iff Z hjump).mpr
    refine ⟨hab, he.trans hacont.symm, ?_⟩
    intro r hr
    rw [hacont, ← he]
    apply lt_of_le_of_ne (hrec hb r ⟨hua.le.trans hr.1.le, hr.2.le⟩)
    intro hre
    have haeq : Z a = cadlagWindowInf Z u b := he.symm.trans hb.2.2
    have hreq : Z r = cadlagWindowInf Z u b := hre.symm.trans hb.2.2
    exact hr.1.ne (hmin u b (hua.trans hab) ⟨hua, hab⟩ haeq
      ⟨hua.trans hr.1, hr.2⟩ hreq)
  obtain ⟨q, hbq, hqa⟩ := exists_between hlt
  let x := firstPassage Z u q
  have hne : {r : unitInterval | u ≤ r ∧ Z r ≤ q}.Nonempty :=
    ⟨b, ha.1.trans hab.le, hbq.le⟩
  have hqx : Z x = q := firstPassage_eq Z u q
    (hqa.le.trans (hrec ha u ⟨le_rfl, ha.1⟩)) hne hjump
  have hax : a < x := lt_of_not_ge fun hx =>
    hqa.not_ge (hqx ▸ hrec ha x ⟨le_firstPassage Z u q, hx⟩)
  have hnear := ((isCadlag Z).tendsto_nhdsLT_leftLim b).eventually
    (Iio_mem_nhds (hbcont.symm ▸ hbq))
  let _ := nhdsLT_neBot_of_exists_lt ⟨a, hab⟩
  have htime : ∀ᶠ r in 𝓝[<] b, r ∈ Ioo a b := Ioo_mem_nhdsLT hab
  obtain ⟨r, hr, hZr⟩ := (htime.and hnear).exists
  have hxb : x < b := (firstPassage_le_of_mem (ha.1.trans hr.1.le) hZr.le).trans_lt hr.2
  have hx : x ∈ faceBoundary Z u := by
    apply mem_faceBoundary_of_record Z (le_firstPassage Z u q) (hxb.le.trans hb.2.1)
    intro w hw
    rw [hqx]
    obtain h | h := hw.2.eq_or_lt
    · rw [h, hqx]
    · exact (lt_of_lt_firstPassage hw.1 h).le
  obtain hcu | huc := lt_or_gt_of_ne hca
  · exact (BrownianAux.not_nonCrossingPair_of_alternating hcu hax hxb
      (unit_span_lt_one (Or.inl (hu0.trans_le hc.1)))
      (NonCrossingPair.symm (hcompat (c, x) (hfan hx)))).elim
  obtain hcc | hcc := lt_or_gt_of_ne hcb
  · by_cases hua : u < a
    · have hn := (nonCrossingPair_swap_right_aux (a, b) (c, u)).mpr
        (hcompat (c, u) (hfan (left_mem_faceBoundary Z u)))
      exact (BrownianAux.not_nonCrossingPair_of_alternating hua huc hcc
        (unit_span_lt_one (Or.inl hu0)) (NonCrossingPair.symm hn)).elim
    · have hua' := le_antisymm ha.1 (le_of_not_gt hua)
      have hbv : b < v := lt_of_le_of_ne hb.2.1 (fun h => hret (hua' ▸ h.symm ▸ hfr))
      exact (BrownianAux.not_nonCrossingPair_of_alternating huc hcc hbv
        (unit_span_lt_one (Or.inl (hu0.trans_le ha.1))) (hcompat (c, v) (hfan hv))).elim
  · have hn := (nonCrossingPair_swap_right_aux (a, b) (c, x)).mpr (hcompat (c, x) (hfan hx))
    exact (BrownianAux.not_nonCrossingPair_of_alternating hax hxb hcc
      (unit_span_lt_one (Or.inl (hu0.trans_le ha.1))) hn).elim

/-- Maximality part of [KortchemskiMarzouk2015], Proposition
`prop:triangulation_stable_canonique`: every chord compatible with all decorated raw chords is
contained in the compact decorated coding. This is the chord-adjoining shape consumed by
`tendsto_codedCompactsOfRelation_of_maximal`. The pair `p` ranges over all ordered pairs,
including diagonal pairs, which are already trivially coded by the full diagonal in
`cadlagChordRelation`. -/
theorem triangulatedCompacts_maximal (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hmin : DistinctIntervalMinima Z)
    (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z) (ℓ : unitInterval → unitInterval) :
    ∀ p : unitInterval × unitInterval,
      (∀ q ∈ triangulatedChordRelation Z ℓ, NonCrossingPair p q) →
        chord p.1 p.2 ⊆ (triangulatedCompacts Z ℓ : Set ClosedDisk) := by
  have hcoe :=
    coe_triangulatedCompacts Z hZ0 hZ1 hZpos hjump hmin hafter hbefore hlocal ℓ
  have hmem {a b : unitInterval} (h : (a, b) ∈ triangulatedChordRelation Z ℓ) :
      chord a b ⊆ (triangulatedCompacts Z ℓ : Set ClosedDisk) := by
    rw [hcoe]
    intro z hz
    apply Or.inr
    exact mem_iUnion.2 ⟨(a, b), mem_iUnion.2 ⟨h, hz⟩⟩
  have hordered {a b : unitInterval} (hab : a < b)
      (hcompat : ∀ q ∈ triangulatedChordRelation Z ℓ, NonCrossingPair (a, b) q) :
      chord a b ⊆ (triangulatedCompacts Z ℓ : Set ClosedDisk) := by
    have hfirst x y (h : IsFirstReturn Z x y) :=
      hcompat (x, y) (Or.inl (Or.inr (Or.inl h)))
    obtain ⟨hbcont, hlow⟩ := compatible_right_level Z hZ1 hZpos hjump hbefore hab hfirst
    by_cases ha : a = 0
    · subst a
      have hb : b = 1 := by
        by_contra h
        have hZb := hZpos b hab (lt_top_iff_ne_top.mpr h)
        have hZb0 : Z b ≤ 0 := by
          simpa only [hZ0] using hlow 0 ⟨le_rfl, hab.le⟩
        exact hZb.not_ge hZb0
      subst b
      rw [show chord 0 1 = chord 0 0 by simp [chord, ← boundaryPoint_zero_eq_one]]
      exact hmem (Or.inl (Or.inl rfl))
    have ha0 : 0 < a := bot_lt_iff_ne_bot.mpr ha
    obtain h | ⟨u, hu, hua, hum, hwinA, hwinB⟩ :=
      compatible_return_or_records Z hZ0 hZpos hjump hbefore hlocal ha0 hab hbcont
        (value_nonneg Z hZ1 hZpos b) hlow hfirst
    · exact hmem (Or.inl (Or.inr (Or.inl h)))
    · have hfr := isFirstReturn_jumpLabelPoint_one Z hZ1 hZpos hu
      have hbv := le_return_of_stays_above Z hjump hbefore hlocal hu hfr
        (fun r hr => hum.trans (hwinB r hr))
      exact hmem (faceBoundary_ordered_pair Z ℓ hZ1 hZpos hjump hmin hafter hbefore hu hab
        (mem_faceBoundary_of_record Z hua (hab.le.trans hbv) hwinA)
        (mem_faceBoundary_of_record Z (hua.trans hab.le) hbv hwinB) hbcont hcompat)
  rintro ⟨a, b⟩ hcompat
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact hordered hab hcompat
  · exact hmem (Or.inl (Or.inl rfl))
  · rw [show chord a b = chord b a by unfold chord; rw [segment_symm]]
    exact hordered hab (fun q hq => (nonCrossingPair_swap_left_aux (a, b) q).mpr (hcompat q hq))

end

end BGW.Laminations
