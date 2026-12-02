/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTreeAux15

/-!
# Transport of planted dual labels under negation

The extra label is the exterior root side. Negation sends the native clockwise face orbits
and every incidence dart to the counterclockwise face data used by the ordered dual.
-/

@[expose] public section

namespace BGW.Combinatorics.Dissection.Internal

variable {n : ℕ}

/-- Change the signs of both labels of a dart. -/
def flipDart (d : Dart n) : Dart n := (-d.1,-d.2)

/-- Dart label negation is an involution. -/
@[simp] theorem flipDart_flipDart (d : Dart n) : flipDart (flipDart d) = d := by
  cases d
  simp [flipDart]

/-- Clockwise face data and its transport to the counterclockwise polygon. -/
structure ClockwiseFaceModel (D : PolygonDissection n) where
  /-- The native diagonal finset before transport by dart negation. -/
  diagonals : Finset (Sym2 (Fin (n+1)))
  /-- The native valid darts, transported to `darts D` by `flipDart`. -/
  validDarts : Finset (Dart n)
  /-- The native bounded face orbit attached to each dart. -/
  face : Dart n → Finset (Dart n)
  /-- The native clockwise successor on darts. -/
  next : Dart n → Dart n
  mem_valid : ∀ d, d ∈ validDarts ↔ flipDart d ∈ darts D
  map_face : ∀ d ∈ validDarts, (faceOf D (flipDart d)).image flipDart = face d
  map_diagonal : ∀ d : Dart n, s(d.1,d.2) ∈ diagonals ↔
    s((flipDart d).1,(flipDart d).2) ∈ D.diagonals
  map_iterate : ∀ d ∈ validDarts, ∀ k : ℕ, (nextDart D)^[k] (flipDart d) =
    flipDart (next^[k] d)

variable {D : PolygonDissection n} (M : ClockwiseFaceModel D)

/-- The native face labels. -/
noncomputable def clockwiseFaces : Finset (Finset (Dart n)) := by
  classical
  exact M.validDarts.image M.face

/-- The native planted dual's labels, including the previously removed root side. -/
abbrev ClockwiseLabel := (clockwiseFaces M) ⊕ Fin (n+1)

/-- The face-or-side labels with one distinguished additional exterior side. -/
abbrev AllFaceSideLabels (D : PolygonDissection n) := Unit ⊕ FaceSideLabel D

private theorem flipDart_inj (n : ℕ) : Function.Injective (flipDart : Dart n → Dart n) :=
  (show Function.Involutive (flipDart : Dart n → Dart n) from flipDart_flipDart).injective

/-- Membership is transported by applying the involution to a dart. -/
theorem mem_image_flipDart {s : Finset (Dart n)} {a : Dart n} :
    flipDart a ∈ s.image flipDart ↔ a ∈ s := by
  constructor
  · intro h
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp h
    rwa [flipDart_inj n he] at hb
  · exact Finset.mem_image_of_mem _

private theorem faceImage_mem (F : faces D) : F.1.image flipDart ∈ clockwiseFaces M := by
  obtain ⟨d,hd,hF⟩ : ∃ d ∈ darts D, faceOf D d = F.1 := mem_faces.mp F.2
  have hdn : flipDart d ∈ M.validDarts := (M.mem_valid _).mpr (by simpa using hd)
  rw [← hF]
  exact Finset.mem_image.mpr ⟨flipDart d,hdn,by simpa using (M.map_face _ hdn).symm⟩

/-- Negation bijects the counterclockwise and clockwise face labels. -/
@[no_expose] noncomputable def clockwiseFaceEquiv : faces D ≃ clockwiseFaces M := by
  refine Equiv.ofBijective (fun F => ⟨F.1.image flipDart,faceImage_mem M F⟩) ⟨?_,?_⟩
  · intro F G he
    apply Subtype.ext
    exact (Finset.image_inj (flipDart_inj n)).mp (congrArg Subtype.val he)
  · intro G
    obtain ⟨d,hd,hG⟩ := Finset.mem_image.mp G.2
    let F : faces D := ⟨faceOf D (flipDart d), mem_faces.mpr
      ⟨flipDart d,(M.mem_valid d).mp hd,rfl⟩⟩
    exact ⟨F, Subtype.ext ((M.map_face d hd).trans hG)⟩

/-- The native face corresponding to a face consists of its negated darts. -/
theorem clockwiseFaceEquiv_val (F : faces D) : (clockwiseFaceEquiv M F).1 = F.1.image flipDart := by
  rfl

private def clockwiseSide (x : Unit ⊕ {i : Fin (n+1) // i ≠ 0}) : Fin (n+1) :=
  match x with
  | Sum.inl _ => 0
  | Sum.inr i => -i.1

private noncomputable def clockwiseSideEquiv :
    (Unit ⊕ {i : Fin (n+1) // i ≠ 0}) ≃ Fin (n+1) := by
  refine Equiv.ofBijective clockwiseSide ⟨?_,?_⟩
  · rintro (⟨⟩ | i) (⟨⟩ | j) h
    · rfl
    · change 0 = -j.1 at h
      exact (j.2 (neg_eq_zero.mp h.symm)).elim
    · change -i.1 = 0 at h
      exact (i.2 (neg_eq_zero.mp h)).elim
    · exact congrArg Sum.inr (Subtype.ext (neg_injective h))
  · intro i
    by_cases hi : i = 0
    · exact ⟨Sum.inl (),hi.symm⟩
    · exact ⟨Sum.inr ⟨-i,fun h => hi (neg_eq_zero.mp h)⟩, by simp [clockwiseSide]⟩

/-- Pair each face with its negation and each exterior side with its negated index. -/
@[no_expose] noncomputable def clockwiseLabelEquiv : AllFaceSideLabels D ≃ ClockwiseLabel M :=
  (Equiv.sumAssoc Unit (faces D) _).symm.trans
    ((Equiv.sumCongr (Equiv.sumComm Unit (faces D)) (Equiv.refl _)).trans
      ((Equiv.sumAssoc (faces D) Unit _).trans
        (Equiv.sumCongr (clockwiseFaceEquiv M) clockwiseSideEquiv)))

/-- The extra root-side label is the native side with initial vertex zero. -/
@[simp] theorem clockwiseLabelEquiv_root :
    clockwiseLabelEquiv M (Sum.inl ()) = Sum.inr 0 := by rfl

/-- Face labels transport by negating every dart of the face. -/
@[simp] theorem clockwiseLabelEquiv_face (F : faces D) :
    clockwiseLabelEquiv M (Sum.inr (Sum.inl F)) = Sum.inl (clockwiseFaceEquiv M F) := by rfl

/-- The retained exterior sides have their initial vertices negated. -/
@[simp] theorem clockwiseLabelEquiv_side (i : {i : Fin (n+1) // i ≠ 0}) :
    clockwiseLabelEquiv M (Sum.inr (Sum.inr i)) = Sum.inr (-i.1) := by rfl

/-- A native dart meets an internal face across a diagonal, or its clockwise exterior side. -/
def clockwiseConnects (d : Dart n) (x : ClockwiseLabel M) : Prop :=
  match x with
  | Sum.inl G => s(d.1,d.2) ∈ M.diagonals ∧ (d.2,d.1) ∈ G.1
  | Sum.inr i => d = (i,i-1)

/-- Connection to any label of the planted tree in counterclockwise coordinates. -/
def plantedConnects (d : Dart n) (x : AllFaceSideLabels D) : Prop :=
  match x with
  | Sum.inl _ => d = rootDart n
  | Sum.inr y => dualConnects D d y

/-- Negating a dart transports every incidence relation of the planted dual. -/
theorem clockwiseConnects_iff (d : Dart n) (x : AllFaceSideLabels D) :
    clockwiseConnects M (flipDart d) (clockwiseLabelEquiv M x) ↔ plantedConnects d x := by
  have he : ∀ a b : Dart n, flipDart a = flipDart b ↔ a = b := fun _ _ => (flipDart_inj n).eq_iff
  rcases x with ⟨⟩ | (F | i)
  · rw [clockwiseLabelEquiv_root, clockwiseConnects, plantedConnects]
    have h : flipDart (rootDart n) = (0,0-1) := by simp [flipDart,rootDart]
    rw [← h, he]
  · rw [clockwiseLabelEquiv_face, clockwiseConnects, plantedConnects, dualConnects,
      clockwiseFaceEquiv_val, M.map_diagonal, flipDart_flipDart]
    refine and_congr_right fun _ => ?_
    change flipDart d.swap ∈ F.1.image flipDart ↔ d.swap ∈ F.1
    exact mem_image_flipDart
  · rw [clockwiseLabelEquiv_side, clockwiseConnects, plantedConnects, dualConnects]
    have h : flipDart (i.1,i.1+1) = (-i.1,-i.1-1) := by
      simp [flipDart, sub_eq_add_neg, add_comm]
    rw [← h, he]

/-- Untyped adjacency of the native planted dual. -/
def clockwiseAdj (x y : ClockwiseLabel M) : Prop :=
  match x, y with
  | Sum.inl F, _ => ∃ d ∈ F.1, clockwiseConnects M d y
  | Sum.inr _, Sum.inl G => ∃ d ∈ G.1, clockwiseConnects M d x
  | Sum.inr _, Sum.inr _ => False

/-- Inserting the additional side label adds one edge to the root face. -/
def plantedLabelAdj (x y : AllFaceSideLabels D) : Prop :=
  match x, y with
  | Sum.inl _, Sum.inl _ => False
  | Sum.inl _, Sum.inr g => g = faceRoot D
  | Sum.inr f, Sum.inl _ => f = faceRoot D
  | Sum.inr f, Sum.inr g => faceSideAdj D f g

private theorem clockwiseAdj_face (F : faces D) (x : AllFaceSideLabels D) :
    clockwiseAdj M (Sum.inl (clockwiseFaceEquiv M F)) (clockwiseLabelEquiv M x) ↔
      ∃ d ∈ F.1, plantedConnects d x := by
  rw [clockwiseAdj, clockwiseFaceEquiv_val]
  constructor
  · rintro ⟨a,ha,hx⟩
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨d,hd,(clockwiseConnects_iff M d x).mp hx⟩
  · rintro ⟨d,hd,hx⟩
    exact ⟨flipDart d,Finset.mem_image_of_mem _ hd,(clockwiseConnects_iff M d x).mpr hx⟩

private theorem mem_rootDart_iff (F : faces D) :
    rootDart n ∈ F.1 ↔ Sum.inl F = faceRoot D := by
  constructor
  · intro h
    have hF := eq_faceOf_of_mem_faces F.2 h
    exact congrArg Sum.inl (Subtype.ext hF.symm)
  · intro h
    obtain rfl : F = ⟨rootFace D,rootFace_mem_faces⟩ := Sum.inl.inj h
    exact mem_faceOf_self (rootDart_mem_darts D)

/-- Transport adjacency on the face-and-side labels under negation. -/
theorem clockwiseAdj_iff (x y : AllFaceSideLabels D) :
    clockwiseAdj M (clockwiseLabelEquiv M x) (clockwiseLabelEquiv M y) ↔ plantedLabelAdj x y := by
  rcases x with ⟨⟩ | (F | i) <;> rcases y with ⟨⟩ | (G | j)
  · rw [clockwiseLabelEquiv_root]; rfl
  · rw [clockwiseLabelEquiv_root, clockwiseLabelEquiv_face]
    change clockwiseAdj M (Sum.inl (clockwiseFaceEquiv M G))
      (clockwiseLabelEquiv M (Sum.inl ())) ↔ Sum.inl G = faceRoot D
    rw [clockwiseAdj_face]
    simpa [plantedConnects, plantedLabelAdj] using mem_rootDart_iff (D := D) G
  · rw [clockwiseLabelEquiv_root, clockwiseLabelEquiv_side]
    simp [clockwiseAdj, plantedLabelAdj, faceRoot]
  · rw [clockwiseLabelEquiv_face, clockwiseAdj_face]
    simpa [plantedConnects, plantedLabelAdj] using mem_rootDart_iff (D := D) F
  · rw [clockwiseLabelEquiv_face, clockwiseAdj_face]
    rfl
  · rw [clockwiseLabelEquiv_face, clockwiseAdj_face]
    rfl
  · rw [clockwiseLabelEquiv_root, clockwiseLabelEquiv_side]
    simp [clockwiseAdj, plantedLabelAdj, faceRoot]
  · rw [clockwiseLabelEquiv_side, clockwiseLabelEquiv_face]
    change clockwiseAdj M (Sum.inl (clockwiseFaceEquiv M G))
      (clockwiseLabelEquiv M (Sum.inr (Sum.inr i))) ↔ _
    rw [clockwiseAdj_face]
    rfl
  · rw [clockwiseLabelEquiv_side, clockwiseLabelEquiv_side]
    rfl

/-- Native cycle order uses a single period from the given pivot. -/
def clockwiseBefore (F : clockwiseFaces M) (a b c : Dart n) : Prop :=
  ∃ r s : ℕ, 0 < r ∧ r < s ∧ s < F.1.card ∧ M.next^[r] a = b ∧ M.next^[s] a = c

/-- The native successor has the same positive order after relabelling. -/
theorem clockwiseBefore_iff (F : faces D) {a : Dart n} (ha : a ∈ F.1) (b c : Dart n) :
    clockwiseBefore M (clockwiseFaceEquiv M F) (flipDart a) (flipDart b) (flipDart c) ↔
      faceBefore D F a b c := by
  have hd : flipDart a ∈ M.validDarts := (M.mem_valid _).mpr (by
    simpa using mem_darts_of_mem_faces F.2 ha)
  have hiter (k : ℕ) : (nextDart D)^[k] a = flipDart (M.next^[k] (flipDart a)) := by
    simpa using M.map_iterate (flipDart a) hd k
  rw [clockwiseBefore, clockwiseFaceEquiv_val, Finset.card_image_of_injective _ (flipDart_inj n)]
  change _ ↔ a ∈ F.1 ∧ _
  simp only [ha,true_and]
  refine exists_congr fun r => exists_congr fun s => ?_
  rw [hiter, hiter]
  constructor
  · rintro ⟨hr,hrs,hs,hb,hc⟩
    exact ⟨hr,hrs,hs,by simp [hb],by simp [hc]⟩
  · rintro ⟨hr,hrs,hs,hb,hc⟩
    refine ⟨hr,hrs,hs,?_,?_⟩
    · simpa using congrArg flipDart hb
    · simpa using congrArg flipDart hc

/-- The native clockwise order test lists child darts in reverse successor order. -/
def clockwiseChildPair (F : clockwiseFaces M) (a : Dart n)
    (x y : ClockwiseLabel M) : Prop :=
  ∃ b ∈ F.1, ∃ c ∈ F.1, clockwiseConnects M b x ∧ clockwiseConnects M c y ∧
    clockwiseBefore M F a c b

/-- The clockwise test for a child pair is the counterclockwise test in the opposite order. -/
theorem clockwiseChildPair_iff (F : faces D) {a : Dart n} (ha : a ∈ F.1)
    (x y : FaceSideLabel D) :
    clockwiseChildPair M (clockwiseFaceEquiv M F) (flipDart a)
      (clockwiseLabelEquiv M (Sum.inr x)) (clockwiseLabelEquiv M (Sum.inr y)) ↔
    ∃ b ∈ incidentDarts D F y, ∃ c ∈ incidentDarts D F x, faceBefore D F a b c := by
  classical
  rw [clockwiseChildPair]
  simp only [clockwiseFaceEquiv_val, incidentDarts, Finset.mem_filter]
  constructor
  · rintro ⟨b,hb,c,hc,hx,hy,hbc⟩
    obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c',hc',rfl⟩ := Finset.mem_image.mp hc
    exact ⟨c', ⟨hc',(clockwiseConnects_iff M c' (Sum.inr y)).mp hy⟩,
      b', ⟨hb',(clockwiseConnects_iff M b' (Sum.inr x)).mp hx⟩,
      (clockwiseBefore_iff M F ha c' b').mp hbc⟩
  · rintro ⟨c,⟨hc,hy⟩,b,⟨hb,hx⟩,hbc⟩
    exact ⟨flipDart b,Finset.mem_image_of_mem _ hb,
      flipDart c,Finset.mem_image_of_mem _ hc,
      (clockwiseConnects_iff M b (Sum.inr x)).mpr hx,
      (clockwiseConnects_iff M c (Sum.inr y)).mpr hy,
      (clockwiseBefore_iff M F ha c b).mpr hbc⟩

end BGW.Combinatorics.Dissection.Internal
