/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTreeAux2

/-!
# Face cycles of edge intervals

The backward dart followed by the forward darts of the maximal children is the boundary cycle of
an interval's face. This module develops the successor and orbit certificates in ambient polygon
coordinates.
-/

@[expose] public section

namespace BGW.Combinatorics.Dissection.Internal

/-- The dart cycle attached to a nonunit edge interval. -/
noncomputable def cycle {n : ℕ} {D : PolygonDissection n} (P : Span D) : List (Dart n) :=
  back P :: (kids P).map fwd

private theorem length_cycle {n : ℕ} {D : PolygonDissection n} (P : Span D) :
    (cycle P).length = (kids P).length+1 := by
  simp [cycle]

private theorem val_sub_eq_ite3 {n : ℕ} (a b : Fin (n+1)) :
    (a-b).val = if b ≤ a then a.val-b.val else n+1+a.val-b.val := by
  split_ifs with h
  · exact Fin.sub_val_of_le h
  · rw [Fin.val_sub,Nat.mod_eq_of_lt] <;> omega

private theorem cut_sub {n : ℕ} (x t : Fin (n+1)) :
    cutVertex x-cutVertex t = x-t := by
  simp only [cutVertex]
  abel

private theorem cut_pred {n : ℕ} (w : Fin (n+1)) : cutVertex (w-1) = w := by
  simp only [cutVertex]
  exact sub_add_cancel w 1

private theorem cut_inj {n : ℕ} {x y : Fin (n+1)} (h : cutVertex x = cutVertex y) :
    x = y := by
  exact add_right_cancel (by simpa only [cutVertex] using h)

private theorem strict_container_forbidden {n : ℕ} {D : PolygonDissection n}
    {P Q T : Span D} (hQ : Q ∈ kids P) (hQT : inside Q T) (hTP : inside T P)
    (hQlt : lo T < lo Q ∨ hi Q < hi T) (hPlt : lo P < lo T ∨ hi T < hi P) :
    False := by
  rcases (mem_kids.mp hQ).2.2 T hTP hQT with h | h
  · subst T
    rcases hQlt with hl | hr
    · exact (lt_irrefl _ hl).elim
    · exact (lt_irrefl _ hr).elim
  · subst T
    rcases hPlt with hl | hr
    · exact (lt_irrefl _ hl).elim
    · exact (lt_irrefl _ hr).elim

private theorem nextVertex_cut {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n)
    (x y z : Fin (n+1)) (hd : (cutVertex x,cutVertex y) ∈ darts D)
    (hzy : IsEdge D s(cutVertex y,cutVertex z)) (hzx : z ≠ x)
    (hscore : ∀ t : Fin (n+1), cutVertex t ≠ cutVertex x →
      IsEdge D s(cutVertex y,cutVertex t) → (x-z).val ≤ (x-t).val) :
    nextVertex D (cutVertex y) (cutVertex x) = cutVertex z := by
  apply (eq_nextVertex_of_le D (fun h => hzx (cut_inj h)) hzy ?_).symm
  have hw : cutVertex (nextVertex D (cutVertex y) (cutVertex x)-1) =
      nextVertex D (cutVertex y) (cutVertex x) := cut_pred _
  rw [←hw,cut_sub,cut_sub]
  exact hscore _ (by
    rw [cut_pred]
    exact nextVertex_ne hn D hd) (by
    rw [cut_pred]
    exact isEdge_nextVertex hn D hd)

private theorem forward_score {n : ℕ} {D : PolygonDissection n}
    (x y z : Fin (n+1)) (hxy : x < y) (hyz : y < z)
    (hleft : ∀ t : Fin (n+1), t < x →
      IsEdge D s(cutVertex y,cutVertex t) → False)
    (hright : ∀ t : Fin (n+1), z < t →
      IsEdge D s(cutVertex y,cutVertex t) → False)
    (t : Fin (n+1)) (htxne : t ≠ x) (he : IsEdge D s(cutVertex y,cutVertex t)) :
    (x-z).val ≤ (x-t).val := by
  by_cases hxt : t < x
  · exact (hleft t hxt he).elim
  · by_cases hzt : z < t
    · exact (hright t hzt he).elim
    · have hxy' := Fin.lt_def.mp hxy
      have hyz' := Fin.lt_def.mp hyz
      have hnzx : ¬z ≤ x := not_le_of_gt (hxy.trans hyz)
      by_cases htx : t ≤ x
      · have hge := Fin.le_def.mp (le_of_not_gt hxt)
        have hle := Fin.le_def.mp htx
        have hneval : t.val ≠ x.val := fun h => htxne (Fin.ext h)
        omega
      · simp only [val_sub_eq_ite3,htx,ite_false,hnzx]
        have htz := Fin.le_def.mp (le_of_not_gt hzt)
        omega

private theorem initial_score {n : ℕ} {D : PolygonDissection n}
    (l z r : Fin (n+1)) (hzr : z < r)
    (hforbid : ∀ t : Fin (n+1), z < t → t < r →
      IsEdge D s(cutVertex l,cutVertex t) → False)
    (t : Fin (n+1)) (htxne : t ≠ r) (he : IsEdge D s(cutVertex l,cutVertex t)) :
    (r-z).val ≤ (r-t).val := by
  by_cases hzt : z < t
  · by_cases htr : t ≤ r
    · exact (hforbid t hzt (lt_of_le_of_ne htr htxne) he).elim
    · have hzri : z ≤ r := le_of_lt hzr
      simp only [val_sub_eq_ite3,hzri,ite_true,htr,ite_false]
      omega
  · by_cases htr : t ≤ r
    · have hzri : z ≤ r := le_of_lt hzr
      rw [Fin.sub_val_of_le hzri,Fin.sub_val_of_le htr]
      have htz := Fin.le_def.mp (le_of_not_gt hzt)
      omega
    · have hzri : z ≤ r := le_of_lt hzr
      simp only [val_sub_eq_ite3,hzri,ite_true,htr,ite_false]
      omega

private theorem wrap_score {n : ℕ} {D : PolygonDissection n}
    (l x r : Fin (n+1)) (hlx : l < x) (hxr : x < r)
    (hforbid : ∀ t : Fin (n+1), l < t → t < x →
      IsEdge D s(cutVertex r,cutVertex t) → False)
    (t : Fin (n+1)) (htxne : t ≠ x) (he : IsEdge D s(cutVertex r,cutVertex t)) :
    (x-l).val ≤ (x-t).val := by
  by_cases hlt : l < t
  · by_cases htx : t < x
    · exact (hforbid t hlt htx he).elim
    · have hlx' := Fin.lt_def.mp hlx
      have hxr' := Fin.lt_def.mp hxr
      have hlxi : l ≤ x := le_of_lt hlx
      have htne : t ≠ x := htxne
      by_cases hle : t ≤ x
      · have hge := Fin.le_def.mp (le_of_not_gt htx)
        have hle' := Fin.le_def.mp hle
        have hneval : t.val ≠ x.val := fun h => htne (Fin.ext h)
        omega
      · simp only [val_sub_eq_ite3,hlxi,ite_true,hle,ite_false]
        omega
  · have hlx' := Fin.lt_def.mp hlx
    have hxr' := Fin.lt_def.mp hxr
    have hlxi : l ≤ x := le_of_lt hlx
    have htli : t ≤ l := le_of_not_gt hlt
    have htlex : t ≤ x := htli.trans (le_of_lt hlx)
    simp only [val_sub_eq_ite3,hlxi,htlex,ite_true]
    have htli' := Fin.le_def.mp htli
    omega

private theorem contained_left_forbidden {n : ℕ} {D : PolygonDissection n}
    {P Q : Span D} (hQ : Q ∈ kids P) {x y t : Fin (n+1)}
    (hlo : lo Q = x) (hhi : hi Q = y) (hxy : x < y)
    (ht : t < x) (hlP : lo P ≤ t)
    (hPstrict : lo P < t ∨ y < hi P)
    (he : IsEdge D s(cutVertex y,cutVertex t)) : False := by
  let T : Span D := ⟨(t,y),lt_of_lt_of_le ht (le_of_lt hxy),by
    simpa only [Sym2.eq_swap] using he⟩
  apply strict_container_forbidden (P := P) (Q := Q) (T := T) hQ
  · exact ⟨show lo T ≤ lo Q from by
      change t ≤ lo Q
      rw [hlo]
      exact le_of_lt ht,
    show hi Q ≤ hi T from by
      change hi Q ≤ y
      rw [hhi]⟩
  · change lo P ≤ t ∧ y ≤ hi P
    exact ⟨hlP,by simpa only [hhi] using (mem_kids.mp hQ).2.1.2⟩
  · apply Or.inl
    change t < lo Q
    rw [hlo]
    exact ht
  · rcases hPstrict with hl | hy
    · exact Or.inl (by change lo P < t; exact hl)
    · exact Or.inr (by change y < hi P; exact hy)

private theorem crossing_left_forbidden {n : ℕ} {D : PolygonDissection n}
    {P : Span D} {x y t : Fin (n+1)} (hl : lo P ≤ x) (hxy : x < y)
    (htl : t < lo P) (hy : y < hi P)
    (he : IsEdge D s(cutVertex y,cutVertex t)) : False := by
  have hly : lo P < y := hl.trans_lt hxy
  exact no_interleave_v (D := D) htl hly hy
    (show IsEdge D s(cutVertex t,cutVertex y) from by
      simpa only [Sym2.eq_swap] using he) P.2.2

private theorem contained_right_forbidden {n : ℕ} {D : PolygonDissection n}
    {P R : Span D} (hR : R ∈ kids P) {y z t : Fin (n+1)}
    (hlo : lo R = y) (hhi : hi R = z) (hyz : y < z)
    (hzt : z < t) (htr : t ≤ hi P) (hPstrict : lo P < y ∨ t < hi P)
    (he : IsEdge D s(cutVertex y,cutVertex t)) : False := by
  let T : Span D := ⟨(y,t),hyz.trans hzt,he⟩
  apply strict_container_forbidden (P := P) (Q := R) (T := T) hR
  · change y ≤ lo R ∧ hi R ≤ t
    exact ⟨ge_of_eq hlo,hhi.le.trans (le_of_lt hzt)⟩
  · change lo P ≤ y ∧ t ≤ hi P
    exact ⟨by simpa only [hlo] using (mem_kids.mp hR).2.1.1,htr⟩
  · apply Or.inr
    change hi R < t
    rw [hhi]
    exact hzt
  · rcases hPstrict with hl | ht
    · exact Or.inl (by change lo P < y; exact hl)
    · exact Or.inr (by change t < hi P; exact ht)

private theorem ne_top_of_mem_kids {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n)
    {P Q : Span D} (hQ : Q ∈ kids P) : Q ≠ top hn D := by
  intro heq
  have hlt := kid_width_lt hQ
  have hw : width (top hn D) = n := by simp [width,top,lo,hi]
  have hwP : width P ≤ n := by
    unfold width
    have h := (hi P).isLt
    omega
  rw [heq,hw] at hlt
  omega

/-- The maximal children of any non-top span have valid forward darts. -/
private theorem mem_darts_fwd_of_mem_kids {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n)
    {P Q : Span D} (hQ : Q ∈ kids P) : fwd Q ∈ darts D :=
  (fwd_mem_darts hn D Q).mpr (ne_top_of_mem_kids hn D hQ)

private theorem nextVertex_internal {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n)
    {P Q R : Span D} (hQ : Q ∈ kids P) (hR : R ∈ kids P)
    {x y z : Fin (n+1)} (hQx : lo Q = x) (hQy : hi Q = y)
    (hRy : lo R = y) (hRz : hi R = z) (hxy : x < y) (hyz : y < z)
    (hly : lo P < y) (hzr : z ≤ hi P) :
    nextVertex D (cutVertex y) (cutVertex x) = cutVertex z := by
  apply nextVertex_cut hn D x y z
  · simpa only [fwd,hQx,hQy] using mem_darts_fwd_of_mem_kids hn D hQ
  · have he := R.2.2
    change IsEdge D s(cutVertex (lo R),cutVertex (hi R)) at he
    rwa [hRy,hRz] at he
  · exact Ne.symm (ne_of_lt (hxy.trans hyz))
  · intro t htne he
    apply forward_score x y z hxy hyz
    · intro u hut heu
      by_cases hul : u < lo P
      · exact crossing_left_forbidden (show lo P ≤ x from
          by rw [←hQx]; exact (mem_kids.mp hQ).2.1.1) hxy hul (hyz.trans_le hzr) heu
      · apply contained_left_forbidden hQ hQx hQy hxy hut
          (le_of_not_gt hul) (Or.inr (hyz.trans_le hzr)) heu
    · intro u hzu heu
      by_cases hur : u ≤ hi P
      · exact contained_right_forbidden hR hRy hRz hyz hzu hur (Or.inl hly) heu
      · exact no_interleave_v (D := D) hly (hyz.trans_le hzr) (lt_of_not_ge hur)
          P.2.2 heu
    · exact fun h => htne (congrArg cutVertex h)
    · exact he

private theorem nextVertex_initial {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n)
    {P Q : Span D} (hP : 1 < width P) (hQ : Q ∈ kids P) {z : Fin (n+1)}
    (hQl : lo Q = lo P) (hQz : hi Q = z) (hzr : z < hi P) :
    nextVertex D (cutVertex (lo P)) (cutVertex (hi P)) = cutVertex z := by
  apply nextVertex_cut hn D (hi P) (lo P) z
  · simpa only [back,fwd,Prod.swap_prod_mk] using (back_mem_darts hn D P).mpr hP
  · have he := Q.2.2
    change IsEdge D s(cutVertex (lo Q),cutVertex (hi Q)) at he
    rwa [hQl,hQz] at he
  · exact ne_of_lt hzr
  · intro t htne he
    have hlz : lo P < z := by rw [←hQl,←hQz]; exact Q.2.1
    refine initial_score (lo P) z (hi P) hzr ?_ t
      (fun h => htne (congrArg cutVertex h)) he
    intro u hzu hur heu
    apply contained_right_forbidden hQ hQl hQz hlz hzu hur.le
      (Or.inr hur) heu

private theorem nextVertex_final {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n)
    {P Q : Span D} (hQ : Q ∈ kids P) {x : Fin (n+1)}
    (hQx : lo Q = x) (hQr : hi Q = hi P) (hlx : lo P < x) :
    nextVertex D (cutVertex (hi P)) (cutVertex x) = cutVertex (lo P) := by
  apply nextVertex_cut hn D x (hi P) (lo P)
  · simpa only [fwd,hQx,hQr] using mem_darts_fwd_of_mem_kids hn D hQ
  · have he := P.2.2
    change IsEdge D s(cutVertex (lo P),cutVertex (hi P)) at he
    simpa only [Sym2.eq_swap] using he
  · exact ne_of_lt hlx
  · intro t htne he
    have hxr : x < hi P := by rw [←hQx,←hQr]; exact Q.2.1
    apply wrap_score (lo P) x (hi P) hlx hxr
    · intro u hlu hux heu
      apply contained_left_forbidden hQ hQx hQr hxr hux
        (le_of_lt hlu) (Or.inl hlu) heu
    · exact fun h => htne (congrArg cutVertex h)
    · exact he

private theorem kids_length_pos {n : ℕ} {D : PolygonDissection n} (P : Span D)
    (hP : 1 < width P) : 0 < (kids P).length := by
  obtain ⟨b,hb,h0,hlast,hstep⟩ := kids_chain P hP
  apply Nat.pos_of_ne_zero
  intro hlen
  have hbi : b 0 = b (Fin.last (kids P).length) := by
    congr 1
    apply Fin.ext
    simp [hlen]
  have : lo P = hi P := h0.symm.trans (hbi.trans hlast)
  exact (ne_of_lt P.2.1) this

private theorem kids_length_one_ne {n : ℕ} {D : PolygonDissection n} (P : Span D)
    (hP : 1 < width P) : (kids P).length ≠ 1 := by
  obtain ⟨b,hb,h0,hlast,hstep⟩ := kids_chain P hP
  intro hlen
  have hpos := kids_length_pos P hP
  let j : Fin (kids P).length := ⟨0,hpos⟩
  have hj : j.succ = Fin.last (kids P).length := by
    apply Fin.ext
    simp [j,hlen]
  have hp := hstep j
  have hlo : lo ((kids P).get j) = lo P := by
    have := congrArg Prod.fst hp
    change lo ((kids P).get j) = b j.castSucc at this
    rw [show j.castSucc = 0 from Fin.ext (by simp [j]),h0] at this
    exact this
  have hhi : hi ((kids P).get j) = hi P := by
    have := congrArg Prod.snd hp
    change hi ((kids P).get j) = b j.succ at this
    rw [hj,hlast] at this
    exact this
  have hw : width ((kids P).get j) = width P := by
    unfold width
    rw [hlo,hhi]
  exact (ne_of_lt (kid_width_lt (List.get_mem _ _))) hw

private theorem cycle_get_zero {n : ℕ} {D : PolygonDissection n} (P : Span D) :
    (cycle P)[0]? = some (back P) := by
  simp [cycle]

private theorem cycle_get_child {n : ℕ} {D : PolygonDissection n} (P : Span D)
    (j : ℕ) (hj : j < (kids P).length) :
    (cycle P)[j+1]? = some (fwd ((kids P).get ⟨j,hj⟩)) := by
  have h := List.getElem?_map (f := fwd) (l := kids P) (i := j)
  have hk : (kids P)[j]? = some ((kids P).get ⟨j,hj⟩) :=
    List.getElem?_eq_some_iff.mpr ⟨hj,rfl⟩
  rw [hk,Option.map_some] at h
  simpa only [cycle,List.getElem?_cons_succ] using h

private theorem nextDart_initial {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n)
    {P Q : Span D} (hP : 1 < width P) (hQ : Q ∈ kids P) {z : Fin (n+1)}
    (hQl : lo Q = lo P) (hQz : hi Q = z) (hzr : z < hi P) :
    nextDart D (back P) = fwd Q := by
  apply Prod.ext
  · exact congrArg cutVertex hQl.symm
  · simp only [nextDart,back,fwd,Prod.swap_prod_mk]
    rw [hQz]
    exact nextVertex_initial hn D hP hQ hQl hQz hzr

private theorem nextDart_internal {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n)
    {P Q R : Span D} (hQ : Q ∈ kids P) (hR : R ∈ kids P)
    {x y z : Fin (n+1)} (hQx : lo Q = x) (hQy : hi Q = y)
    (hRy : lo R = y) (hRz : hi R = z) (hxy : x < y) (hyz : y < z)
    (hly : lo P < y) (hzr : z ≤ hi P) :
    nextDart D (fwd Q) = fwd R := by
  apply Prod.ext
  · exact congrArg cutVertex (hQy.trans hRy.symm)
  · simp only [nextDart,fwd]
    rw [hQx,hQy,hRz]
    exact nextVertex_internal hn D hQ hR hQx hQy hRy hRz hxy hyz hly hzr

private theorem nextDart_final {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n)
    {P Q : Span D} (hQ : Q ∈ kids P) {x : Fin (n+1)}
    (hQx : lo Q = x) (hQr : hi Q = hi P) (hlx : lo P < x) :
    nextDart D (fwd Q) = back P := by
  apply Prod.ext
  · exact congrArg cutVertex hQr
  · simp only [nextDart,fwd,back,Prod.swap_prod_mk]
    rw [hQx,hQr]
    exact nextVertex_final hn D hQ hQx hQr hlx

/-- Successor advances one position in an interval's dart cycle, modulo its length. -/
theorem cycle_next {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) (P : Span D)
    (hP : 1 < width P) (k : ℕ) (hk : k < (cycle P).length) :
    Option.map (nextDart D) (cycle P)[k]? =
      (cycle P)[(k+1) % (cycle P).length]? := by
  classical
  obtain ⟨b,hb,h0,hlast,hstep⟩ := kids_chain P hP
  have hpos := kids_length_pos P hP
  have htwo : 2 ≤ (kids P).length := by
    have hne := kids_length_one_ne P hP
    omega
  have hlen : (cycle P).length = (kids P).length+1 := length_cycle P
  have hlo (j : Fin (kids P).length) : lo ((kids P).get j) = b j.castSucc := by
    exact congrArg Prod.fst (hstep j)
  have hhi (j : Fin (kids P).length) : hi ((kids P).get j) = b j.succ := by
    exact congrArg Prod.snd (hstep j)
  cases k with
  | zero =>
      have hmod : (0+1) % (cycle P).length = 1 := by
        rw [hlen]
        exact Nat.mod_eq_of_lt (by omega)
      rw [cycle_get_zero,hmod,cycle_get_child P 0 hpos]
      simp only [Option.map_some]
      let j : Fin (kids P).length := ⟨0,hpos⟩
      congr 1
      apply nextDart_initial hn D hP (List.get_mem _ _)
      · rw [hlo]
        change b j.castSucc = lo P
        rw [show j.castSucc = 0 from Fin.ext (by simp [j]),h0]
      · exact hhi j
      · have hlt : j.succ < Fin.last (kids P).length := by
          apply Fin.lt_def.mpr
          simp only [Fin.val_succ,Fin.val_last,j]
          omega
        exact (hb hlt).trans_le (le_of_eq hlast)
  | succ k =>
      have hklt : k < (kids P).length := by rw [hlen] at hk; omega
      rw [cycle_get_child P k hklt]
      let j : Fin (kids P).length := ⟨k,hklt⟩
      by_cases hlastk : k+1 = (kids P).length
      · have hmod : (k+1+1) % (cycle P).length = 0 := by
          rw [hlen,hlastk,Nat.mod_self]
        rw [hmod,cycle_get_zero]
        simp only [Option.map_some]
        congr 1
        apply nextDart_final hn D (List.get_mem _ _) (hlo j)
        · rw [hhi]
          have hjlast : j.succ = Fin.last (kids P).length := by
            apply Fin.ext
            simp only [Fin.val_succ,Fin.val_last,j]
            omega
          rw [hjlast,hlast]
        · rw [←h0]
          apply hb
          apply Fin.lt_def.mpr
          simp only [Fin.val_zero,Fin.val_castSucc,j]
          omega
      · have hknext : k+1 < (kids P).length := by omega
        have hmod : (k+1+1) % (cycle P).length = k+1+1 := by
          rw [hlen]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod,show k+1+1 = (k+1)+1 from rfl,cycle_get_child P (k+1) hknext]
        simp only [Option.map_some]
        let l : Fin (kids P).length := ⟨k+1,hknext⟩
        have hlj : l.castSucc = j.succ := by
          apply Fin.ext
          simp [j,l]
        congr 1
        apply nextDart_internal hn D (List.get_mem _ _) (List.get_mem _ _)
          (hlo j) (hhi j) (hlj ▸ hlo l) (hhi l)
        · apply hb
          apply Fin.lt_def.mpr
          simp only [Fin.val_castSucc,Fin.val_succ,j]
          omega
        · apply hb
          apply Fin.lt_def.mpr
          simp only [Fin.val_succ,j,l]
          omega
        · rw [←h0]
          apply hb
          apply Fin.lt_def.mpr
          simp only [Fin.val_zero,Fin.val_succ,j]
          omega
        · rw [←hlast]
          apply hb.monotone
          apply Fin.le_def.mpr
          simp only [Fin.val_succ,Fin.val_last,l]
          omega

/-- The proper maximal subintervals of a nonunit span form at least two children. -/
theorem two_le_kids_length {n : ℕ} {D : PolygonDissection n} (P : Span D)
    (hP : 1 < width P) : 2 ≤ (kids P).length := by
  have hpos := kids_length_pos P hP
  have hne := kids_length_one_ne P hP
  omega

end BGW.Combinatorics.Dissection.Internal
