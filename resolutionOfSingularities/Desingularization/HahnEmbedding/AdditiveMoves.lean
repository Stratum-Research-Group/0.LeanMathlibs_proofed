import Desingularization.HahnEmbedding.GenericOverArithmetic

open Set

namespace Desingularization.AbsorbingWords.GenericFamilyEvaluation
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid (algebraicMatroid)

variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : MoveSystem k κ 𝒜 Y Ξ I N n) {i₀ : I} {j₀ : Fin N}

def IsAdditiveAlong (S : MoveSystem k κ 𝒜 Y Ξ I N n) (i₀ : I) (j₀ : Fin N) : Prop :=
  ∀ y (a a' a'' : Fin N → κ), AlgebraicIndependent (S.L (S.xi y)) (Sum.elim a a') →
    S.IsLegal y a'' → a'' j₀ = a j₀ + a' j₀ →
    S.mv (i₀, true) a' (S.mv (i₀, true) a y) = S.mv (i₀, true) a'' y

theorem isRkFinite_defField_union (y : Y) {X : Set κ} (hX : (algebraicMatroid k κ).IsRkFinite X) :
    (algebraicMatroid k κ).IsRkFinite ((S.L (S.xi y) : Set κ) ∪ X) := (S.L_fin _).union hX

theorem index_move_false_of_movePreservesIndex (hT : S.MovePreservesIndex i₀) {y : Y} {a : Fin N → κ} (h : S.IsLegal y a) :
    S.xi (S.mv (i₀, false) a y) = S.xi y := by
  have h1 := hT _ a (h.move (i₀, false))
  have h2 := S.move_not_move i₀ false h
  simp only [Bool.not_false] at h2
  rw [h2] at h1
  exact h1.symm

theorem isLegal_of_isGenericOver {y : Y} {X : Set κ} (hX : (algebraicMatroid k κ).IsRkFinite X) {c : Fin N → κ}
    (hc : IsGenericOver k ((S.L (S.xi y) : Set κ) ∪ X) c) : S.IsLegal y c :=
  S.isLegal_iff_isGenericOver.2 (hc.mono (isRkFinite_defField_union S y hX) subset_union_left)

theorem algebraicIndependent_sumElim_of_isGenericOver {y : Y} {a : Fin N → κ} (ha : S.IsLegal y a) {X : Set κ}
    (hX : (algebraicMatroid k κ).IsRkFinite X) (hXa : range a ⊆ X) {c : Fin N → κ}
    (hc : IsGenericOver k ((S.L (S.xi y) : Set κ) ∪ X) c) :
    AlgebraicIndependent (S.L (S.xi y)) (Sum.elim a c) :=
  (isGenericOver_intermediateField_iff_algebraicIndependent _).1 ((isGenericOver_sumElim_iff (S.L_fin _)).2 ⟨S.isLegal_iff_isGenericOver.1 ha,
    hc.mono (isRkFinite_defField_union S y hX) (union_subset_union_right _ hXa)⟩)

variable (hinf : ¬ (algebraicMatroid k κ).IsRkFinite univ)
include hinf

theorem exists_isGenericOver_defField_union (y : Y) {X : Set κ} (hX : (algebraicMatroid k κ).IsRkFinite X) :
    ∃ c : Fin N → κ, IsGenericOver k ((S.L (S.xi y) : Set κ) ∪ X) c :=
  exists_isGenericOver_of_not_isRkFinite hinf (isRkFinite_defField_union S y hX) (Fin N)

variable (hT : S.MovePreservesIndex i₀) (hA : IsAdditiveAlong S i₀ j₀)
include hT hA

theorem move_eq_of_apply_eq {y : Y} {a b : Fin N → κ} (ha : S.IsLegal y a) (hb : S.IsLegal y b)
    (e : a j₀ = b j₀) : S.mv (i₀, true) a y = S.mv (i₀, true) b y := by
  have hX : (algebraicMatroid k κ).IsRkFinite (range a ∪ range b) := (isRkFinite_range _ a).union (isRkFinite_range _ b)
  obtain ⟨c, hc⟩ := exists_isGenericOver_defField_union S hinf y hX
  have hac : S.IsLegal y (a + c) :=
    S.isLegal_iff_isGenericOver.2 (isGenericOver_add_of_subset (isRkFinite_defField_union S y hX) hc (subset_union_left.trans subset_union_right)
      subset_union_left)
  have h1 := hA y a c (a + c) (algebraicIndependent_sumElim_of_isGenericOver S ha hX subset_union_left hc) hac rfl
  have h2 := hA y b c (a + c) (algebraicIndependent_sumElim_of_isGenericOver S hb hX subset_union_right hc) hac
    (by simp [e])
  have hcy := isLegal_of_isGenericOver S hX hc
  exact S.move_injective (i₀, true) (hcy.of_index_eq (hT y a ha)) (hcy.of_index_eq (hT y b hb)) (h1.trans h2.symm)

theorem move_true_move_true_eq_of_add {y : Y} {a b e : Fin N → κ} (ha : S.IsLegal y a) (hb : S.IsLegal y b)
    (he : S.IsLegal y e) (hs : e j₀ = a j₀ + b j₀) :
    S.mv (i₀, true) b (S.mv (i₀, true) a y) = S.mv (i₀, true) e y := by
  have hX : (algebraicMatroid k κ).IsRkFinite (range a ∪ range b ∪ range e) :=
    ((isRkFinite_range _ a).union (isRkFinite_range _ b)).union (isRkFinite_range _ e)
  obtain ⟨d, hd⟩ := exists_isGenericOver_defField_union S hinf y hX
  have fB := isRkFinite_defField_union S y hX
  have rA : range a ⊆ range a ∪ range b ∪ range e := subset_union_left.trans subset_union_left
  have rB : range b ⊆ range a ∪ range b ∪ range e := subset_union_right.trans subset_union_left
  have rE : range e ⊆ range a ∪ range b ∪ range e := subset_union_right
  have hdy := isLegal_of_isGenericOver S hX hd
  set z := S.mv (i₀, true) a y
  have hz : S.xi z = S.xi y := hT y a ha
  have hbdB : IsGenericOver k ((S.L (S.xi y) : Set κ) ∪ (range a ∪ range b ∪ range e)) (b + d) :=
    isGenericOver_add_of_subset fB hd (rB.trans subset_union_right) subset_rfl
  have habd : S.IsLegal y (a + (b + d)) :=
    S.isLegal_iff_isGenericOver.2 (isGenericOver_add_of_subset fB hbdB (rA.trans subset_union_right) subset_union_left)
  have hbd : IsGenericOver k ((S.L (S.xi y) : Set κ) ∪ range a) (b + d) :=
    hbdB.mono fB (union_subset_union_right _ rA)
  have h1 := hA y a (b + d) (a + (b + d)) (algebraicIndependent_sumElim_of_isGenericOver S ha (isRkFinite_range _ a) subset_rfl hbd) habd rfl
  have hdz : IsGenericOver k ((S.L (S.xi z) : Set κ) ∪ range b) d := by
    rw [hz]; exact hd.mono fB (union_subset_union_right _ rB)
  have h2 := hA z b d (b + d) (algebraicIndependent_sumElim_of_isGenericOver S (hb.of_index_eq hz) (isRkFinite_range _ b) subset_rfl hdz)
    ((S.isLegal_iff_isGenericOver.2 (hbdB.mono fB subset_union_left)).of_index_eq hz) rfl
  have hed : S.IsLegal y (e + d) :=
    S.isLegal_iff_isGenericOver.2 (isGenericOver_add_of_subset fB hd (rE.trans subset_union_right) subset_union_left)
  have h3 := hA y e d (e + d) (algebraicIndependent_sumElim_of_isGenericOver S he (isRkFinite_range _ e) subset_rfl
    (hd.mono fB (union_subset_union_right _ rE))) hed rfl
  have h4 := move_eq_of_apply_eq S hinf hT hA habd hed (by simp [hs, add_assoc])
  have x1 : S.xi (S.mv (i₀, true) b z) = S.xi y := (hT z b (hb.of_index_eq hz)).trans hz
  exact S.move_injective (i₀, true) (hdy.of_index_eq x1) (hdy.of_index_eq (hT y e he))
    (h2.trans (h1.trans (h4.trans h3.symm)))

theorem move_true_move_false_eq_of_add {y : Y} {x u g g' h : Fin N → κ} (hx : S.IsLegal y x) (hu : S.IsLegal y u)
    (hg : S.IsLegal y g) (hg' : S.IsLegal y g') (hh : S.IsLegal y h) (e1 : u j₀ = h j₀ + g j₀)
    (e2 : x j₀ = h j₀ + g' j₀) :
    S.mv (i₀, true) x (S.mv (i₀, false) u y) = S.mv (i₀, true) g' (S.mv (i₀, false) g y) := by
  set w := S.mv (i₀, false) u y
  have hw : S.xi w = S.xi y := index_move_false_of_movePreservesIndex S hT hu
  set z := S.mv (i₀, true) h w
  have hz : S.xi z = S.xi y := (hT w h (hh.of_index_eq hw)).trans hw
  have c1 : S.mv (i₀, true) g z = S.mv (i₀, true) u w :=
    move_true_move_true_eq_of_add S hinf hT hA (hh.of_index_eq hw) (hg.of_index_eq hw) (hu.of_index_eq hw) e1
  have c2 : S.mv (i₀, true) u w = y := by
    have := S.move_move_not i₀ true hu
    simpa using this
  have c3 : S.mv (i₀, false) g y = z := by
    have := S.move_not_move i₀ true (hg.of_index_eq hz)
    simp only [Bool.not_true] at this
    rw [c1, c2] at this
    exact this
  rw [c3]
  exact (move_true_move_true_eq_of_add S hinf hT hA (hh.of_index_eq hw) (hg'.of_index_eq hw) (hx.of_index_eq hw) e2).symm

end Desingularization.AbsorbingWords.GenericFamilyEvaluation
