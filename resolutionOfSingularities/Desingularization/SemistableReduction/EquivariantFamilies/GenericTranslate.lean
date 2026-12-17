import Desingularization.HahnEmbedding.AdditiveMoves
import Desingularization.SemistableReduction.EquivariantFamilies.FinitenessAndAdditivityConditions

open Set

namespace Desingularization.SemistableReduction.EquivariantActions.GenericTranslate
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid (algebraicMatroid)

variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n) (i₀ : I) (j₀ : Fin N)

theorem range_single_subset_union (L : Set κ) (h0 : (0 : κ) ∈ L) {X : Set κ} {s : κ} (hs : s ∈ X) :
    range (Pi.single j₀ s : Fin N → κ) ⊆ L ∪ X := by
  rintro _ ⟨j, rfl⟩
  by_cases hj : j = j₀
  · subst hj; exact Or.inr (by simpa using hs)
  · exact Or.inl (by simpa [Pi.single_apply, hj] using h0)

theorem zero_mem_defField (y : Y) : (0 : κ) ∈ (S.L (S.xi y) : Set κ) := zero_mem _

variable (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite univ)

noncomputable def genericTuple (s : κ) (y : Y) : Fin N → κ :=
  (Desingularization.AbsorbingWords.GenericFamilyEvaluation.exists_isGenericOver_defField_union S hinf y (X := {s}) (Matroid.isRkFinite_of_finite _ (finite_singleton s))).choose

theorem isGenericOver_genericTuple (s : κ) (y : Y) : Desingularization.AbsorbingWords.IsGenericOver k ((S.L (S.xi y) : Set κ) ∪ {s}) (genericTuple S hinf s y) :=
  (Desingularization.AbsorbingWords.GenericFamilyEvaluation.exists_isGenericOver_defField_union S hinf y (X := {s}) (Matroid.isRkFinite_of_finite _ (finite_singleton s))).choose_spec

noncomputable def genericTranslate (s : κ) (y : Y) : Y :=
  S.mv (i₀, true) (Pi.single j₀ s + genericTuple S hinf s y) (S.mv (i₀, false) (genericTuple S hinf s y) y)

variable {S i₀ j₀}

theorem isLegal_genericTuple (s : κ) (y : Y) : S.IsLegal y (genericTuple S hinf s y) :=
  Desingularization.AbsorbingWords.GenericFamilyEvaluation.isLegal_of_isGenericOver S (Matroid.isRkFinite_of_finite _ (finite_singleton s)) (isGenericOver_genericTuple S hinf s y)

theorem isLegal_single_add_genericTuple (s : κ) (y : Y) : S.IsLegal y (Pi.single j₀ s + genericTuple S hinf s y) :=
  S.isLegal_iff_isGenericOver.2 (Desingularization.AbsorbingWords.GenericFamilyEvaluation.isGenericOver_add_of_subset (Desingularization.AbsorbingWords.GenericFamilyEvaluation.isRkFinite_defField_union S y (Matroid.isRkFinite_of_finite _ (finite_singleton s)))
    (isGenericOver_genericTuple S hinf s y) (range_single_subset_union j₀ _ (zero_mem_defField S y) rfl) subset_union_left)

variable (hT : S.MovePreservesIndex i₀) (hA : Desingularization.AbsorbingWords.GenericFamilyEvaluation.IsAdditiveAlong S i₀ j₀)
include hT hA

theorem move_move_eq_genericTranslate {y : Y} {x u : Fin N → κ} {s : κ} (hx : S.IsLegal y x) (hu : S.IsLegal y u)
    (e : x j₀ = s + u j₀) :
    S.mv (i₀, true) x (S.mv (i₀, false) u y) = genericTranslate S i₀ j₀ hinf s y := by
  have hg := isLegal_genericTuple (S := S) hinf s y
  have hg' := isLegal_single_add_genericTuple (S := S) (j₀ := j₀) hinf s y
  have hX : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite (range x ∪ range u ∪ range (genericTuple S hinf s y) ∪ {s}) :=
    (((Desingularization.AbsorbingWords.isRkFinite_range _ x).union (Desingularization.AbsorbingWords.isRkFinite_range _ u)).union (Desingularization.AbsorbingWords.isRkFinite_range _ (genericTuple S hinf s y))).union
      (Matroid.isRkFinite_of_finite _ (finite_singleton s))
  obtain ⟨G, hG⟩ := Desingularization.AbsorbingWords.GenericFamilyEvaluation.exists_isGenericOver_defField_union S hinf y hX
  have fB := Desingularization.AbsorbingWords.GenericFamilyEvaluation.isRkFinite_defField_union S y hX
  have hGl := Desingularization.AbsorbingWords.GenericFamilyEvaluation.isLegal_of_isGenericOver S hX hG
  have hG'l : S.IsLegal y (Pi.single j₀ s + G) := S.isLegal_iff_isGenericOver.2 (Desingularization.AbsorbingWords.GenericFamilyEvaluation.isGenericOver_add_of_subset fB hG
    (range_single_subset_union j₀ _ (zero_mem_defField S y) (Or.inr rfl)) subset_union_left)
  have huG : S.IsLegal y (u - G) := S.isLegal_iff_isGenericOver.2 (Desingularization.AbsorbingWords.GenericFamilyEvaluation.isGenericOver_sub_of_subset fB hG
    (fun _ h => Or.inr (Or.inl (Or.inl (Or.inr h)))) subset_union_left)
  have hgG : S.IsLegal y (genericTuple S hinf s y - G) := S.isLegal_iff_isGenericOver.2 (Desingularization.AbsorbingWords.GenericFamilyEvaluation.isGenericOver_sub_of_subset fB hG
    (fun _ h => Or.inr (Or.inl (Or.inr h))) subset_union_left)
  have r1 := Desingularization.AbsorbingWords.GenericFamilyEvaluation.move_true_move_false_eq_of_add S hinf hT hA hx hu hGl hG'l huG (by simp) (by simp [e]; ring)
  have r2 := Desingularization.AbsorbingWords.GenericFamilyEvaluation.move_true_move_false_eq_of_add S hinf hT hA hg' hg hGl hG'l hgG (by simp) (by simp; ring)
  exact r1.trans r2.symm

theorem move_eq_genericTranslate {y : Y} {a : Fin N → κ} (ha : S.IsLegal y a) :
    S.mv (i₀, true) a y = genericTranslate S i₀ j₀ hinf (a j₀) y := by
  obtain ⟨c, hc⟩ := Desingularization.AbsorbingWords.GenericFamilyEvaluation.exists_isGenericOver_defField_union S hinf y (Desingularization.AbsorbingWords.isRkFinite_range _ a)
  have hcl := Desingularization.AbsorbingWords.GenericFamilyEvaluation.isLegal_of_isGenericOver S (Desingularization.AbsorbingWords.isRkFinite_range _ a) hc
  have hac : S.IsLegal y (a + c) := S.isLegal_iff_isGenericOver.2 (Desingularization.AbsorbingWords.GenericFamilyEvaluation.isGenericOver_add_of_subset (Desingularization.AbsorbingWords.GenericFamilyEvaluation.isRkFinite_defField_union S y (Desingularization.AbsorbingWords.isRkFinite_range _ a)) hc
    subset_union_right subset_union_left)
  set w := S.mv (i₀, false) c y
  have hw : S.xi w = S.xi y := Desingularization.AbsorbingWords.GenericFamilyEvaluation.index_move_false_of_movePreservesIndex S hT hcl
  have c2 : S.mv (i₀, true) c w = y := by
    have := S.move_move_not i₀ true hcl
    simpa using this
  calc S.mv (i₀, true) a y = S.mv (i₀, true) a (S.mv (i₀, true) c w) := by rw [c2]
    _ = S.mv (i₀, true) (a + c) w :=
      Desingularization.AbsorbingWords.GenericFamilyEvaluation.move_true_move_true_eq_of_add S hinf hT hA (hcl.of_index_eq hw) (ha.of_index_eq hw) (hac.of_index_eq hw) (by simp [add_comm])
    _ = genericTranslate S i₀ j₀ hinf (a j₀) y := move_move_eq_genericTranslate hinf hT hA hac hcl (by simp)

theorem index_genericTranslate (s : κ) (y : Y) : S.xi (genericTranslate S i₀ j₀ hinf s y) = S.xi y := by
  have hw := Desingularization.AbsorbingWords.GenericFamilyEvaluation.index_move_false_of_movePreservesIndex S hT (isLegal_genericTuple (S := S) hinf s y)
  exact (hT _ _ ((isLegal_single_add_genericTuple (S := S) (j₀ := j₀) hinf s y).of_index_eq hw)).trans hw

theorem genericTranslate_zero (y : Y) : genericTranslate S i₀ j₀ hinf 0 y = y := by
  have hg := isLegal_genericTuple (S := S) hinf 0 y
  rw [← move_move_eq_genericTranslate hinf hT hA hg hg (by simp)]
  have := S.move_move_not i₀ true hg
  simpa using this

theorem genericTranslate_add (s t : κ) (y : Y) :
    genericTranslate S i₀ j₀ hinf (s + t) y = genericTranslate S i₀ j₀ hinf s (genericTranslate S i₀ j₀ hinf t y) := by
  have hX : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite ({s, t} : Set κ) :=
    Matroid.isRkFinite_of_finite _ ((finite_singleton t).insert s)
  obtain ⟨c, hc⟩ := Desingularization.AbsorbingWords.GenericFamilyEvaluation.exists_isGenericOver_defField_union S hinf y hX
  have fB := Desingularization.AbsorbingWords.GenericFamilyEvaluation.isRkFinite_defField_union S y hX
  have hcl := Desingularization.AbsorbingWords.GenericFamilyEvaluation.isLegal_of_isGenericOver S hX hc
  have hxB : Desingularization.AbsorbingWords.IsGenericOver k ((S.L (S.xi y) : Set κ) ∪ {s, t}) (Pi.single j₀ t + c) :=
    Desingularization.AbsorbingWords.GenericFamilyEvaluation.isGenericOver_add_of_subset fB hc (range_single_subset_union j₀ _ (zero_mem_defField S y) (by simp)) subset_rfl
  have hx : S.IsLegal y (Pi.single j₀ t + c) := S.isLegal_iff_isGenericOver.2 (hxB.mono fB subset_union_left)
  have hx' : S.IsLegal y (Pi.single j₀ s + (Pi.single j₀ t + c)) := S.isLegal_iff_isGenericOver.2
    (Desingularization.AbsorbingWords.GenericFamilyEvaluation.isGenericOver_add_of_subset fB hxB (range_single_subset_union j₀ _ (zero_mem_defField S y) (by simp)) subset_union_left)
  set w := S.mv (i₀, false) c y
  have hw : S.xi w = S.xi y := Desingularization.AbsorbingWords.GenericFamilyEvaluation.index_move_false_of_movePreservesIndex S hT hcl
  have e1 : S.mv (i₀, true) (Pi.single j₀ t + c) w = genericTranslate S i₀ j₀ hinf t y :=
    move_move_eq_genericTranslate hinf hT hA hx hcl (by simp)
  have hy1 : S.xi (S.mv (i₀, true) (Pi.single j₀ t + c) w) = S.xi y :=
    (hT w _ (hx.of_index_eq hw)).trans hw
  have e2 := move_move_eq_genericTranslate hinf hT hA (hx'.of_index_eq hy1) (hx.of_index_eq hy1) (s := s) (by simp)
  have e3 : S.mv (i₀, false) (Pi.single j₀ t + c) (S.mv (i₀, true) (Pi.single j₀ t + c) w) = w := by
    have := S.move_not_move i₀ true (hx.of_index_eq hw)
    simpa using this
  rw [e3, e1] at e2
  rw [← e2]
  exact (move_move_eq_genericTranslate hinf hT hA hx' hcl (by simp; ring)).symm

theorem smul_genericTranslate (g : 𝒜) (s : κ) (y : Y) :
    g • genericTranslate S i₀ j₀ hinf s y = genericTranslate S i₀ j₀ hinf (S.res g s) (g • y) := by
  have hu := isLegal_genericTuple (S := S) hinf s y
  have hx := isLegal_single_add_genericTuple (S := S) (j₀ := j₀) hinf s y
  have hw := Desingularization.AbsorbingWords.GenericFamilyEvaluation.index_move_false_of_movePreservesIndex S hT hu
  unfold genericTranslate
  rw [S.mv_smul g _ _ _ (hx.of_index_eq hw), S.mv_smul g _ _ _ hu]
  exact move_move_eq_genericTranslate hinf hT hA (hx.smul g) (hu.smul g) (by simp)

end Desingularization.SemistableReduction.EquivariantActions.GenericTranslate

namespace Desingularization.SemistableReduction.EquivariantActions
universe u v w x

theorem nonemptyRhoOfAdditive : NonemptyRhoOfAdditive.{u, v, w, x} := by
  intro k κ 𝒜 Y Ξ I _ _ _ _ _ _ _ N n S hinf i₀ j₀ hT hA hne
  exact ⟨{
    rho := GenericTranslate.genericTranslate S i₀ j₀ hinf
    rho_mv := fun y a ha => GenericTranslate.move_eq_genericTranslate hinf hT hA ha
    rho_xi := GenericTranslate.index_genericTranslate hinf hT hA
    rho_zero := GenericTranslate.genericTranslate_zero hinf hT hA
    rho_add := GenericTranslate.genericTranslate_add hinf hT hA
    rho_smul := GenericTranslate.smul_genericTranslate hinf hT hA
    rho_ne := by
      obtain ⟨y, a, ha, hne⟩ := hne
      exact ⟨a j₀, y, by rw [← GenericTranslate.move_eq_genericTranslate hinf hT hA ha]; exact hne⟩ }⟩

end Desingularization.SemistableReduction.EquivariantActions
