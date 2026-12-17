import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditiveMoves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianPresentation

open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GenericTuple
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid (algebraicMatroid)

variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : MoveSystem k κ 𝒜 Y Ξ I N n) (i₀ : I) (j₀ : Fin N)

theorem range_single_subset_union (L : Set κ) (h0 : (0 : κ) ∈ L) {X : Set κ} {s : κ} (hs : s ∈ X) :
    range (Pi.single j₀ s : Fin N → κ) ⊆ L ∪ X := by
  rintro _ ⟨j, rfl⟩
  by_cases hj : j = j₀
  · subst hj; exact Or.inr (by simpa using hs)
  · exact Or.inl (by simpa [Pi.single_apply, hj] using h0)

theorem zero_mem_residueField (y : Y) : (0 : κ) ∈ (S.L (S.xi y) : Set κ) := zero_mem _

variable (hinf : ¬ (algebraicMatroid k κ).IsRkFinite univ)

noncomputable def genericTuple (s : κ) (y : Y) : Fin N → κ :=
  (exists_isGeneric_residueField_union S hinf y (X := {s}) (Matroid.isRkFinite_of_finite _ (finite_singleton s))).choose

theorem isGeneric_genericTuple (s : κ) (y : Y) : IsGeneric k ((S.L (S.xi y) : Set κ) ∪ {s}) (genericTuple S hinf s y) :=
  (exists_isGeneric_residueField_union S hinf y (X := {s}) (Matroid.isRkFinite_of_finite _ (finite_singleton s))).choose_spec

noncomputable def rho (s : κ) (y : Y) : Y :=
  S.mv (i₀, true) (Pi.single j₀ s + genericTuple S hinf s y) (S.mv (i₀, false) (genericTuple S hinf s y) y)

variable {S i₀ j₀}

theorem isLegal_genericTuple (s : κ) (y : Y) : S.IsLegal y (genericTuple S hinf s y) :=
  isLegal_of_isGeneric S (Matroid.isRkFinite_of_finite _ (finite_singleton s)) (isGeneric_genericTuple S hinf s y)

theorem isLegal_single_add_genericTuple (s : κ) (y : Y) : S.IsLegal y (Pi.single j₀ s + genericTuple S hinf s y) :=
  S.isLegal_iff_isGeneric.2 (isGeneric_add_of_range_subset (isRkFinite_residueField_union S y (Matroid.isRkFinite_of_finite _ (finite_singleton s)))
    (isGeneric_genericTuple S hinf s y) (range_single_subset_union j₀ _ (zero_mem_residueField S y) rfl) subset_union_left)

variable (hT : S.IsGradedTrivialFamily i₀) (hA : IsAdditive S i₀ j₀)
include hT hA

theorem move_move_eq_rho {y : Y} {x u : Fin N → κ} {s : κ} (hx : S.IsLegal y x) (hu : S.IsLegal y u)
    (e : x j₀ = s + u j₀) :
    S.mv (i₀, true) x (S.mv (i₀, false) u y) = rho S i₀ j₀ hinf s y := by
  have hg := isLegal_genericTuple (S := S) hinf s y
  have hg' := isLegal_single_add_genericTuple (S := S) (j₀ := j₀) hinf s y
  have hX : (algebraicMatroid k κ).IsRkFinite (range x ∪ range u ∪ range (genericTuple S hinf s y) ∪ {s}) :=
    (((isRkFinite_range _ x).union (isRkFinite_range _ u)).union (isRkFinite_range _ (genericTuple S hinf s y))).union
      (Matroid.isRkFinite_of_finite _ (finite_singleton s))
  obtain ⟨G, hG⟩ := exists_isGeneric_residueField_union S hinf y hX
  have fB := isRkFinite_residueField_union S y hX
  have hGl := isLegal_of_isGeneric S hX hG
  have hG'l : S.IsLegal y (Pi.single j₀ s + G) := S.isLegal_iff_isGeneric.2 (isGeneric_add_of_range_subset fB hG
    (range_single_subset_union j₀ _ (zero_mem_residueField S y) (Or.inr rfl)) subset_union_left)
  have huG : S.IsLegal y (u - G) := S.isLegal_iff_isGeneric.2 (isGeneric_sub_of_subset fB hG
    (fun _ h => Or.inr (Or.inl (Or.inl (Or.inr h)))) subset_union_left)
  have hgG : S.IsLegal y (genericTuple S hinf s y - G) := S.isLegal_iff_isGeneric.2 (isGeneric_sub_of_subset fB hG
    (fun _ h => Or.inr (Or.inl (Or.inr h))) subset_union_left)
  have r1 := move_comp_move_inv_eq S hinf hT hA hx hu hGl hG'l huG (by simp) (by simp [e]; ring)
  have r2 := move_comp_move_inv_eq S hinf hT hA hg' hg hGl hG'l hgG (by simp) (by simp; ring)
  exact r1.trans r2.symm

theorem move_eq_rho {y : Y} {a : Fin N → κ} (ha : S.IsLegal y a) :
    S.mv (i₀, true) a y = rho S i₀ j₀ hinf (a j₀) y := by
  obtain ⟨c, hc⟩ := exists_isGeneric_residueField_union S hinf y (isRkFinite_range _ a)
  have hcl := isLegal_of_isGeneric S (isRkFinite_range _ a) hc
  have hac : S.IsLegal y (a + c) := S.isLegal_iff_isGeneric.2 (isGeneric_add_of_range_subset (isRkFinite_residueField_union S y (isRkFinite_range _ a)) hc
    subset_union_right subset_union_left)
  set w := S.mv (i₀, false) c y
  have hw : S.xi w = S.xi y := grade_move_inv_of_isGradedTrivialFamily S hT hcl
  have c2 : S.mv (i₀, true) c w = y := by
    have := S.move_move_not_self i₀ true hcl
    simpa using this
  calc S.mv (i₀, true) a y = S.mv (i₀, true) a (S.mv (i₀, true) c w) := by rw [c2]
    _ = S.mv (i₀, true) (a + c) w :=
      move_move_eq_move_of_add S hinf hT hA (hcl.of_grade_eq hw) (ha.of_grade_eq hw) (hac.of_grade_eq hw) (by simp [add_comm])
    _ = rho S i₀ j₀ hinf (a j₀) y := move_move_eq_rho hinf hT hA hac hcl (by simp)

theorem grade_rho (s : κ) (y : Y) : S.xi (rho S i₀ j₀ hinf s y) = S.xi y := by
  have hw := grade_move_inv_of_isGradedTrivialFamily S hT (isLegal_genericTuple (S := S) hinf s y)
  exact (hT _ _ ((isLegal_single_add_genericTuple (S := S) (j₀ := j₀) hinf s y).of_grade_eq hw)).trans hw

theorem rho_zero (y : Y) : rho S i₀ j₀ hinf 0 y = y := by
  have hg := isLegal_genericTuple (S := S) hinf 0 y
  rw [← move_move_eq_rho hinf hT hA hg hg (by simp)]
  have := S.move_move_not_self i₀ true hg
  simpa using this

theorem rho_add (s t : κ) (y : Y) :
    rho S i₀ j₀ hinf (s + t) y = rho S i₀ j₀ hinf s (rho S i₀ j₀ hinf t y) := by
  have hX : (algebraicMatroid k κ).IsRkFinite ({s, t} : Set κ) :=
    Matroid.isRkFinite_of_finite _ ((finite_singleton t).insert s)
  obtain ⟨c, hc⟩ := exists_isGeneric_residueField_union S hinf y hX
  have fB := isRkFinite_residueField_union S y hX
  have hcl := isLegal_of_isGeneric S hX hc
  have hxB : IsGeneric k ((S.L (S.xi y) : Set κ) ∪ {s, t}) (Pi.single j₀ t + c) :=
    isGeneric_add_of_range_subset fB hc (range_single_subset_union j₀ _ (zero_mem_residueField S y) (by simp)) subset_rfl
  have hx : S.IsLegal y (Pi.single j₀ t + c) := S.isLegal_iff_isGeneric.2 (hxB.of_subset fB subset_union_left)
  have hx' : S.IsLegal y (Pi.single j₀ s + (Pi.single j₀ t + c)) := S.isLegal_iff_isGeneric.2
    (isGeneric_add_of_range_subset fB hxB (range_single_subset_union j₀ _ (zero_mem_residueField S y) (by simp)) subset_union_left)
  set w := S.mv (i₀, false) c y
  have hw : S.xi w = S.xi y := grade_move_inv_of_isGradedTrivialFamily S hT hcl
  have e1 : S.mv (i₀, true) (Pi.single j₀ t + c) w = rho S i₀ j₀ hinf t y :=
    move_move_eq_rho hinf hT hA hx hcl (by simp)
  have hy1 : S.xi (S.mv (i₀, true) (Pi.single j₀ t + c) w) = S.xi y :=
    (hT w _ (hx.of_grade_eq hw)).trans hw
  have e2 := move_move_eq_rho hinf hT hA (hx'.of_grade_eq hy1) (hx.of_grade_eq hy1) (s := s) (by simp)
  have e3 : S.mv (i₀, false) (Pi.single j₀ t + c) (S.mv (i₀, true) (Pi.single j₀ t + c) w) = w := by
    have := S.move_not_move_self i₀ true (hx.of_grade_eq hw)
    simpa using this
  rw [e3, e1] at e2
  rw [← e2]
  exact (move_move_eq_rho hinf hT hA hx' hcl (by simp; ring)).symm

theorem smul_rho (g : 𝒜) (s : κ) (y : Y) :
    g • rho S i₀ j₀ hinf s y = rho S i₀ j₀ hinf (S.res g s) (g • y) := by
  have hu := isLegal_genericTuple (S := S) hinf s y
  have hx := isLegal_single_add_genericTuple (S := S) (j₀ := j₀) hinf s y
  have hw := grade_move_inv_of_isGradedTrivialFamily S hT hu
  unfold rho
  rw [S.mv_smul g _ _ _ (hx.of_grade_eq hw), S.mv_smul g _ _ _ hu]
  exact move_move_eq_rho hinf hT hA (hx.smul g) (hu.smul g) (by simp)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GenericTuple

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
universe u v w x

theorem nonemptyRhoOfAdditiveNotNull : NonemptyRhoOfAdditiveNotNull.{u, v, w, x} := by
  intro k κ 𝒜 Y Ξ I _ _ _ _ _ _ _ N n S hinf i₀ j₀ hT hA hne
  exact ⟨{
    rho := GenericTuple.rho S i₀ j₀ hinf
    rho_mv := fun y a ha => GenericTuple.move_eq_rho hinf hT hA ha
    rho_xi := GenericTuple.grade_rho hinf hT hA
    rho_zero := GenericTuple.rho_zero hinf hT hA
    rho_add := GenericTuple.rho_add hinf hT hA
    rho_smul := GenericTuple.smul_rho hinf hT hA
    rho_ne := by
      obtain ⟨y, a, ha, hne⟩ := hne
      exact ⟨a j₀, y, by rw [← GenericTuple.move_eq_rho hinf hT hA ha]; exact hne⟩ }⟩

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
