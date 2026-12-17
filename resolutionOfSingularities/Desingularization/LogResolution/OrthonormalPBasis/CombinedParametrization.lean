import Desingularization.LogResolution.OrthonormalPBasis.CombinedCharacters
open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}
variable {n : ℕ} (T : UnipotentCoordinateTower κ m (1 + n)) {r e' : ℕ} (T₁ : UnipotentCoordinateTower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.points R ↔ g ∈ T.points R ∧ aeval (entries g) (T.ξ (firstIndex n)) = 0)
  (e : Fin r → Polynomial κ)

theorem map_combinedPoint {B R : Type u} [CommRing B] [Algebra κ B] [CommRing R] [Algebra κ R]
    (φ : B →ₐ[κ] R) (v : Fin (r + 1) → B) (w : Fin e' → B) :
    (combinedPoint T T₁ e v w).map φ = combinedPoint T T₁ e (fun i => φ (v i)) (fun j => φ (w j)) := by
  have hf : (fun i => φ (Fin.append (fun l => v l.succ + Polynomial.aeval (v 0) (e l)) w i)) =
      Fin.append (fun l => φ (v l.succ) + Polynomial.aeval (φ (v 0)) (e l)) (fun j => φ (w j)) := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left, map_add, Polynomial.aeval_algHom_apply]
    · rw [Fin.append_right, Fin.append_right]
  simp only [combinedPoint, Matrix.map_mul, sectionMatrix_map, map_map_aeval]
  rw [hf]

noncomputable def combinedParametrization : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ((r + 1) + e')) κ) :=
  combinedPoint T T₁ e (fun i => X (Fin.castAdd e' i)) (fun j => X (Fin.natAdd (r + 1) j))

theorem map_combinedParametrization {R : Type u} [CommRing R] [Algebra κ R] (x : Fin ((r + 1) + e') → R) :
    (combinedParametrization T T₁ e).map (aeval x) = combinedPoint T T₁ e (fun i => x (Fin.castAdd e' i)) (fun j => x (Fin.natAdd (r + 1) j)) := by
  rw [combinedParametrization, map_combinedPoint]
  simp only [aeval_X]

noncomputable def combinedCoordinates : Fin ((r + 1) + e') → MvPolynomial (Fin m × Fin m) κ :=
  Fin.append (combinedCharacters T T₁ e) (subTowerComplementCoordinates T T₁)

include hsub in
theorem aeval_entries_combinedCoordinates {R : Type u} [CommRing R] [Algebra κ R] (x : Fin ((r + 1) + e') → R) (i : Fin ((r + 1) + e')) :
    aeval (entries ((combinedParametrization T T₁ e).map (aeval x))) (combinedCoordinates T T₁ e i) = x i := by
  rw [map_combinedParametrization]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [combinedCoordinates, Fin.append_left]; exact (aeval_entries_combinedPoint T T₁ hsub e _ _).1 i
  · rw [combinedCoordinates, Fin.append_right]; exact (aeval_entries_combinedPoint T T₁ hsub e _ _).2 j

end

section
variable {κ : Type u} [Field κ] {m : ℕ}
variable {n : ℕ} (T : UnipotentCoordinateTower κ m (1 + n)) {r e' : ℕ} (T₁ : UnipotentCoordinateTower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.points R ↔ g ∈ T.points R ∧ aeval (entries g) (T.ξ (firstIndex n)) = 0)
  (e : Fin r → Polynomial κ) (he0 : ∀ l, (e l).coeff 0 = 0)
  (hV : ∀ l, T.IsCharacter (combinedCharacters T T₁ e l))

include hsub he0 hV in
theorem exists_tower_coord_eq_combinedCoordinates : ∃ T₀ : UnipotentCoordinateTower κ m ((r + 1) + e'), T₀.ξ = combinedCoordinates T T₁ e ∧
    ∀ (R : Type u) [CommRing R] [Algebra κ R], T₀.points R = T.points R := by
  have hQ : (combinedParametrization T T₁ e).map (aeval X) = combinedParametrization T T₁ e := by
    ext a b; simp only [Matrix.map_apply, aeval_X_left_apply]
  have hz : Fin.append (fun l => (0 : Fin (r + 1) → κ) l.succ + Polynomial.aeval ((0 : Fin (r + 1) → κ) 0) (e l))
      (0 : Fin e' → κ) = 0 := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Pi.zero_apply, Pi.zero_apply, aeval_zero_eq_zero_of_coeff_zero_eq_zero (R := κ) e l he0, add_zero]; rfl
    · rw [Fin.append_right]; rfl
  have hW : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) j,
      aeval (entries g) (combinedCoordinates T T₁ e (Fin.natAdd (r + 1) j)) = aeval (entries (normalizedMatrix T g)) (T₁.ξ (Fin.natAdd r j)) := by
    intro R _ _ g j; rw [combinedCoordinates, Fin.append_right, aeval_entries_subTowerComplementCoordinates]
  have hVl : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) i,
      aeval (entries g) (combinedCoordinates T T₁ e (Fin.castAdd e' i)) = aeval (entries g) (combinedCharacters T T₁ e i) := by
    intro R _ _ g i; rw [combinedCoordinates, Fin.append_left]
  have hpre : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.points R, ∀ g' ∈ T.points R,
      ∀ i : Fin ((r + 1) + e'),
      (∀ l, l < i → aeval (entries g) (combinedCoordinates T T₁ e l) = 0 ∧ aeval (entries g') (combinedCoordinates T T₁ e l) = 0) →
      (∀ l, l < i → aeval (entries (g * g')) (combinedCoordinates T T₁ e l) = 0) ∧
        aeval (entries (g * g')) (combinedCoordinates T T₁ e i) = aeval (entries g) (combinedCoordinates T T₁ e i) + aeval (entries g') (combinedCoordinates T T₁ e i) := by
    intro R _ _ g hg g' hg' i hi
    induction i using Fin.addCases with
    | left i =>
      refine ⟨fun l hl => ?_, ?_⟩
      · induction l using Fin.addCases with
        | left l =>
          have h0 := hi (Fin.castAdd e' l) hl
          rw [hVl, hVl] at h0
          rw [hVl, hV l R g hg g' hg', h0.1, h0.2, add_zero]
        | right j =>
          exfalso
          have := Fin.lt_def.mp hl
          simp at this
          omega
      · rw [hVl, hVl, hVl]; exact hV i R g hg g' hg'
    | right j =>
      have hV0 : ∀ i', aeval (entries g) (combinedCharacters T T₁ e i') = 0 ∧ aeval (entries g') (combinedCharacters T T₁ e i') = 0 := by
        intro i'
        have h0 := hi (Fin.castAdd e' i') (by rw [Fin.lt_def]; simp; omega)
        rw [hVl, hVl] at h0; exact h0
      have hW0 : ∀ j', j' < j → aeval (entries g) (combinedCoordinates T T₁ e (Fin.natAdd (r + 1) j')) = 0 ∧
          aeval (entries g') (combinedCoordinates T T₁ e (Fin.natAdd (r + 1) j')) = 0 := fun j' hj' =>
        hi _ (by rw [Fin.lt_def] at hj' ⊢; simp; omega)
      have hx : aeval (entries g) (T.ξ (firstIndex n)) = 0 := by
        have := (hV0 0).1; simpa [combinedCharacters] using this
      have hx' : aeval (entries g') (T.ξ (firstIndex n)) = 0 := by
        have := (hV0 0).2; simpa [combinedCharacters] using this
      have hxx : aeval (entries (g * g')) (T.ξ (firstIndex n)) = 0 := by
        rw [coord_firstIndex_mul T hg hg', hx, hx', add_zero]
      have hg1 := normalizedMatrix_eq_self_of_coord_eq_zero T hx
      have hg1' := normalizedMatrix_eq_self_of_coord_eq_zero T hx'
      have hgg1 := normalizedMatrix_eq_self_of_coord_eq_zero T hxx
      have m1 : g ∈ T₁.points R := (hsub R g).2 ⟨hg, hx⟩
      have m1' : g' ∈ T₁.points R := (hsub R g').2 ⟨hg', hx'⟩
      have hY : ∀ (h : Matrix (Fin m) (Fin m) R), aeval (entries h) (T.ξ (firstIndex n)) = 0 →
          (∀ i', aeval (entries h) (combinedCharacters T T₁ e i') = 0) → ∀ l, aeval (entries h) (T₁.ξ (Fin.castAdd e' l)) = 0 := by
        intro h h0 hv l
        have := hv l.succ
        simp only [combinedCharacters, Fin.cons_succ] at this
        rw [aeval_entries_shiftedSubTowerCoordinates, aeval_entries_subTowerCoordinates, normalizedMatrix_eq_self_of_coord_eq_zero T h0, h0, aeval_zero_eq_zero_of_coeff_zero_eq_zero e l he0, sub_zero] at this
        exact this
      have key := coord_mul_eq_add_of_forall_lt_eq_zero T₁ m1 m1' (Fin.natAdd r j) (by
        intro l hl
        induction l using Fin.addCases with
        | left l => exact ⟨hY g hx (fun i' => (hV0 i').1) l, hY g' hx' (fun i' => (hV0 i').2) l⟩
        | right j' =>
          have hj' : j' < j := by rw [Fin.lt_def] at hl ⊢; simpa using hl
          have := hW0 j' hj'
          rw [hW, hW, hg1, hg1'] at this
          exact this)
      refine ⟨fun l hl => ?_, ?_⟩
      · induction l using Fin.addCases with
        | left l =>
          rw [hVl, hV l R g hg g' hg', (hV0 l).1, (hV0 l).2, add_zero]
        | right j' =>
          have hj' : j' < j := by rw [Fin.lt_def] at hl ⊢; simpa using hl
          rw [hW, hgg1]
          exact key.1 _ (by rw [Fin.lt_def] at hj' ⊢; simpa using hj')
      · rw [hW, hW, hW, hgg1, hg1, hg1']
        exact key.2
  obtain ⟨T₀, -, hξ, hIm⟩ := exists_unipotentCoordinateTower (combinedParametrization T T₁ e) (combinedCoordinates T T₁ e) (fun R _ _ => T.points R)
    (by rw [combinedParametrization, combinedPoint]; exact isLowerUnitriangular_mul (isLowerUnitriangular_of_mem_points T (sectionMatrix_mem_points T _)) (isLowerUnitriangular_map _ T₁.ut))
    (by
      rw [map_combinedParametrization]
      show combinedPoint T T₁ e (0 : Fin (r + 1) → κ) (0 : Fin e' → κ) = 1
      rw [combinedPoint, hz, matrix_map_aeval_zero T₁ κ, Pi.zero_apply, sectionMatrix_zero, one_mul])
    (fun i => by rw [← hQ, aeval_entries_combinedCoordinates T T₁ hsub e])
    (fun R _ _ x => by rw [map_combinedParametrization]; exact combinedPoint_mem_points T T₁ hsub e _ _)
    (fun R _ _ g hg => by
      rw [map_combinedParametrization]
      simp only [hVl, hW]
      conv_lhs => rw [eq_combinedPoint_of_mem_points T T₁ hsub e hg]
      simp only [aeval_entries_subTowerComplementCoordinates])
    (fun R _ _ g hg g' hg' => mul_mem T hg hg')
    (fun R _ _ g hg => by
      obtain ⟨h, hh, hgh, -⟩ := exists_inverse_mem_points T hg
      exact ⟨h, hh, hgh⟩)
    hpre
  exact ⟨T₀, hξ, hIm⟩

end

end Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting
