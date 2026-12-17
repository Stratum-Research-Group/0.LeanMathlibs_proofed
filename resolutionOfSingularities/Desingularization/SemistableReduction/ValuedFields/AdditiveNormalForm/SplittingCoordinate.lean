import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.QuotientPolynomial
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CharacteristicSplitting

theorem aeval_aeval_eq {κ : Type u} [Field κ] {σ τ : Type} {R : Type u} [CommRing R] [Algebra κ R]
    (z : τ → R) (F : σ → MvPolynomial τ κ) (P : MvPolynomial σ κ) :
    aeval z (aeval F P) = aeval (fun k => aeval z (F k)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

section
variable {κ : Type u} [Field κ] {m : ℕ} {s s₂ e' : ℕ} (T₀ : Tower κ m (s + e'))
  (hch : ∀ i, T₀.IsCharacteristic (T₀.ξ (Fin.castAdd e' i)))
  (ψ : Fin s₂ → MvPolynomial (Fin s) κ) (ψ' : Fin s → MvPolynomial (Fin s₂) κ)
  (h1 : ∀ i, aeval ψ' (ψ i) = X i) (h2 : ∀ i, aeval ψ (ψ' i) = X i)
  (hadd : ∀ (R : Type u) [CommRing R] [Algebra κ R] (y y' : Fin s → R) i,
    aeval (y + y') (ψ i) = aeval y (ψ i) + aeval y' (ψ i))

include h1 in
theorem leftInverse_eq {R : Type u} [CommRing R] [Algebra κ R] (z : Fin s₂ → R) (i : Fin s₂) :
    aeval (fun k => aeval z (ψ' k)) (ψ i) = z i := by
  rw [← aeval_aeval_eq, h1, aeval_X]

include h2 in
theorem rightInverse_eq {R : Type u} [CommRing R] [Algebra κ R] (v : Fin s → R) (i : Fin s) :
    aeval (fun k => aeval v (ψ k)) (ψ' i) = v i := by
  rw [← aeval_aeval_eq, h2, aeval_X]

include hadd in
theorem psi_zero {R : Type u} [CommRing R] [Algebra κ R] (i : Fin s₂) : aeval (0 : Fin s → R) (ψ i) = 0 := by
  have := hadd R 0 0 i
  rw [add_zero] at this
  exact left_eq_add.mp this

include h2 hadd in
theorem dualPsi_zero {R : Type u} [CommRing R] [Algebra κ R] (i : Fin s) : aeval (0 : Fin s₂ → R) (ψ' i) = 0 := by
  have hz : (fun k => aeval (0 : Fin s → R) (ψ k)) = (0 : Fin s₂ → R) :=
    funext fun k => by rw [Pi.zero_apply]; exact psi_zero (R := R) ψ hadd k
  calc aeval (0 : Fin s₂ → R) (ψ' i) = aeval (fun k => aeval (0 : Fin s → R) (ψ k)) (ψ' i) := by
        rw [hz]
    _ = 0 := by rw [rightInverse_eq (R := R) ψ ψ' h2 (0 : Fin s → R) i, Pi.zero_apply]

noncomputable def evalCoordinate {R : Type u} [CommRing R] [Algebra κ R] (x : Fin (s₂ + e') → R) : Fin (s + e') → R :=
  Fin.append (fun k => aeval (fun l => x (Fin.castAdd e' l)) (ψ' k)) (fun j => x (Fin.natAdd s₂ j))

noncomputable def coordinateGenerator : Fin (s₂ + e') → MvPolynomial (Fin m × Fin m) κ :=
  Fin.append (fun i => aeval (fun l => T₀.ξ (Fin.castAdd e' l)) (ψ i)) (fun j => T₀.ξ (Fin.natAdd s j))

theorem eval_xi_C_left {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (i : Fin s₂) :
    aeval (entry g) (coordinateGenerator T₀ ψ (Fin.castAdd e' i)) =
      aeval (fun l => aeval (entry g) (T₀.ξ (Fin.castAdd e' l))) (ψ i) := by
  rw [coordinateGenerator, Fin.append_left, aeval_aeval_eq]

theorem eval_xi_C_right {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (j : Fin e') :
    aeval (entry g) (coordinateGenerator T₀ ψ (Fin.natAdd s₂ j)) = aeval (entry g) (T₀.ξ (Fin.natAdd s j)) := by
  rw [coordinateGenerator, Fin.append_right]

noncomputable def splittingCoordinate : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (s₂ + e')) κ) :=
  T₀.S.map (aeval (evalCoordinate ψ' (fun i => X i)))

theorem splitting_map {R : Type u} [CommRing R] [Algebra κ R] (x : Fin (s₂ + e') → R) :
    (splittingCoordinate T₀ ψ').map (aeval x) = T₀.S.map (aeval (evalCoordinate ψ' x)) := by
  rw [splittingCoordinate, map_aeval_map]
  have hf : (fun i => aeval x (evalCoordinate ψ' (fun i => (X i : MvPolynomial (Fin (s₂ + e')) κ)) i)) = evalCoordinate ψ' x := by
    funext i
    refine Fin.addCases (fun k => ?_) (fun j => ?_) i
    · simp only [evalCoordinate, Fin.append_left, aeval_aeval_eq, aeval_X]
    · simp only [evalCoordinate, Fin.append_right, aeval_X]
  rw [hf]

include h1 in
theorem coord_C {R : Type u} [CommRing R] [Algebra κ R] (x : Fin (s₂ + e') → R) (i : Fin (s₂ + e')) :
    aeval (entry ((splittingCoordinate T₀ ψ').map (aeval x))) (coordinateGenerator T₀ ψ i) = x i := by
  rw [splitting_map]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [eval_xi_C_left]
    simp only [coord_set, evalCoordinate, Fin.append_left]
    exact leftInverse_eq ψ ψ' h1 _ i
  · rw [eval_xi_C_right, coord_set, evalCoordinate, Fin.append_right]

end


section
variable {κ : Type u} [Field κ] {m : ℕ} {s s₂ e' : ℕ} (T₀ : Tower κ m (s + e'))
  (hch : ∀ i, T₀.IsCharacteristic (T₀.ξ (Fin.castAdd e' i)))
  (ψ : Fin s₂ → MvPolynomial (Fin s) κ) (ψ' : Fin s → MvPolynomial (Fin s₂) κ)
  (h1 : ∀ i, aeval ψ' (ψ i) = X i) (h2 : ∀ i, aeval ψ (ψ' i) = X i)
  (hadd : ∀ (R : Type u) [CommRing R] [Algebra κ R] (y y' : Fin s → R) i,
    aeval (y + y') (ψ i) = aeval y (ψ i) + aeval y' (ψ i))

include hch h1 h2 hadd in
theorem firstCoord_change : ∃ T' : Tower κ m (s₂ + e'),
    (∀ (R : Type u) [CommRing R] [Algebra κ R], T'.image R = T₀.image R) ∧ T'.ξ = coordinateGenerator T₀ ψ := by
  have hz : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g g' : Matrix (Fin m) (Fin m) R),
      g ∈ T₀.image R → g' ∈ T₀.image R → ∀ i, aeval (entry (g * g')) (coordinateGenerator T₀ ψ (Fin.castAdd e' i)) =
        aeval (entry g) (coordinateGenerator T₀ ψ (Fin.castAdd e' i)) + aeval (entry g') (coordinateGenerator T₀ ψ (Fin.castAdd e' i)) := by
    intro R _ _ g g' hg hg' i
    rw [eval_xi_C_left, eval_xi_C_left, eval_xi_C_left, ← hadd]
    congr 2
    funext l
    exact hch l R g hg g' hg'
  have hold : ∀ (R : Type u) [CommRing R] [Algebra κ R] (h : Matrix (Fin m) (Fin m) R),
      (∀ k, aeval (entry h) (coordinateGenerator T₀ ψ (Fin.castAdd e' k)) = 0) →
        ∀ k, aeval (entry h) (T₀.ξ (Fin.castAdd e' k)) = 0 := by
    intro R _ _ h h0 k
    rw [← rightInverse_eq ψ ψ' h2 (fun l => aeval (entry h) (T₀.ξ (Fin.castAdd e' l))) k]
    have : (fun l => aeval (fun l' => aeval (entry h) (T₀.ξ (Fin.castAdd e' l'))) (ψ l)) = (0 : Fin s₂ → R) := by
      funext l; rw [← eval_xi_C_left, h0]; rfl
    rw [this]
    exact dualPsi_zero ψ ψ' h2 hadd k
  have hpre : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T₀.image R, ∀ g' ∈ T₀.image R,
      ∀ i : Fin (s₂ + e'),
      (∀ l, l < i → aeval (entry g) (coordinateGenerator T₀ ψ l) = 0 ∧ aeval (entry g') (coordinateGenerator T₀ ψ l) = 0) →
      (∀ l, l < i → aeval (entry (g * g')) (coordinateGenerator T₀ ψ l) = 0) ∧
        aeval (entry (g * g')) (coordinateGenerator T₀ ψ i) = aeval (entry g) (coordinateGenerator T₀ ψ i) + aeval (entry g') (coordinateGenerator T₀ ψ i) := by
    intro R _ _ g hg g' hg' i hi
    induction i using Fin.addCases with
    | left i =>
      refine ⟨fun l hl => ?_, hz R g g' hg hg' i⟩
      induction l using Fin.addCases with
      | left l => rw [hz R g g' hg hg' l, (hi _ hl).1, (hi _ hl).2, add_zero]
      | right j =>
        exfalso
        have := Fin.lt_def.mp hl
        simp at this
        omega
    | right j =>
      have hz0 : ∀ k, aeval (entry g) (coordinateGenerator T₀ ψ (Fin.castAdd e' k)) = 0 ∧
          aeval (entry g') (coordinateGenerator T₀ ψ (Fin.castAdd e' k)) = 0 := fun k =>
        hi _ (by rw [Fin.lt_def]; simp; omega)
      have key := mul_coord T₀ hg hg' (Fin.natAdd s j) (by
        intro l hl
        induction l using Fin.addCases with
        | left k => exact ⟨hold R g (fun k => (hz0 k).1) k, hold R g' (fun k => (hz0 k).2) k⟩
        | right j' =>
          have hj' : j' < j := by rw [Fin.lt_def] at hl ⊢; simpa using hl
          have := hi (Fin.natAdd s₂ j') (by rw [Fin.lt_def] at hj' ⊢; simpa using hj')
          rw [eval_xi_C_right, eval_xi_C_right] at this
          exact this)
      refine ⟨fun l hl => ?_, ?_⟩
      · induction l using Fin.addCases with
        | left k => rw [hz R g g' hg hg' k, (hz0 k).1, (hz0 k).2, add_zero]
        | right j' =>
          have hj' : j' < j := by rw [Fin.lt_def] at hl ⊢; simpa using hl
          rw [eval_xi_C_right]
          exact key.1 _ (by rw [Fin.lt_def] at hj' ⊢; simpa using hj')
      · rw [eval_xi_C_right, eval_xi_C_right, eval_xi_C_right]
        exact key.2
  have hSplittingCoordMapEq : (splittingCoordinate T₀ ψ').map (aeval X) = splittingCoordinate T₀ ψ' := by
    ext a b; simp only [Matrix.map_apply, aeval_X_left_apply]
  have hy0 : evalCoordinate ψ' (0 : Fin (s₂ + e') → κ) = 0 := by
    funext i
    refine Fin.addCases (fun k => ?_) (fun j => ?_) i
    · rw [evalCoordinate, Fin.append_left]; exact dualPsi_zero ψ ψ' h2 hadd k
    · rw [evalCoordinate, Fin.append_right]; rfl
  obtain ⟨T', -, hξ, hIm⟩ := mk_spec (splittingCoordinate T₀ ψ') (coordinateGenerator T₀ ψ) (fun R _ _ => T₀.image R)
    (by rw [splittingCoordinate]; exact isUpperTriangular_map _ T₀.ut)
    (by rw [splitting_map, hy0]; exact set_zero T₀ κ)
    (fun i => by rw [← hSplittingCoordMapEq, coord_C T₀ ψ ψ' h1])
    (fun R _ _ x => by rw [splitting_map]; exact set_mem T₀ _)
    (fun R _ _ g hg => by
      rw [splitting_map]
      conv_lhs => rw [eq_set T₀ hg]
      congr 3
      funext i
      refine Fin.addCases (fun k => ?_) (fun j => ?_) i
      · rw [evalCoordinate, Fin.append_left]
        simp only [eval_xi_C_left]
        exact (rightInverse_eq ψ ψ' h2 (fun l => aeval (entry g) (T₀.ξ (Fin.castAdd e' l))) k).symm
      · rw [evalCoordinate, Fin.append_right, eval_xi_C_right])
    (fun R _ _ g hg g' hg' => mul_mem T₀ hg hg')
    (fun R _ _ g hg => by
      obtain ⟨h, hh, hgh, -⟩ := inv_mem T₀ hg
      exact ⟨h, hh, hgh⟩)
    hpre
  exact ⟨T', hIm, hξ⟩

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CharacteristicSplitting
