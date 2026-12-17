import Desingularization.LogResolution.OrthonormalPBasis.CombinedParametrization
open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

theorem aeval_aeval {κ : Type u} [Field κ] {σ τ : Type} {R : Type u} [CommRing R] [Algebra κ R]
    (z : τ → R) (F : σ → MvPolynomial τ κ) (P : MvPolynomial σ κ) :
    aeval z (aeval F P) = aeval (fun k => aeval z (F k)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

section
variable {κ : Type u} [Field κ] {m : ℕ} {s s₂ e' : ℕ} (T₀ : UnipotentCoordinateTower κ m (s + e'))
  (hch : ∀ i, T₀.IsCharacter (T₀.ξ (Fin.castAdd e' i)))
  (ψ : Fin s₂ → MvPolynomial (Fin s) κ) (ψ' : Fin s → MvPolynomial (Fin s₂) κ)
  (h1 : ∀ i, aeval ψ' (ψ i) = X i) (h2 : ∀ i, aeval ψ (ψ' i) = X i)
  (hadd : ∀ (R : Type u) [CommRing R] [Algebra κ R] (y y' : Fin s → R) i,
    aeval (y + y') (ψ i) = aeval y (ψ i) + aeval y' (ψ i))

include h1 in
theorem aeval_forward_comp_inverse {R : Type u} [CommRing R] [Algebra κ R] (z : Fin s₂ → R) (i : Fin s₂) :
    aeval (fun k => aeval z (ψ' k)) (ψ i) = z i := by
  rw [← aeval_aeval, h1, aeval_X]

include h2 in
theorem aeval_inverse_comp_forward {R : Type u} [CommRing R] [Algebra κ R] (v : Fin s → R) (i : Fin s) :
    aeval (fun k => aeval v (ψ k)) (ψ' i) = v i := by
  rw [← aeval_aeval, h2, aeval_X]

include hadd in
theorem aeval_zero_forward_eq_zero {R : Type u} [CommRing R] [Algebra κ R] (i : Fin s₂) : aeval (0 : Fin s → R) (ψ i) = 0 := by
  have := hadd R 0 0 i
  rw [add_zero] at this
  exact left_eq_add.mp this

include h2 hadd in
theorem aeval_zero_inverse_eq_zero {R : Type u} [CommRing R] [Algebra κ R] (i : Fin s) : aeval (0 : Fin s₂ → R) (ψ' i) = 0 := by
  have hz : (fun k => aeval (0 : Fin s → R) (ψ k)) = (0 : Fin s₂ → R) :=
    funext fun k => by rw [Pi.zero_apply]; exact aeval_zero_forward_eq_zero (R := R) ψ hadd k
  calc aeval (0 : Fin s₂ → R) (ψ' i) = aeval (fun k => aeval (0 : Fin s → R) (ψ k)) (ψ' i) := by
        rw [hz]
    _ = 0 := by rw [aeval_inverse_comp_forward (R := R) ψ ψ' h2 (0 : Fin s → R) i, Pi.zero_apply]

noncomputable def pullbackCoordinates {R : Type u} [CommRing R] [Algebra κ R] (x : Fin (s₂ + e') → R) : Fin (s + e') → R :=
  Fin.append (fun k => aeval (fun l => x (Fin.castAdd e' l)) (ψ' k)) (fun j => x (Fin.natAdd s₂ j))

noncomputable def reparametrizedCoordinates : Fin (s₂ + e') → MvPolynomial (Fin m × Fin m) κ :=
  Fin.append (fun i => aeval (fun l => T₀.ξ (Fin.castAdd e' l)) (ψ i)) (fun j => T₀.ξ (Fin.natAdd s j))

theorem aeval_entries_reparametrizedCoordinates_castAdd {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (i : Fin s₂) :
    aeval (entries g) (reparametrizedCoordinates T₀ ψ (Fin.castAdd e' i)) =
      aeval (fun l => aeval (entries g) (T₀.ξ (Fin.castAdd e' l))) (ψ i) := by
  rw [reparametrizedCoordinates, Fin.append_left, aeval_aeval]

theorem aeval_entries_reparametrizedCoordinates_natAdd {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (j : Fin e') :
    aeval (entries g) (reparametrizedCoordinates T₀ ψ (Fin.natAdd s₂ j)) = aeval (entries g) (T₀.ξ (Fin.natAdd s j)) := by
  rw [reparametrizedCoordinates, Fin.append_right]

noncomputable def reparametrization : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (s₂ + e')) κ) :=
  T₀.S.map (aeval (pullbackCoordinates ψ' (fun i => X i)))

theorem map_reparametrization {R : Type u} [CommRing R] [Algebra κ R] (x : Fin (s₂ + e') → R) :
    (reparametrization T₀ ψ').map (aeval x) = T₀.S.map (aeval (pullbackCoordinates ψ' x)) := by
  rw [reparametrization, map_map_aeval]
  have hf : (fun i => aeval x (pullbackCoordinates ψ' (fun i => (X i : MvPolynomial (Fin (s₂ + e')) κ)) i)) = pullbackCoordinates ψ' x := by
    funext i
    refine Fin.addCases (fun k => ?_) (fun j => ?_) i
    · simp only [pullbackCoordinates, Fin.append_left, aeval_aeval, aeval_X]
    · simp only [pullbackCoordinates, Fin.append_right, aeval_X]
  rw [hf]

include h1 in
theorem aeval_entries_reparametrizedCoordinates {R : Type u} [CommRing R] [Algebra κ R] (x : Fin (s₂ + e') → R) (i : Fin (s₂ + e')) :
    aeval (entries ((reparametrization T₀ ψ').map (aeval x))) (reparametrizedCoordinates T₀ ψ i) = x i := by
  rw [map_reparametrization]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [aeval_entries_reparametrizedCoordinates_castAdd]
    simp only [aeval_entries_matrix_map_aeval_coord, pullbackCoordinates, Fin.append_left]
    exact aeval_forward_comp_inverse ψ ψ' h1 _ i
  · rw [aeval_entries_reparametrizedCoordinates_natAdd, aeval_entries_matrix_map_aeval_coord, pullbackCoordinates, Fin.append_right]

end

section
variable {κ : Type u} [Field κ] {m : ℕ} {s s₂ e' : ℕ} (T₀ : UnipotentCoordinateTower κ m (s + e'))
  (hch : ∀ i, T₀.IsCharacter (T₀.ξ (Fin.castAdd e' i)))
  (ψ : Fin s₂ → MvPolynomial (Fin s) κ) (ψ' : Fin s → MvPolynomial (Fin s₂) κ)
  (h1 : ∀ i, aeval ψ' (ψ i) = X i) (h2 : ∀ i, aeval ψ (ψ' i) = X i)
  (hadd : ∀ (R : Type u) [CommRing R] [Algebra κ R] (y y' : Fin s → R) i,
    aeval (y + y') (ψ i) = aeval y (ψ i) + aeval y' (ψ i))

include hch h1 h2 hadd in
theorem exists_tower_coord_eq_reparametrizedCoordinates : ∃ T' : UnipotentCoordinateTower κ m (s₂ + e'),
    (∀ (R : Type u) [CommRing R] [Algebra κ R], T'.points R = T₀.points R) ∧ T'.ξ = reparametrizedCoordinates T₀ ψ := by
  have hz : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g g' : Matrix (Fin m) (Fin m) R),
      g ∈ T₀.points R → g' ∈ T₀.points R → ∀ i, aeval (entries (g * g')) (reparametrizedCoordinates T₀ ψ (Fin.castAdd e' i)) =
        aeval (entries g) (reparametrizedCoordinates T₀ ψ (Fin.castAdd e' i)) + aeval (entries g') (reparametrizedCoordinates T₀ ψ (Fin.castAdd e' i)) := by
    intro R _ _ g g' hg hg' i
    rw [aeval_entries_reparametrizedCoordinates_castAdd, aeval_entries_reparametrizedCoordinates_castAdd, aeval_entries_reparametrizedCoordinates_castAdd, ← hadd]
    congr 2
    funext l
    exact hch l R g hg g' hg'
  have hold : ∀ (R : Type u) [CommRing R] [Algebra κ R] (h : Matrix (Fin m) (Fin m) R),
      (∀ k, aeval (entries h) (reparametrizedCoordinates T₀ ψ (Fin.castAdd e' k)) = 0) →
        ∀ k, aeval (entries h) (T₀.ξ (Fin.castAdd e' k)) = 0 := by
    intro R _ _ h h0 k
    rw [← aeval_inverse_comp_forward ψ ψ' h2 (fun l => aeval (entries h) (T₀.ξ (Fin.castAdd e' l))) k]
    have : (fun l => aeval (fun l' => aeval (entries h) (T₀.ξ (Fin.castAdd e' l'))) (ψ l)) = (0 : Fin s₂ → R) := by
      funext l; rw [← aeval_entries_reparametrizedCoordinates_castAdd, h0]; rfl
    rw [this]
    exact aeval_zero_inverse_eq_zero ψ ψ' h2 hadd k
  have hpre : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T₀.points R, ∀ g' ∈ T₀.points R,
      ∀ i : Fin (s₂ + e'),
      (∀ l, l < i → aeval (entries g) (reparametrizedCoordinates T₀ ψ l) = 0 ∧ aeval (entries g') (reparametrizedCoordinates T₀ ψ l) = 0) →
      (∀ l, l < i → aeval (entries (g * g')) (reparametrizedCoordinates T₀ ψ l) = 0) ∧
        aeval (entries (g * g')) (reparametrizedCoordinates T₀ ψ i) = aeval (entries g) (reparametrizedCoordinates T₀ ψ i) + aeval (entries g') (reparametrizedCoordinates T₀ ψ i) := by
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
      have hz0 : ∀ k, aeval (entries g) (reparametrizedCoordinates T₀ ψ (Fin.castAdd e' k)) = 0 ∧
          aeval (entries g') (reparametrizedCoordinates T₀ ψ (Fin.castAdd e' k)) = 0 := fun k =>
        hi _ (by rw [Fin.lt_def]; simp; omega)
      have key := coord_mul_eq_add_of_forall_lt_eq_zero T₀ hg hg' (Fin.natAdd s j) (by
        intro l hl
        induction l using Fin.addCases with
        | left k => exact ⟨hold R g (fun k => (hz0 k).1) k, hold R g' (fun k => (hz0 k).2) k⟩
        | right j' =>
          have hj' : j' < j := by rw [Fin.lt_def] at hl ⊢; simpa using hl
          have := hi (Fin.natAdd s₂ j') (by rw [Fin.lt_def] at hj' ⊢; simpa using hj')
          rw [aeval_entries_reparametrizedCoordinates_natAdd, aeval_entries_reparametrizedCoordinates_natAdd] at this
          exact this)
      refine ⟨fun l hl => ?_, ?_⟩
      · induction l using Fin.addCases with
        | left k => rw [hz R g g' hg hg' k, (hz0 k).1, (hz0 k).2, add_zero]
        | right j' =>
          have hj' : j' < j := by rw [Fin.lt_def] at hl ⊢; simpa using hl
          rw [aeval_entries_reparametrizedCoordinates_natAdd]
          exact key.1 _ (by rw [Fin.lt_def] at hj' ⊢; simpa using hj')
      · rw [aeval_entries_reparametrizedCoordinates_natAdd, aeval_entries_reparametrizedCoordinates_natAdd, aeval_entries_reparametrizedCoordinates_natAdd]
        exact key.2
  have hReparametrizationMapAevalX : (reparametrization T₀ ψ').map (aeval X) = reparametrization T₀ ψ' := by
    ext a b; simp only [Matrix.map_apply, aeval_X_left_apply]
  have hy0 : pullbackCoordinates ψ' (0 : Fin (s₂ + e') → κ) = 0 := by
    funext i
    refine Fin.addCases (fun k => ?_) (fun j => ?_) i
    · rw [pullbackCoordinates, Fin.append_left]; exact aeval_zero_inverse_eq_zero ψ ψ' h2 hadd k
    · rw [pullbackCoordinates, Fin.append_right]; rfl
  obtain ⟨T', -, hξ, hIm⟩ := exists_unipotentCoordinateTower (reparametrization T₀ ψ') (reparametrizedCoordinates T₀ ψ) (fun R _ _ => T₀.points R)
    (by rw [reparametrization]; exact isLowerUnitriangular_map _ T₀.ut)
    (by rw [map_reparametrization, hy0]; exact matrix_map_aeval_zero T₀ κ)
    (fun i => by rw [← hReparametrizationMapAevalX, aeval_entries_reparametrizedCoordinates T₀ ψ ψ' h1])
    (fun R _ _ x => by rw [map_reparametrization]; exact matrix_map_aeval_mem_points T₀ _)
    (fun R _ _ g hg => by
      rw [map_reparametrization]
      conv_lhs => rw [eq_matrix_map_aeval_coord_of_mem_points T₀ hg]
      congr 3
      funext i
      refine Fin.addCases (fun k => ?_) (fun j => ?_) i
      · rw [pullbackCoordinates, Fin.append_left]
        simp only [aeval_entries_reparametrizedCoordinates_castAdd]
        exact (aeval_inverse_comp_forward ψ ψ' h2 (fun l => aeval (entries g) (T₀.ξ (Fin.castAdd e' l))) k).symm
      · rw [pullbackCoordinates, Fin.append_right, aeval_entries_reparametrizedCoordinates_natAdd])
    (fun R _ _ g hg g' hg' => mul_mem T₀ hg hg')
    (fun R _ _ g hg => by
      obtain ⟨h, hh, hgh, -⟩ := exists_inverse_mem_points T₀ hg
      exact ⟨h, hh, hgh⟩)
    hpre
  exact ⟨T', hIm, hξ⟩

end

end Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting
