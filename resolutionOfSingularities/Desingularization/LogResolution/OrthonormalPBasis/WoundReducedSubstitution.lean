import Desingularization.LogResolution.OrthonormalPBasis.CandidateCharacter
open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

variable {κ : Type u} [Field κ] {m n : ℕ}

theorem C_comp_algebraMap_separableClosure : (Polynomial.C.comp (algebraMap κ (SeparableClosure κ)) : κ →+* Polynomial (SeparableClosure κ)) =
    algebraMap κ (Polynomial (SeparableClosure κ)) := by
  rfl

theorem unipotentCoordinateTower_map_coeff_zero_eq_one (T : UnipotentCoordinateTower κ m n) (x0 : Fin n → Polynomial (SeparableClosure κ))
    (hx : ∀ i, (x0 i).coeff 0 = 0) : (T.S.map (aeval x0)).map (fun f => f.coeff 0) = 1 := by
  let ev0 : Polynomial (SeparableClosure κ) →ₐ[κ] SeparableClosure κ :=
    (Polynomial.aeval (0 : SeparableClosure κ)).restrictScalars κ
  have hev : ∀ f, ev0 f = f.coeff 0 := fun f => by
    simp only [ev0, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval,
      Polynomial.coeff_zero_eq_eval_zero]
  have e1 : (T.S.map (aeval x0)).map (fun f => f.coeff 0) =
      T.S.map (aeval (fun i => ev0 (x0 i))) := by
    ext a l
    simp only [Matrix.map_apply]
    rw [← hev, comp_aeval_apply]
  have e2 : (fun i => ev0 (x0 i)) = 0 := by
    funext i
    rw [hev, hx]
    rfl
  rw [e1, e2, unipotentCoordinateTower_matrix_map_zero]

theorem exists_reducedSubstitution_ne_zero_of_isWound {mo : MonomialOrder (Fin m)} {r : ℕ} {G : Fin r → MvPolynomial (Fin m) κ}
    {π : Fin r → Fin m →₀ ℕ} (h : IsReducedEchelon mo G π) {J : Set (MvPolynomial (Fin m) κ)}
    (hs : Submodule.span κ (Set.range G) = Submodule.span κ J) (T : UnipotentCoordinateTower κ m n) (hn : 0 < n)
    (hWd : IsWound J) : ∃ s, reducedSubstitution G π (MvPolynomial (Fin n) κ) T.S s ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  let i0 : Fin n := ⟨0, hn⟩
  let x0 : Fin n → Polynomial (SeparableClosure κ) := fun i => if i = i0 then Polynomial.X else 0
  have hstab : MemUnitriangularStabilizer (Polynomial.C.comp (algebraMap κ (SeparableClosure κ))) J
      (T.S.map (aeval x0)) := by
    rw [C_comp_algebraMap_separableClosure]
    refine (memUnitriangularStabilizer_iff_reducedSubstitution_eq_zero h hs (unipotentCoordinateTower_isLowerUnitriangular T x0)).2 fun s => ?_
    rw [reducedSubstitution_map, hall s, map_zero]
  have h1 := unipotentCoordinateTower_map_coeff_zero_eq_one T x0 fun i => by
    simp only [x0]
    split_ifs <;> simp
  have hγ := hWd _ hstab h1
  have hX : aeval (entries (T.S.map (aeval x0))) (T.ξ i0) = Polynomial.X := by
    rw [unipotentCoordinateTower_aeval_entries, T.retr, aeval_X]
    simp [x0]
  rw [hγ, ← unipotentCoordinateTower_matrix_map_zero T (Polynomial (SeparableClosure κ)), unipotentCoordinateTower_aeval_entries, T.retr, aeval_X] at hX
  exact Polynomial.X_ne_zero hX.symm

end Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution
