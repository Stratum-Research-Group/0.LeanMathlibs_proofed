import Desingularization.CompleteValuedFields.LowerTriangularTransition
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

def subfieldAdjoin {E H : Type u} [Field E] [Field H] (S : E →+* H) {n : ℕ} (z : Fin n → H) : Subfield H :=
  Subfield.closure (Set.range S ∪ Set.range z)

section
variable {E : Type u} [NontriviallyNormedField E] [CompleteSpace E] [IsUltrametricDist E]
  {H : Type u} [NormedField H] [IsUltrametricDist H] (S : E →+* H) (hS : ∀ x, ‖S x‖ = ‖x‖)
  {n : ℕ} (z : Fin n → H)

include hS

lemma isClosed_and_isIntegral_subfieldAdjoin (hz : ∀ m, @IsIntegral E H _ _ S.toAlgebra (z m)) :
    IsClosed (subfieldAdjoin S z : Set H) ∧ ∀ y ∈ subfieldAdjoin S z, @IsIntegral E H _ _ S.toAlgebra y := by
  letI : Algebra E H := S.toAlgebra
  letI : NormedAlgebra E H :=
    { norm_smul_le := fun r x => by
        rw [Algebra.smul_def, norm_mul]; exact le_of_eq (by rw [RingHom.algebraMap_toAlgebra, hS]) }
  set K := IntermediateField.adjoin E (Set.range z)
  have hK : (K.toSubfield : Set H) = subfieldAdjoin S z := rfl
  have hint : ∀ x ∈ Set.range z, IsIntegral E x := by rintro _ ⟨m, rfl⟩; exact hz m
  haveI : FiniteDimensional E K := IntermediateField.finiteDimensional_adjoin hint
  haveI : Algebra.IsAlgebraic E K := IntermediateField.isAlgebraic_adjoin hint
  letI : NormedSpace E K :=
    { norm_smul_le := fun r x => by
        show ‖((r • x : K) : H)‖ ≤ ‖r‖ * ‖(x : H)‖
        rw [IntermediateField.coe_smul, Algebra.smul_def, norm_mul]
        exact le_of_eq (by rw [RingHom.algebraMap_toAlgebra, hS]) }
  haveI : CompleteSpace K := FiniteDimensional.complete E K
  refine ⟨?_, fun y hy => ?_⟩
  · rw [← hK]
    exact (completeSpace_coe_iff_isComplete.mp (by assumption)).isClosed
  · have := (Algebra.IsAlgebraic.isAlgebraic (R := E) (⟨y, hy⟩ : K)).isIntegral
    exact this.map (IsScalarTower.toAlgHom E K H)

lemma exists_isometric_lift_subfieldAdjoin {Q : Type u} [NormedField Q] [IsAlgClosed Q] (ξ : E →+* Q) (hξ : ∀ x, ‖ξ x‖ = ‖x‖)
    (hz : ∀ m, @IsIntegral E H _ _ S.toAlgebra (z m)) :
    ∃ σ : subfieldAdjoin S z →+* Q, (∀ y, ‖σ y‖ = ‖(y : H)‖) ∧
      ∀ x, σ ⟨S x, Subfield.subset_closure (Or.inl ⟨x, rfl⟩)⟩ = ξ x := by
  letI : Algebra E H := S.toAlgebra
  letI : Algebra E Q := ξ.toAlgebra
  set K := IntermediateField.adjoin E (Set.range z)
  have hint : ∀ x ∈ Set.range z, IsIntegral E x := by rintro _ ⟨m, rfl⟩; exact hz m
  haveI : Algebra.IsAlgebraic E K := IntermediateField.isAlgebraic_adjoin hint
  let σ₀ : K →ₐ[E] Q := IsAlgClosed.lift
  refine ⟨(σ₀ : K →+* Q), fun y => ?_, fun x => ?_⟩
  · let y' : K := ⟨y.1, y.2⟩
    show ‖σ₀ y'‖ = ‖(y' : H)‖
    have hy : IsIntegral E y' := (Algebra.IsAlgebraic.isAlgebraic (R := E) y').isIntegral
    have h1 : minpoly E (σ₀ y') = minpoly E (y' : H) := by
      rw [minpoly.algHom_eq σ₀ σ₀.toRingHom.injective, IntermediateField.minpoly_eq]
    exact norm_eq_of_minpoly_eq (K := E) (fun c => by rw [RingHom.algebraMap_toAlgebra, hS])
      (fun c => by rw [RingHom.algebraMap_toAlgebra, hξ]) _ _
      (hy.map (IsScalarTower.toAlgHom E K H)) h1
  · exact σ₀.commutes x

end

lemma isOrthonormalPBasis_map_isometry {K₁ K₂ : Type u} [NormedField K₁] [NormedField K₂] {p j : ℕ} (e : K₁ ≃+* K₂)
    (he : ∀ x, ‖e x‖ = ‖x‖) {u : Fin j → K₁} (hu : IsOrthonormalPBasis p u) : IsOrthonormalPBasis p fun m => e (u m) := by
  refine ⟨fun x => ?_, fun a J => ?_⟩
  · obtain ⟨a, ha⟩ := hu.1 (e.symm x)
    refine ⟨fun I => e (a I), ?_⟩
    have := congrArg e ha
    rw [e.apply_symm_apply] at this
    rw [this, map_sum]; simp [map_mul, map_prod, map_pow]
  · have h := hu.2 (fun I => e.symm (a I)) J
    have e1 : ∑ I, (∏ m, e (u m) ^ (I m : ℕ)) * a I ^ p =
        e (∑ I, (∏ m, u m ^ (I m : ℕ)) * e.symm (a I) ^ p) := by
      simp [map_sum, map_mul, map_prod, map_pow]
    refine ⟨?_, fun m => by rw [he]; exact h.2 m⟩
    rw [e1, he]
    have := h.1
    rwa [← he (e.symm (a J)), e.apply_symm_apply] at this

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents
