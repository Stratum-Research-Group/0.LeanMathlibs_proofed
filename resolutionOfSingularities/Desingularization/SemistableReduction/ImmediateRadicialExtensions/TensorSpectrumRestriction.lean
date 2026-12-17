import Desingularization.SemistableReduction.ImmediateRadicialExtensions.CompleteAlgClosedConnectedness

open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
variable (p : ℕ)

noncomputable def restrictTensor (C B K N' : Type u) [Field C] [Field B] [Field K] [Field N'] [Algebra C B]
    [Algebra C K] [Algebra B K] [IsScalarTower C B K] [Algebra C N'] (y : K ⊗[C] N' → ℝ) :
    B ⊗[C] N' → ℝ := fun z =>
  y (Algebra.TensorProduct.map (IsScalarTower.toAlgHom C B K) (AlgHom.id C N') z)

def RestrictionOpenOfSeparable : Prop :=
  ∀ (C B K N' : Type u) [NormedField C] [NormedField B] [NormedField K] [NormedField N']
    [IsUltrametricDist B] [IsUltrametricDist K] [IsUltrametricDist N'] [NormedAlgebra C B]
    [NormedAlgebra C K] [NormedAlgebra B K] [IsScalarTower C B K] [NormedAlgebra C N'] [CompleteSpace B]
    [FiniteDimensional B K] [Algebra.IsSeparable B K], (∃ c : B, c ≠ 0 ∧ ‖c‖ < 1) →
    ∀ y₀ ∈ tensorSpectrum C K N', ∀ W : Set (K ⊗[C] N' → ℝ), IsOpen W → y₀ ∈ W →
      ∃ U : Set (B ⊗[C] N' → ℝ), IsOpen U ∧ restrictTensor C B K N' y₀ ∈ U ∧
        ∀ x ∈ U ∩ tensorSpectrum C B N', ∃ y ∈ W ∩ tensorSpectrum C K N', restrictTensor C B K N' y = x

def UniquePointOverMax : Prop :=
  ∀ (C B K N' : Type u) [NormedField C] [NormedField B] [NormedField K] [NormedField N']
    [IsUltrametricDist B] [IsUltrametricDist K] [IsUltrametricDist N'] [NormedAlgebra C B]
    [NormedAlgebra C K] [NormedAlgebra B K] [IsScalarTower C B K] [NormedAlgebra C N'] [CompleteSpace B]
    [FiniteDimensional B K], IsCompleteAlgClosedBase p C → Desingularization.AbsorbingWords.SphericallyComplete C →
    ∀ η ∈ tensorSpectrum C B N', (∀ x ∈ tensorSpectrum C B N', ∀ z, x z ≤ η z) →
      ∀ y₁ ∈ tensorSpectrum C K N', ∀ y₂ ∈ tensorSpectrum C K N', restrictTensor C B K N' y₁ = η → restrictTensor C B K N' y₂ = η → y₁ = y₂

end Desingularization.SemistableReduction.AlgClosedValuedFields
