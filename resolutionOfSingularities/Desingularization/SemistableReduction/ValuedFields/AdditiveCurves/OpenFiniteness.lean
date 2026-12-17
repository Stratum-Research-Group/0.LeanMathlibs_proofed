import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.GeometricConnectedness
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
variable (p : ℕ)

noncomputable def residueInvariant (C B K N' : Type u) [Field C] [Field B] [Field K] [Field N'] [Algebra C B]
    [Algebra C K] [Algebra B K] [IsScalarTower C B K] [Algebra C N'] (y : K ⊗[C] N' → ℝ) :
    B ⊗[C] N' → ℝ := fun z =>
  y (Algebra.TensorProduct.map (IsScalarTower.toAlgHom C B K) (AlgHom.id C N') z)

def OpenFinitenessCondition : Prop :=
  ∀ (C B K N' : Type u) [NormedField C] [NormedField B] [NormedField K] [NormedField N']
    [IsUltrametricDist B] [IsUltrametricDist K] [IsUltrametricDist N'] [NormedAlgebra C B]
    [NormedAlgebra C K] [NormedAlgebra B K] [IsScalarTower C B K] [NormedAlgebra C N'] [CompleteSpace B]
    [FiniteDimensional B K] [Algebra.IsSeparable B K], (∃ c : B, c ≠ 0 ∧ ‖c‖ < 1) →
    ∀ y₀ ∈ specPair C K N', ∀ W : Set (K ⊗[C] N' → ℝ), IsOpen W → y₀ ∈ W →
      ∃ U : Set (B ⊗[C] N' → ℝ), IsOpen U ∧ residueInvariant C B K N' y₀ ∈ U ∧
        ∀ x ∈ U ∩ specPair C B N', ∃ y ∈ W ∩ specPair C K N', residueInvariant C B K N' y = x

def onePoint : Prop :=
  ∀ (C B K N' : Type u) [NormedField C] [NormedField B] [NormedField K] [NormedField N']
    [IsUltrametricDist B] [IsUltrametricDist K] [IsUltrametricDist N'] [NormedAlgebra C B]
    [NormedAlgebra C K] [NormedAlgebra B K] [IsScalarTower C B K] [NormedAlgebra C N'] [CompleteSpace B]
    [FiniteDimensional B K], BaseData p C → Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete C →
    ∀ η ∈ specPair C B N', (∀ x ∈ specPair C B N', ∀ z, x z ≤ η z) →
      ∀ y₁ ∈ specPair C K N', ∀ y₂ ∈ specPair C K N', residueInvariant C B K N' y₁ = η → residueInvariant C B K N' y₂ = η → y₁ = y₂

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
