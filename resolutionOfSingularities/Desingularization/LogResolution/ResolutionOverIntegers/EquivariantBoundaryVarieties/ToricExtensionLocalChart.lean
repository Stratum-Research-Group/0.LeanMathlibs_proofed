import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

def toricExtensionLocalChart (R : Subalgebra k K) (g : K) (c₀ : ℕ) (μ : K') : Subalgebra k K' :=
  normalization (Algebra.adjoin k (((mapToExtensionField (K' := K') R : Subalgebra k K') : Set K') ∪ {μ, algebraMap K K' g ^ c₀ / μ}))
end

variable (k : Type u) [CommRing k]

def ToricExtensionBlowupPointMemChart : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (c₀ : ℕ),
  0 < c₀ → ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (μ : K'),
  Transcendental K μ → IntermediateField.adjoin K {μ} = ⊤ → ∀ J, F.IsAdmissibleIdeal F.X J →
  ∀ R ∈ normalizedBlowup F.X J, ∀ g : K, pullback F.X F.π R = spanIn R {g} →
  ∀ R' ∈ normalizedBlowup (cube F.X F.π c₀ μ) (pullToExtension F.X J), Dominates (comapBase R') R →
    IsChartPoint R ∧ R' ∈ spec (toricExtensionLocalChart R g c₀ μ) ∧
      pullback (cube F.X F.π c₀ μ) (pullToExtension F.X F.π) R' = spanIn R' {algebraMap K K' g}

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
