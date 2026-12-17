import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.IntegralTrace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

def LaurentTorsorTraceMemSpec (k : Type u) [CommRing k] : Prop :=
  ∀ (K K₂ : Type u) [Field K] [Field K₂] [Algebra k K] [FaithfulSMul k K] [Algebra K K₂] [Algebra k K₂]
    [IsScalarTower k K K₂]
    (A : Subalgebra k K) (m₁ m₂ : K) (r : ℕ) (T : K₂), Transcendental K T → IntermediateField.adjoin K {T} = ⊤ →
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → m₁ ∈ A → m₂ ∈ A → (∀ R ∈ spec A, (R : Set K) = spanIn R {m₂}) →
    ∀ R₂ ∈ spec (radiusTorsorChart A m₁ m₂ r T), IsUnitIn R₂ (algebraMap K K₂ m₁) → comapBase R₂ ∈ spec A

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.IntegralTrace
