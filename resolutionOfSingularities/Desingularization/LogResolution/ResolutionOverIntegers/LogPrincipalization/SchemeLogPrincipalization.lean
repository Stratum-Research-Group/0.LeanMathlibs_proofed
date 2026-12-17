import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace CosupportCongruence
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem normalizedBlowup_congr {W : PointSpace k K} {J J' : IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R) : normalizedBlowup W J = normalizedBlowup W J' := by
  ext R'
  simp only [normalizedBlowup]
  constructor
  · rintro ⟨R, hR, rest⟩
    exact ⟨R, hR, by rwa [← h R hR]⟩
  · rintro ⟨R, hR, rest⟩
    exact ⟨R, hR, by rwa [h R hR]⟩

theorem isCosupportedIn_congr {W : PointSpace k K} {J J' π : IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R) (hc : IsCosupportedIn W J π) :
    IsCosupportedIn W J' π := fun R hR => by rw [← h R hR]; exact hc R hR
end CosupportCongruence

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
