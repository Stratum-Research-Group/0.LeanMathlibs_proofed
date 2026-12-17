import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.HomogeneousChartUnion
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace HomogeneousChartUnion

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]

theorem pullToExtension_eq_spanIn_image {X : PointSpace Λ K} (hX : IsNormalVariety X) {A : Subalgebra Λ K} (hAX : spec A ⊆ X)
    {B : Subalgebra Λ K₂} (hAB : ∀ a ∈ A, algebraMap K K₂ a ∈ B) {R' : Subalgebra Λ K₂} (hR' : R' ∈ spec B)
    (J : IdealSheaf Λ K) : ∃ R₀ ∈ spec A, Dominates (comapBase (K := K) R') R₀ ∧
      pullToExtension X J R' = spanIn R' ((algebraMap K K₂) '' J R₀) := by
  obtain ⟨P, hP, rfl⟩ := hR'
  have := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.isLocalRing_localizationAt hP
  obtain ⟨R₀, hR₀, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.exists_dominates_comapBase_localizationAt hAB hP
  refine ⟨R₀, hR₀, hd, ?_⟩
  unfold pullToExtension
  congr 2
  ext f
  constructor
  · rintro ⟨R, hR, hdR, hf⟩
    rwa [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.eq_of_dominates_comapBase hX hR (hAX hR₀) hdR hd] at hf
  · intro hf
    exact ⟨R₀, hAX hR₀, hd, hf⟩

theorem algebraMap_mem_radiusTorsorChart {A : Subalgebra Λ K} {m₁ m₂ : K} {r : ℕ} {T : K₂} {a : K} (ha : a ∈ A) :
    algebraMap K K₂ a ∈ radiusTorsorChart A m₁ m₂ r T :=
  RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r T ⟨a, ha, rfl⟩

end

end HomogeneousChartUnion
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
