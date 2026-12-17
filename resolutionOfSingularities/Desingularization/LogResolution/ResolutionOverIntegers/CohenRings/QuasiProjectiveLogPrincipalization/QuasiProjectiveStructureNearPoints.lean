import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.LogPrincipalizationAllBases
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationOfStructures
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k : Type u} [CommRing k] {KY : Type u} [Field KY] [Algebra k KY]

theorem boundaryContainsParameters_of_isHyperplaneCoordinateIdealWith {p : ℕ} {m : ℕ} {t : Fin m → k} {FY : EquivariantBoundaryVariety k KY 0} {N : ℕ} {sY : Fin (N + 1) → KY}
    {nn : IdealSheaf k KY} (ha : IsOpenBirationalProjectiveEmbedding FY N sY) (h : IsHyperplaneCoordinateIdealWith p t FY N sY nn) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FY t := by
  intro R hR i
  obtain ⟨-, -, hsub, b, hb⟩ := h
  obtain ⟨a, haR⟩ := Set.mem_iUnion.1 (ha.2.1.1 hR)
  apply hsub R hR
  rw [hb a R hR haR]
  exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem quasiProjectiveLogPrincipalization_of_hasStructureNearEveryPoint (hC : QuasiProjectiveHasStructureNearEveryPoint Λ p κ red s t φ) (hE : LogPrincipalizationNearBoundaryOfStructures Λ p κ red s t φ) : QuasiProjectiveLogPrincipalization Λ p κ red s t φ := by
  intro hB K _ _ _ F hQP l I hI
  obtain ⟨J, hJ, hR⟩ := hE hB K F hQP (hC hB K F hQP) l I hI
  refine ⟨J, hJ, fun R hR' => ⟨?_, (hR R hR').2⟩⟩
  by_cases h1 : (1 : K) ∈ pullback F.X F.π R
  · exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LogCoordinates.isStrictNormalCrossingsPrincipal_of_one_mem_pullback F.toEquivariantBoundaryVariety hJ.1 hJ.2.2 hR' h1
  · exact (hR R hR').1 h1

theorem quasiProjectiveHasStructureNearEveryPoint_of_sameCharts (hE : ExistsAmbientEmbeddingSameCharts Λ p κ red s t φ) (hA : ExistsSncStructureNearOfHyperplaneIdealWith Λ p κ red s t φ) (hB : ExistsSncStructureNearOfClosedEmbedding Λ p κ red s t φ)
    (hL : NormSphereLiftsAlongClosedEmbedding Λ) : QuasiProjectiveHasStructureNearEveryPoint Λ p κ red s t φ := by
  intro hD K _ _ _ F hQ w hw
  obtain ⟨KY, _, _, _, FY, hFYp, N, sY, hAmb, e, nn, hnn, hpos⟩ := hE hD K F hQ w hw
  obtain ⟨wY, hwY, hov⟩ := hL K KY F.toEquivariantBoundaryVariety FY e w hw
  exact hB hD K KY F FY hFYp (boundaryContainsParameters_of_isHyperplaneCoordinateIdealWith hAmb hnn) hQ ⟨N, sY, hAmb⟩ e w hw wY hov
    (hA hD KY FY hFYp N sY hAmb nn hnn wY hwY (hpos wY hwY hov))
end

section
variable {k : Type u} [CommRing k] {KY : Type u} [Field KY] [Algebra k KY]

theorem isOpenInProjectiveSpace_of_isOpenBirationalProjectiveEmbedding {FY : EquivariantBoundaryVariety k KY 0} {N : ℕ} {sY : Fin (N + 1) → KY} (h : IsOpenBirationalProjectiveEmbedding FY N sY) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsOpenInProjectiveSpace FY :=
  ⟨N, sY, h⟩

theorem isHyperplaneCoordinateIdeal_of_isHyperplaneCoordinateIdealWith (p : ℕ) {m : ℕ} (t : Fin m → k) {FY : EquivariantBoundaryVariety k KY 0} {N : ℕ} {sY : Fin (N + 1) → KY} {nn : IdealSheaf k KY}
    (ha : IsOpenBirationalProjectiveEmbedding FY N sY) (h : IsHyperplaneCoordinateIdealWith p t FY N sY nn) : IsHyperplaneCoordinateIdeal p t FY nn := by
  obtain ⟨h1, h2, h3, b, h4⟩ := h
  exact ⟨h1, h2, h3, N, sY, b, ha.1, ha.2.1, ha.2.2.1, h4⟩
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem existsSncStructureNearOfHyperplaneIdealWith_of_hyperplaneIdeal (h : ExistsSncStructureNearOfHyperplaneIdeal Λ p κ red s t φ) : ExistsSncStructureNearOfHyperplaneIdealWith Λ p κ red s t φ :=
  fun hD KY _ _ _ FY hp N sY ha nn hnn w hw hi => h hD KY FY hp (isOpenInProjectiveSpace_of_isOpenBirationalProjectiveEmbedding ha) nn (isHyperplaneCoordinateIdeal_of_isHyperplaneCoordinateIdealWith p t ha hnn) w hw hi
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
