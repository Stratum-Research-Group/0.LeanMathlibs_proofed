import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.GradedChartRing
import Desingularization.LogResolution.FunctionFieldModels.RegularIsNormal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {kb : Type u} [Field kb] {D : Type u} [CommRing D] [IsDomain D] [Algebra kb D] {n : ℕ}
  (𝒟 : (Fin n → ℤ) → Submodule kb D) [GradedAlgebra 𝒟]

theorem isIntegrallyClosed_of_isRegularLocalRing (hreg : ∀ (Q : Ideal D) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) :
    IsIntegrallyClosed D :=
  IsIntegrallyClosed.of_localization_maximal fun p _ _ => by
    have := hreg p
    exact Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing _

theorem algebraMap_equivChartRing_symm (y : chartRing kb D) :
    algebraMap D (FractionRing D) ((equivChartRing kb D).symm y) = (y : FractionRing D) := by
  rw [← equivChartRing_apply (kb := kb), AlgEquiv.apply_symm_apply]

theorem isIntegral_of_isIntegral_chartRing {x : FractionRing D} (hx : IsIntegral (chartRing kb D) x) : IsIntegral D x := by
  obtain ⟨p, hpm, hp⟩ := hx
  refine ⟨p.map ((equivChartRing kb D).symm : chartRing kb D →+* D), hpm.map _, ?_⟩
  have key : (algebraMap D (FractionRing D)).comp ((equivChartRing kb D).symm : chartRing kb D →+* D) =
      algebraMap (chartRing kb D) (FractionRing D) :=
    RingHom.ext fun y => algebraMap_equivChartRing_symm y
  rw [Polynomial.eval₂_map, key]
  exact hp

theorem isNormalAffineChart_chartRing (hft : Algebra.FiniteType kb D) (hic : IsIntegrallyClosed D) : ToricExtension.IsNormalAffineChart (chartRing kb D) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := hft.out.map (toFractionField kb D)
    rwa [Algebra.map_top] at h
  · intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D) x
    exact ⟨algebraMap D (FractionRing D) a, algebraMap_mem_chartRing a, algebraMap D (FractionRing D) b,
      algebraMap_mem_chartRing b, algebraMap_ne_zero (nonZeroDivisors.ne_zero hb), rfl⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := D) (K := FractionRing D)).1 (isIntegral_of_isIntegral_chartRing hx)
    exact algebraMap_mem_chartRing y

theorem isNormalVariety_spec_chartRing (hc : ToricExtension.IsNormalAffineChart (chartRing kb D)) : IsNormalVariety (spec (chartRing kb D)) :=
  (varietyProperties_of_gradingProperties kb (chartAxioms_of_isNoetherianRing kb) (gradingProperties_of_chartAxioms kb (chartAxioms_of_isNoetherianRing kb))).spec_var hc

noncomputable def principalIdealSheaf (g : D) : IdealSheaf kb (FractionRing D) := fun R => spanIn R {algebraMap D (FractionRing D) g}

theorem isCoherentIdeal_principalIdealSheaf (g : D) (hg : g ≠ 0) (hc : ToricExtension.IsNormalAffineChart (chartRing kb D)) : IsCoherentIdeal (spec (chartRing kb D)) (principalIdealSheaf g) :=
  CoherentIdeal.isCoherentIdeal_of_locally_generated (chartAxioms_of_isNoetherianRing kb) (gradingProperties_of_chartAxioms kb (chartAxioms_of_isNoetherianRing kb)) (varietyProperties_of_gradingProperties kb (chartAxioms_of_isNoetherianRing kb) (gradingProperties_of_chartAxioms kb (chartAxioms_of_isNoetherianRing kb)))
    fun R hR => ⟨chartRing kb D, {algebraMap D (FractionRing D) g}, hc, hR,
      ⟨by simpa using algebraMap_mem_chartRing g, fun _ _ => rfl⟩,
      algebraMap D (FractionRing D) g, rfl, algebraMap_ne_zero hg⟩

theorem isHomogeneousIdeal_principalIdealSheaf (g : D) {d : Fin n → ℤ} (hgd : g ∈ 𝒟 d) (hc : ToricExtension.IsNormalAffineChart (chartRing kb D)) :
    (grading 𝒟).IsHomogeneousIdeal (spec (chartRing kb D)) (principalIdealSheaf g) :=
  CoherentIdeal.isHomogeneousIdeal_of_locally_homogeneous_generators (chartAxioms_of_isNoetherianRing kb) (gradingProperties_of_chartAxioms kb (chartAxioms_of_isNoetherianRing kb)) (varietyProperties_of_gradingProperties kb (chartAxioms_of_isNoetherianRing kb) (gradingProperties_of_chartAxioms kb (chartAxioms_of_isNoetherianRing kb)))
    fun R hR => ⟨chartRing kb D, {algebraMap D (FractionRing D) g}, hc, isHomogeneous_chartRing 𝒟, hR,
      ⟨by simpa using algebraMap_mem_chartRing g, fun _ _ => rfl⟩,
      fun f hf => ⟨d, by rw [Set.mem_singleton_iff.1 hf]; exact algebraMap_mem_piece 𝒟 hgd⟩⟩

theorem isCoveredByHomogeneousCharts_spec_chartRing (hc : ToricExtension.IsNormalAffineChart (chartRing kb D)) : (grading 𝒟).IsCoveredByHomogeneousCharts (spec (chartRing kb D)) :=
  fun _ hR => ⟨chartRing kb D, hc, isHomogeneous_chartRing 𝒟, hR, le_rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing
