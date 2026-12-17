import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.DegreeZeroNormalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PrincipalSncFrame end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PrincipalSncFrame
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PrincipalSncFrame
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsFrameOfGradedSncDomain (kb : Type u) [Field kb] : ExistsFrameOfGradedSncDomain kb := by
  intro D _ _ _ n 𝒟 _ g d p hft hp hp0 hgd hg0 hsnc hS2
  have hc : ToricExtension.IsNormalAffineChart (chartRing kb D) := isNormalAffineChart_chartRing hft (isIntegrallyClosed_of_isRegularLocalRing fun Q hQ => (@hsnc Q hQ).1)
  let Fb : EquivariantBoundaryVariety kb (FractionRing D) n :=
    { X := spec (chartRing kb D)
      G := grading 𝒟
      π := principalIdealSheaf g
      var := isNormalVariety_spec_chartRing hc
      inv := isCoveredByHomogeneousCharts_spec_chartRing 𝒟 hc
      idl := isCoherentIdeal_principalIdealSheaf g hg0 hc
      πinv := isHomogeneousIdeal_principalIdealSheaf 𝒟 g hgd hc
      reg := fun R hR _ => by
        obtain ⟨C, -⟩ := (isStrictNormalCrossingsPrincipal_of_mem_spec g hsnc hR).1
        exact ⟨C⟩
      p := p
      p_prime := hp
      p_nonunit := by rw [hp0]; exact not_isUnit_zero
      pπ := fun R _ => by
        have h0 : ((p : ℕ) : FractionRing D) = 0 := by
          rw [← map_natCast (algebraMap kb (FractionRing D)), hp0, map_zero]
        rw [h0]
        exact Submodule.zero_mem _
      πdeg0 := fun R hR => exists_isNormalAffineChart_spanIn_degree_zero 𝒟 g hgd hS2 hc hR }
  refine ⟨FractionRing D, inferInstance, inferInstance, inferInstance, Fb, chartRing kb D, equivChartRing kb D, hc, rfl, rfl,
    ?_, ?_, ?_, ?_⟩
  · intro R hR
    have hs := isStrictNormalCrossingsPrincipal_of_mem_spec g hsnc hR
    have hpl : pullback Fb.X Fb.π R = principalIdealSheaf g R := pullback_principalIdealSheaf g hR
    unfold IsStrictNormalCrossingsPrincipal IsSncAt at hs ⊢
    rw [hpl]
    exact hs
  · intro R hR
    exact pullback_principalIdealSheaf g hR
  · intro l x hx
    exact algebraMap_mem_piece 𝒟 hx
  · intro hg
    exact exists_mem_spec_one_not_mem_pullback_of_not_isUnit g hg

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
