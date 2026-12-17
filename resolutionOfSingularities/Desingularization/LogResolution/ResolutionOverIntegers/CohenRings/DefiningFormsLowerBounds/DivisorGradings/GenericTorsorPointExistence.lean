import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ResidueKernelChartPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorsorGenericPointExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SliceResidueIsomorphism
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Polynomial Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] {e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SliceResidueIsomorphism.genericPoint_isLocal_isIntegrallyClosed_isFractionField [IsDomain Λ] [IsNoetherianRing Λ] (D : DivisorConstructionData.{u} Λ p e t) :
    IsLocalSubalgebra D.xm.η ∧ IsIntegrallyClosed D.xm.η ∧ (∀ x : D.H.K, ∃ a ∈ D.xm.η, ∃ b ∈ D.xm.η, b ≠ 0 ∧ x = a / b) := by
  obtain ⟨normalChart, hA0c, hηA0, -⟩ := exists_isNormalAffineChart_mem_spec D.H.F.var D.xm.mem
  have hpt := (chartAxioms_of_isNoetherianRing Λ).pt ⟨normalChart, hA0c, hηA0⟩
  exact ⟨hpt.1, hpt.2.2.2.2.2.1, hpt.2.2.1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SliceResidueIsomorphism.genericTorsorPointExists (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (s : Fin e → Λ) (φ : Λ →+* Λ) :
    GenericTorsorPointExists Λ p κ red s t φ := by
  intro hW D
  haveI := hW.isNoetherianRing_of_frobeniusLiftBase
  haveI := hW.isDomain
  have hB := chartAxioms_of_isNoetherianRing Λ
  have hG := gradingProperties_of_chartAxioms (k := Λ) hB
  obtain ⟨hloc, hic, hfr⟩ := genericPoint_isLocal_isIntegrallyClosed_isFractionField Λ p D
  haveI := hic
  obtain ⟨A, hA, hAinv, hηA, hAX, S, hSA, hS0, hπS⟩ := D.H.F.πdeg0 D.xm.η D.xm.mem
  have hAη := (hB.spec_iff.1 hηA).2.1
  have h1 : (1 : D.H.K) ∈ spanIn D.xm.η S := by
    rw [← hπS _ hηA]
    exact D.xm.off
  obtain ⟨s, hsS, hsu⟩ : ∃ s ∈ S, IsUnitIn D.xm.η s := by
    by_contra h
    push Not at h
    have hsub : spanIn D.xm.η S ⊆ nonUnitsIn D.xm.η := by
      rw [← hB.nonU_add hloc]
      exact Submodule.span_mono fun x hx => ⟨hAη (hSA hx), h x hx⟩
    exact (hsub h1).2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  have hsA := hSA hsS
  obtain ⟨hA'c, hspec⟩ := hB.away_chart hA hsA hsu.2.1
  have hA'inv : D.H.F.G.IsHomogeneous (away A s) := hG.adjoin hAinv (by
    rintro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact ⟨-0, D.H.F.G.inv 0 s (hS0 s hsS)⟩)
  have hηA' : D.xm.η ∈ spec (away A s) := by
    rw [hspec]
    exact ⟨hηA, hsu⟩
  have hRadiusTorsorChartData : IsRadiusTorsorChartData D.H.F.G D.H.F.X D.H.F.π unitIdeal (away A s) 1 1 := by
    refine ⟨hA'c, hA'inv, ?_, one_mem _, one_mem _, ⟨0, D.H.F.G.one⟩, ⟨0, D.H.F.G.one⟩, fun R hR => ?_⟩
    · rw [hspec]
      exact fun R hR => hAX hR.1
    · rw [hspec] at hR
      have hAR := (hB.spec_iff.1 hR.1).2.1
      refine ⟨?_, by rw [Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue.spanIn_singleton_one]; rfl⟩
      rw [hπS R hR.1]
      show (Submodule.span R S : Set D.H.K) = Submodule.span R ({1} : Set D.H.K)
      congr 1
      apply le_antisymm
      · refine Submodule.span_le.2 fun x hx => ?_
        show x ∈ spanIn R {1}
        rw [Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue.spanIn_singleton_one]
        exact hAR (hSA hx)
      · refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_)
        have : (1 : D.H.K) = (⟨s⁻¹, hR.2.2.2⟩ : R) • s := by
          rw [Subalgebra.smul_def, smul_eq_mul]
          exact (inv_mul_cancel₀ hR.2.2.1).symm
        rw [SetLike.mem_coe, this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hsS)
  have hT := D.isRadiusTorsorFrame.1
  have hK' := D.isRadiusTorsorFrame.2.1
  have hT₁ := (D.XT.isRadiusTorsorFrame D.j).1
  have hmem : localizationAtResidueKernel D.xm.η D.Tp D.xm.ρ (D.XT.T D.j) hT ∈ D.Hp.F.X := by
    rw [D.isRadiusTorsorFrame.2.2.1]
    exact ⟨away A s, 1, 1, hRadiusTorsorChartData, localizationAtResidueKernel_mem_spec_radiusTorsorChart D.xm.η D.Tp D.xm.ρ (D.XT.T D.j) hT hB hfr hK' hT₁ hηA' D.S.radiusExponent
      (by unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.radiusExponent; omega)⟩
  have hover := comapBase_localizationAtResidueKernel D.xm.η D.Tp D.xm.ρ (D.XT.T D.j) hT D.xm.ker hT₁
  refine ⟨⟨_, hmem, ?_, hover, isUnitIn_localizationAtResidueKernel_T D.xm.η D.Tp D.xm.ρ (D.XT.T D.j) hT hT₁,
    nonUnitsIn_localizationAtResidueKernel D.xm.η D.Tp D.xm.ρ (D.XT.T D.j) hT hB D.xm.ker hT₁⟩⟩
  rw [D.isRadiusTorsorFrame.2.2.2.1 _ hmem, ← map_one (algebraMap D.H.K D.Hp.K)]
  apply Submodule.subset_span
  refine ⟨1, ⟨D.xm.η, D.xm.mem, by rw [hover]; exact ⟨le_rfl, subset_rfl⟩, ?_⟩, rfl⟩
  exact Submodule.subset_span ⟨D.xm.η, D.xm.mem, ⟨le_rfl, subset_rfl⟩, D.xm.off⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SliceResidueIsomorphism
