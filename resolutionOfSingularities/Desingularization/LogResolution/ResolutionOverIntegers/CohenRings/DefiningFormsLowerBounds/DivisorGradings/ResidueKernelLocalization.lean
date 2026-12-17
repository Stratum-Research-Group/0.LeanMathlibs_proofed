import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ResidueKernelUniqueness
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
variable (Λ : Type u) [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] (p : ℕ) [Fact p.Prime] {e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SliceResidueIsomorphism.point_eq_localizationAtResidueKernel (D : DivisorConstructionData.{u} Λ p e t) (X : TorsorPointExtension.GenericTorsorPoint D) :
    X.ξ = localizationAtResidueKernel D.xm.η D.Tp D.xm.ρ (D.XT.T D.j) D.isRadiusTorsorFrame.1 := by
  have hB := chartAxioms_of_isNoetherianRing Λ
  obtain ⟨-, hic, hfr⟩ := genericPoint_isLocal_isIntegrallyClosed_isFractionField Λ p D
  haveI := hic
  have hm := X.ξmem
  rw [D.isRadiusTorsorFrame.2.2.1] at hm
  obtain ⟨A, m₁, m₂, hTorsorChart, hsp⟩ := hm
  exact eq_localizationAtResidueKernel D.xm.η D.Tp D.xm.ρ (D.XT.T D.j) D.isRadiusTorsorFrame.1 hB hfr D.isRadiusTorsorFrame.2.1 (D.XT.isRadiusTorsorFrame D.j).1 D.xm.ker X.ξ hsp
    (D.isRadiusTorsorFrame.2.2.2.2.2.2.2 A m₁ m₂ hTorsorChart X.ξ hsp) X.ξover X.ξT X.ξgen

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SliceResidueIsomorphism.exists_surjective_residueMap_point (D : DivisorConstructionData.{u} Λ p e t) (X : TorsorPointExtension.GenericTorsorPoint D) :
    ∃ σ : X.ξ →ₐ[Λ] D.XT.KT (D.j + 1), Function.Surjective σ ∧
      (∀ x, σ x = 0 ↔ ¬ IsUnitIn X.ξ (x : D.Hp.K)) ∧
      (∀ (z : D.xm.η) (x : X.ξ), (x : D.Hp.K) = algebraMap D.H.K D.Hp.K z →
        σ x = algebraMap (D.XT.KT D.j) (D.XT.KT (D.j + 1)) (D.xm.ρ z)) ∧
      ∀ x : X.ξ, (x : D.Hp.K) = D.Tp → σ x = D.XT.T D.j := by
  have heq := point_eq_localizationAtResidueKernel Λ p D X
  have hU : ∀ y : D.Hp.K, IsUnitIn X.ξ y ↔ IsUnitIn (localizationAtResidueKernel D.xm.η D.Tp D.xm.ρ (D.XT.T D.j) D.isRadiusTorsorFrame.1) y := by
    intro y
    rw [heq]
  let e := Subalgebra.equivOfEq _ _ heq
  refine ⟨(residueAlgHom D.xm.η D.Tp D.xm.ρ (D.XT.T D.j) D.isRadiusTorsorFrame.1).comp e.toAlgHom, ?_, fun x => ?_,
    fun z x hx => ?_, fun x hx => ?_⟩
  · intro w
    obtain ⟨y, hy⟩ := residueAlgHom_surjective D.xm.η D.Tp D.xm.ρ (D.XT.T D.j) D.isRadiusTorsorFrame.1 D.xm.surj (D.XT.isRadiusTorsorFrame D.j).2.1 w
    exact ⟨e.symm y, by simp [hy]⟩
  · rw [hU]
    exact residueAlgHom_eq_zero_iff D.xm.η D.Tp D.xm.ρ (D.XT.T D.j) D.isRadiusTorsorFrame.1 (e x)
  · exact residueAlgHom_algebraMap D.xm.η D.Tp D.xm.ρ (D.XT.T D.j) D.isRadiusTorsorFrame.1 z (e x) hx
  · exact residueAlgHom_T D.xm.η D.Tp D.xm.ρ (D.XT.T D.j) D.isRadiusTorsorFrame.1 (e x) hx

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SliceResidueIsomorphism
