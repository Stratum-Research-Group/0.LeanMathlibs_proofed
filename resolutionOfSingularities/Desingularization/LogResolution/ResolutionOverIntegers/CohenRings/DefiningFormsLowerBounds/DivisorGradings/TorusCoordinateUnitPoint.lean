import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftsOffBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorsorCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointPushforward
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorsorDataChartPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LevelResidueMaps
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PolynomialFractionRingChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtensionInvariantCover
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.GaussExtensionCover end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.GaussExtensionCover

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor  Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.GaussExtensionCover Polynomial
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsNoetherianRing Λ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.point_le_of_isUnitIn_torusCoordinate {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t} (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S) (j : ℕ) (w' : LocalSeminorm Λ (XT.KT (j + 1))) (w'' : LocalSeminorm Λ (XT.KT j))
    (hw' : w'.R ∈ (XT.FX (j + 1)).X) (hw'' : w''.R ∈ (XT.FX j).X) (hres : w'.RestrictsTo w'')
    (hTu : IsUnitIn w'.R (XT.T j)) :
    w'.R ≤ polynomialFractionRing w'' (XT.T j) (evalAtT w'' (XT.T j)) w'.R (XT.isRadiusTorsorFrame j).1 := by
  have hb : ChartAxioms Λ := chartAxioms_of_isNoetherianRing Λ
  obtain ⟨hIL, -, -, -, hFr, hIC, -⟩ := hb.pt (isChartPoint_of_mem_of_isNormalVariety (XT.FX j).var hw'')
  haveI : IsLocalRing w''.R := hb.loc_iff.1 hIL
  haveI := hFr
  haveI := hIC
  have hTr : IsUnitIn w'.R (XT.T j ^ S.radiusExponent) := by
    induction S.radiusExponent with
    | zero => simp only [pow_zero]; exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
    | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih hTu
  obtain ⟨A, m₁, m₂, hTorsorChart, hspec, hm₁0, hm₂U, -, himp⟩ := exists_radiusTorsorChart_isUnitIn (XT.isRadiusTorsorFrame j) hw'
  have hm₁U := himp hTr
  have hdown : ∀ a : XT.KT j, algebraMap (XT.KT j) (XT.KT (j + 1)) a ∈ w'.R → a ∈ w''.R := by
    intro a ha; rw [hres.1]; exact ha
  have hAw : A ≤ w''.R := fun a ha => hdown a (algebraMap_mem_of_mem_spec_normalization (S := {(algebraMap (XT.KT j) (XT.KT (j + 1)) (m₂ / m₁) *
    XT.T j ^ S.radiusExponent), (algebraMap (XT.KT j) (XT.KT (j + 1)) (m₂ / m₁) * XT.T j ^ S.radiusExponent)⁻¹}) rfl hspec ha)
  have h12 : m₁ / m₂ ∈ w''.R := hdown _ (by rw [map_div₀, div_eq_mul_inv]; exact mul_mem hm₁U.1 hm₂U.2.2)
  have h21 : m₂ / m₁ ∈ w''.R := hdown _ (by rw [map_div₀, div_eq_mul_inv]; exact mul_mem hm₂U.1 hm₁U.2.2)
  have hψ : ∀ P : (w''.R)[X], evalAtT w'' (XT.T j) P ∈ w'.R := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [evalAtT_monomial]
      refine mul_mem ?_ (pow_mem hTu.1 n)
      have : (a : XT.KT j) ∈ comapBase (K := XT.KT j) w'.R := by rw [← hres.1]; exact a.2
      exact this
  have hTX : IsUnitIn w'.R (evalAtT w'' (XT.T j) X) := by rw [Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm.eval_X]; exact hTu
  have hle := radiusTorsorChart_le_polynomialFractionRing (ψ := evalAtT w'' (XT.T j)) (W := w'.R) (hT := (XT.isRadiusTorsorFrame j).1) hb (XT.isRadiusTorsorFrame j).2.1 hTX (r := S.radiusExponent) hAw h12 h21
  intro y hy
  obtain ⟨a, ha, b, hb', hbu, rfl⟩ := (hb.spec_iff.1 hspec).2.2 y hy
  rw [div_eq_mul_inv]
  refine mul_mem (hle ha) ?_
  obtain ⟨P, Q, hQ, he⟩ := hle hb'
  refine ⟨Q, P, ?_, ?_⟩
  · have e : evalAtT w'' (XT.T j) P = b * evalAtT w'' (XT.T j) Q := by
      rw [he, div_mul_cancel₀ _ hQ.2.1]
    rw [e]; exact isUnitIn_mul hbu hQ
  · rw [he, inv_div]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm
