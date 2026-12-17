import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorusCoordinateUnitPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtensionInvariantCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LevelResidueMaps
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftsOffBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorsorCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointPushforward
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftedSupport
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PolynomialFractionRing
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FiberResidueMap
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

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

section
variable {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorConstructionData Λ p e t} (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorPointData D) {wH : LocalSeminorm Λ D.H.K} {w'' : LocalSeminorm Λ (D.XT.KT D.j)} {w' : LocalSeminorm Λ (D.XT.KT (D.j + 1))}
  (hov : PointOverResidue D.xm.η D.xm.ρ wH w'') (hres : w'.RestrictsTo w'') (hTu : IsUnitIn w'.R (D.XT.T D.j))

include hres hTu in
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.fiberResidueMap_mem_of_mem_liftedSupport {x : D.Hp.K} (hx : x ∈ P.ξ) (hxR : x ∈ liftedSupport w' hov) : P.fiberResidueMap ⟨x, hx⟩ ∈ w'.R := by
  obtain ⟨A, Q, hQ, he⟩ := hxR
  rw [pointResidue_div_eval P hov hx hQ he, div_eq_mul_inv]
  exact mul_mem (evalTorusCoordinate_mem hov.1 hov hres hTu A) hQ.2.2

include hres hTu in
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.isUnitIn_liftedSupport_iff {x : D.Hp.K} (hx : x ∈ P.ξ) (hxR : x ∈ liftedSupport w' hov) :
    IsUnitIn (liftedSupport w' hov) x ↔ IsUnitIn w'.R (P.fiberResidueMap ⟨x, hx⟩) := by
  constructor
  · intro hu
    have hxi : x⁻¹ ∈ P.ξ := localRingOfLift_le P hov hu.2.2
    have h1 := fiberResidueMap_mem_of_mem_liftedSupport P hov hres hTu hxi hu.2.2
    have e : (⟨x, hx⟩ : P.ξ) * ⟨x⁻¹, hxi⟩ = 1 := Subtype.ext (by show x * x⁻¹ = 1; exact mul_inv_cancel₀ hu.2.1)
    have h2 := congrArg P.fiberResidueMap e
    rw [map_mul, map_one] at h2
    refine ⟨fiberResidueMap_mem_of_mem_liftedSupport P hov hres hTu hx hxR, left_ne_zero_of_mul_eq_one h2, ?_⟩
    rw [eq_inv_of_mul_eq_one_right h2] at h1
    exact h1
  · intro hu
    obtain ⟨A, Q, hQ, he⟩ := hxR
    rw [pointResidue_div_eval P hov hx hQ he] at hu
    have hA : IsUnitIn w'.R (evalTorusCoordinate hov.1 A) := by
      have e : evalTorusCoordinate hov.1 A = evalTorusCoordinate hov.1 A / evalTorusCoordinate hov.1 Q * evalTorusCoordinate hov.1 Q := by rw [div_mul_cancel₀ _ hQ.2.1]
      rw [e]; exact isUnitIn_mul hu hQ
    subst he
    exact ⟨⟨A, Q, hQ, rfl⟩, div_ne_zero (evalAtT_ne_zero D.isRadiusTorsorFrame.1 hA) (evalAtT_ne_zero D.isRadiusTorsorFrame.1 hQ), ⟨Q, A, hA, by rw [inv_div]⟩⟩

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.liftedSeminorm : LocalSeminorm Λ D.Hp.K where
  R := liftedSupport w' hov
  v x := if h : x ∈ P.ξ ∧ x ∈ liftedSupport w' hov then w'.v (P.fiberResidueMap ⟨x, h.1⟩) else 0
  junk x hx := dif_neg (fun h => hx h.2)
  nonneg x := by split_ifs; exacts [w'.nonneg _, le_rfl]
  one := by
    rw [dif_pos ⟨one_mem _, one_mem _⟩]
    have : (⟨1, one_mem _⟩ : P.ξ) = 1 := rfl
    rw [this, map_one, w'.one]
  mul x hx y hy := by
    have hxξ := localRingOfLift_le P hov hx
    have hyξ := localRingOfLift_le P hov hy
    rw [dif_pos ⟨mul_mem hxξ hyξ, mul_mem hx hy⟩, dif_pos ⟨hxξ, hx⟩, dif_pos ⟨hyξ, hy⟩]
    have : (⟨x * y, mul_mem hxξ hyξ⟩ : P.ξ) = ⟨x, hxξ⟩ * ⟨y, hyξ⟩ := rfl
    rw [this, map_mul]
    exact w'.mul _ (fiberResidueMap_mem_of_mem_liftedSupport P hov hres hTu hxξ hx) _ (fiberResidueMap_mem_of_mem_liftedSupport P hov hres hTu hyξ hy)
  add x hx y hy := by
    have hxξ := localRingOfLift_le P hov hx
    have hyξ := localRingOfLift_le P hov hy
    rw [dif_pos ⟨add_mem hxξ hyξ, add_mem hx hy⟩, dif_pos ⟨hxξ, hx⟩, dif_pos ⟨hyξ, hy⟩]
    have : (⟨x + y, add_mem hxξ hyξ⟩ : P.ξ) = ⟨x, hxξ⟩ + ⟨y, hyξ⟩ := rfl
    rw [this, map_add]
    exact w'.add _ (fiberResidueMap_mem_of_mem_liftedSupport P hov hres hTu hxξ hx) _ (fiberResidueMap_mem_of_mem_liftedSupport P hov hres hTu hyξ hy)
  triv c := by
    have h1 : algebraMap Λ D.Hp.K c ∈ P.ξ := Subalgebra.algebraMap_mem _ c
    have h2 : algebraMap Λ D.Hp.K c ∈ liftedSupport w' hov := Subalgebra.algebraMap_mem _ c
    rw [dif_pos ⟨h1, h2⟩]
    have : (⟨algebraMap Λ D.Hp.K c, h1⟩ : P.ξ) = algebraMap Λ P.ξ c := rfl
    rw [this, AlgHom.commutes]
    exact w'.triv c
  supp x hx := by
    have hxξ := localRingOfLift_le P hov hx
    rw [dif_pos ⟨hxξ, hx⟩, w'.supp _ (fiberResidueMap_mem_of_mem_liftedSupport P hov hres hTu hxξ hx), isUnitIn_liftedSupport_iff P hov hres hTu hxξ hx]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.liftedSeminorm_point : (liftedSeminorm P hov hres hTu).R = liftedSupport w' hov := rfl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.liftedSeminorm_toFun {x : D.Hp.K} (hx : x ∈ P.ξ) (hxR : x ∈ liftedSupport w' hov) :
    (liftedSeminorm P hov hres hTu).v x = w'.v (P.fiberResidueMap ⟨x, hx⟩) := by
  unfold liftedSeminorm
  simp only
  rw [dif_pos ⟨hx, hxR⟩]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm
