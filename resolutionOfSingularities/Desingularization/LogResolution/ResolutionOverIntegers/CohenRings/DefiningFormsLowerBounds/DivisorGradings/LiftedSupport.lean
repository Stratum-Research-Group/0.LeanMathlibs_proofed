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
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorusCoordinateUnitPoint
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.CoefficientResidueLift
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
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.GaussExtensionCover end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.GaussExtensionCover

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.GaussExtensionCover Polynomial
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

section
variable {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorConstructionData Λ p e t} (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorPointData D) {wH : LocalSeminorm Λ D.H.K}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.residueToNextLevel (hle : wH.R ≤ D.xm.η) : wH.R →+* D.XT.KT (D.j + 1) :=
  (algebraMap (D.XT.KT D.j) (D.XT.KT (D.j + 1))).comp (D.xm.ρ.toRingHom.comp (Subalgebra.inclusion hle).toRingHom)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.evalTorusCoordinate (hle : wH.R ≤ D.xm.η) : (wH.R)[X] →+* D.XT.KT (D.j + 1) := eval₂RingHom (residueToNextLevel hle) (D.XT.T D.j)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.liftHom_apply (hle : wH.R ≤ D.xm.η) (a : wH.R) : residueToNextLevel hle a = algebraMap (D.XT.KT D.j) (D.XT.KT (D.j + 1)) (D.xm.ρ ⟨a, hle a.2⟩) := rfl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.eval_torsorCoordinate_mem (hle : wH.R ≤ D.xm.η) (Q : (wH.R)[X]) : evalAtT wH D.Tp Q ∈ P.ξ := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing.evalAtT_monomial]
    exact mul_mem (algebraMap_mem P ⟨a, hle a.2⟩) (pow_mem (torsorCoordinate_mem P) n)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.fiberResidueMap_evalAtT (hle : wH.R ≤ D.xm.η) (Q : (wH.R)[X]) : P.fiberResidueMap ⟨evalAtT wH D.Tp Q, eval_torsorCoordinate_mem P hle Q⟩ = evalTorusCoordinate hle Q := by
  let evξ : (wH.R)[X] →+* P.ξ := (evalAtT wH D.Tp).codRestrict P.ξ (fun Q => eval_torsorCoordinate_mem P hle Q)
  have h : P.fiberResidueMap.toRingHom.comp evξ = evalTorusCoordinate hle := by
    apply Polynomial.ringHom_ext
    · intro a
      show P.fiberResidueMap ⟨evalAtT wH D.Tp (C a), _⟩ = evalTorusCoordinate hle (C a)
      have e : (⟨evalAtT wH D.Tp (C a), eval_torsorCoordinate_mem P hle (C a)⟩ : P.ξ) =
          ⟨algebraMap D.H.K D.Hp.K (⟨a, hle a.2⟩ : D.xm.η), algebraMap_mem P ⟨a, hle a.2⟩⟩ :=
        Subtype.ext (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm.eval_C (w := wH) (T := D.Tp) a)
      rw [e, pointResidue_algebraMap, evalTorusCoordinate, coe_eval₂RingHom, eval₂_C, liftHom_apply]
    · show P.fiberResidueMap ⟨evalAtT wH D.Tp X, _⟩ = evalTorusCoordinate hle X
      have e : (⟨evalAtT wH D.Tp X, eval_torsorCoordinate_mem P hle X⟩ : P.ξ) = ⟨D.Tp, torsorCoordinate_mem P⟩ := Subtype.ext (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm.eval_X (w := wH) (T := D.Tp))
      rw [e, pointResidue_torsorCoordinate, evalTorusCoordinate, coe_eval₂RingHom, eval₂_X]
  exact RingHom.congr_fun h Q

variable {w'' : LocalSeminorm Λ (D.XT.KT D.j)} {w' : LocalSeminorm Λ (D.XT.KT (D.j + 1))}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.liftHom_mem (hle : wH.R ≤ D.xm.η) (hov : PointOverResidue D.xm.η D.xm.ρ wH w'') (hres : w'.RestrictsTo w'') (a : wH.R) : residueToNextLevel hle a ∈ w'.R := by
  have h1 : D.xm.ρ ⟨a, hle a.2⟩ ∈ w''.R := by
    rw [hov.2.1]; exact ⟨⟨a, hle a.2⟩, a.2, rfl⟩
  have h2 : D.xm.ρ ⟨a, hle a.2⟩ ∈ comapBase (K := D.XT.KT D.j) w'.R := by rw [← hres.1]; exact h1
  exact h2

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.valuation_liftHom (hle : wH.R ≤ D.xm.η) (hov : PointOverResidue D.xm.η D.xm.ρ wH w'') (hres : w'.RestrictsTo w'') (a : wH.R) :
    w'.v (residueToNextLevel hle a) = wH.v a := by
  rw [liftHom_apply, ← hres.2, hov.2.2 ⟨a, hle a.2⟩ a.2]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.evalTorusCoordinate_mem (hle : wH.R ≤ D.xm.η) (hov : PointOverResidue D.xm.η D.xm.ρ wH w'') (hres : w'.RestrictsTo w'') (hTu : IsUnitIn w'.R (D.XT.T D.j))
    (Q : (wH.R)[X]) : evalTorusCoordinate hle Q ∈ w'.R := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [evalTorusCoordinate, coe_eval₂RingHom, eval₂_monomial]
    exact mul_mem (liftHom_mem hle hov hres a) (pow_mem hTu.1 n)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.evalTorusCoordinate_C_not_isUnitIn (hle : wH.R ≤ D.xm.η) (hov : PointOverResidue D.xm.η D.xm.ρ wH w'') (hres : w'.RestrictsTo w'') (a : wH.R) (ha : ¬ IsUnitIn wH.R (a : D.H.K)) :
    ¬ IsUnitIn w'.R (evalTorusCoordinate hle (C a)) := by
  rw [evalTorusCoordinate, coe_eval₂RingHom, eval₂_C]
  intro hu
  have h0 : wH.v a = 0 := (wH.supp _ a.2).2 ha
  rw [← valuation_liftHom hle hov hres] at h0
  exact (w'.supp _ hu.1).1 h0 hu

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.liftedSupport (w' : LocalSeminorm Λ (D.XT.KT (D.j + 1))) (hov : PointOverResidue D.xm.η D.xm.ρ wH w'') : Subalgebra Λ D.Hp.K :=
  polynomialFractionRing wH D.Tp (evalTorusCoordinate hov.1) w'.R D.isRadiusTorsorFrame.1

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.localRingOfLift_le (hov : PointOverResidue D.xm.η D.xm.ρ wH w'') : liftedSupport w' hov ≤ P.ξ := by
  rintro _ ⟨A, Q, hQ, rfl⟩
  have hu : IsUnitIn P.ξ (evalAtT wH D.Tp Q) := by
    by_contra hn
    have := (pointResidue_eq_zero_iff P ⟨_, eval_torsorCoordinate_mem P hov.1 Q⟩).2 hn
    rw [fiberResidueMap_evalAtT P hov.1] at this
    exact hQ.2.1 this
  rw [div_eq_mul_inv]
  exact mul_mem (eval_torsorCoordinate_mem P hov.1 A) hu.2.2

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.pointResidue_div_eval (hov : PointOverResidue D.xm.η D.xm.ρ wH w'') {x : D.Hp.K} (hx : x ∈ P.ξ) {A Q : (wH.R)[X]}
    (hQ : IsUnitIn w'.R (evalTorusCoordinate hov.1 Q)) (he : x = evalAtT wH D.Tp A / evalAtT wH D.Tp Q) :
    P.fiberResidueMap ⟨x, hx⟩ = evalTorusCoordinate hov.1 A / evalTorusCoordinate hov.1 Q := by
  have hQ0 : evalAtT wH D.Tp Q ≠ 0 := evalAtT_ne_zero D.isRadiusTorsorFrame.1 hQ
  have e : (⟨x, hx⟩ : P.ξ) * ⟨evalAtT wH D.Tp Q, eval_torsorCoordinate_mem P hov.1 Q⟩ = ⟨evalAtT wH D.Tp A, eval_torsorCoordinate_mem P hov.1 A⟩ :=
    Subtype.ext (by show x * evalAtT wH D.Tp Q = evalAtT wH D.Tp A; rw [he, div_mul_cancel₀ _ hQ0])
  have h2 := congrArg P.fiberResidueMap e
  rw [map_mul, fiberResidueMap_evalAtT, fiberResidueMap_evalAtT] at h2
  rw [eq_div_iff hQ.2.1]; exact h2

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm
