import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TiltedPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BoundaryIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormPullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.FormalExpansionOfMonomials
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase boundaryTube)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mt : ℕ} {tB : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.sameWittValueAt_of_eval_eq {Q1 Q2 : UntiltPoint V k K tB} {a x y : K} (hx : x = a) (hy : y = a) (w : WittVector p O)
    (h1 : ∃ h : x ∈ Q1.R, Q1.η ⟨x, h⟩ = algebraMap (UntiltRing V Q1.ξ) (UntiltField V Q1.ξ) (Ideal.Quotient.mk _ w))
    (h2 : ∃ h : y ∈ Q2.R, Q2.η ⟨y, h⟩ = algebraMap (UntiltRing V Q2.ξ) (UntiltField V Q2.ξ) (Ideal.Quotient.mk _ w)) :
    SameWittValueAt Q1 Q2 a := by
  subst hx; subst hy
  obtain ⟨h1, e1⟩ := h1
  obtain ⟨h2, e2⟩ := h2
  exact ⟨w, h1, h2, e1, e2⟩
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mt : ℕ} {tB : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.untiltIdealNorm_restrictUntiltPoint_eq_of_chartAxioms [IsLocalRing k] (hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hCy : UntiltFieldIsValued V) {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'}
    {XB : FrameOverBase F₀ 0 K} {P' : UntiltPoint V k K' tB} (hP' : P' ∈ untiltTube (V := V) (t := tB) X'.F X'.F.X)
    (hP : RestrictedUntiltPoint.restrictUntiltPoint (K := K) P' ∈ untiltTube (V := V) (t := tB) XB.F XB.F.X) :
    untiltIdealNorm XB.F.X XB.F.π (RestrictedUntiltPoint.restrictUntiltPoint (K := K) P') = untiltIdealNorm X'.F.X X'.F.π P' := by
  obtain ⟨w', hw'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k tB K' p O V hCy P'
  have hres := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube.restrictsTo_restrict (K := K) w'
  have hPw := RestrictedUntiltPoint.restrictUntiltPoint_over hw' hres
  rw [GaussPoint.untiltIdealNorm_eq_idealNorm hPw, GaussPoint.untiltIdealNorm_eq_idealNorm hw',
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.idealNorm_boundaryIdeal_eq_of_restrictsTo (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hBase) X'
      (GaussPoint.mem_boundaryTube_of_mem_untiltTube hw' hP').1 hres,
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.idealNorm_boundaryIdeal_eq_of_restrictsTo (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hBase) XB
      (GaussPoint.mem_boundaryTube_of_mem_untiltTube hPw hP).1 (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction.restrictsTo_self _)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.polydiscData_radius_eq_untiltIdealNorm_pow [IsLocalRing k] (hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hCy : UntiltFieldIsValued V) {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ}
    {X' : FrameOverBase F₀ l K'} {P : UntiltPoint V k K' tB} (hP : P ∈ untiltTube (V := V) (t := tB) X'.F X'.F.X) (S : PolydiscEvaluation.PolydiscData V F₀ N X' P) :
    Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P ^ N) = V.v S.ρ := by
  have hPt : ValuativePointProperties k := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.valuativePointProperties (k := k) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureProperties_of_chartAxioms k hBase)
  have hu : untiltIdealNorm X'.F.X X'.F.π P = ((V.v (∏ i, S.τ i ^ S.c.C.α i) : NNReal) : ℝ) := by
    have e := UntiltChartLift.seminorm_eq_untiltNorm_lift hCy S.lift (PolydiscEvaluation.boundaryMonomial S.c) S.c.C.monomial (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toQuotient_boundaryMonomial S.c).symm
    simp only [IsScalarTower.coe_toAlgHom'] at e
    rw [OpenMoveReflexivity.untiltIdealNorm_boundaryIdeal_eq_seminorm_monomial hBase hPt (fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k)
      (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hBase) hCy X' S.c hP S.lift]
    rw [show ((∏ i, S.c.xA i ^ S.c.C.α i : S.c.A) : K) = ((PolydiscEvaluation.boundaryMonomial S.c : S.c.A) : K) from rfl, e]
    exact congrArg (fun x : NNReal => (x : ℝ))
      (UntiltChartLift.untiltNorm_map_prod_coord_pow_exponent V S.c.C P.dist S.j S.τ (fun i hi => UntiltChartLift.untiltNorm_lift_coord V S.lift.2.1 P.dist i hi))
  rw [hu, S.ρval, ← NNReal.coe_pow, Real.toNNReal_coe]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.polydiscData_radius_lt_one {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : FrameOverBase F₀ l K'} {P : UntiltPoint V k K' tB} (S : PolydiscEvaluation.PolydiscData V F₀ N X' P) (hN : 1 ≤ N) : V.v S.ρ < 1 := by
  rw [S.ρval]
  exact pow_lt_one₀ (by positivity) S.lift.2.1.2.2 (by omega)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue
