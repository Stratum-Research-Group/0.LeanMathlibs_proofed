import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.OpenMoveOfRadiusValue
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ThetaCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.CorrespondenceData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MovesAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormInf
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaOpenBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem existsReduction (Vp : PerfectCompleteValuation p O) : ExistsReduction Vp := by
  intro n S _ C J r' j τ₀ ξ ξe hJ hL hA hξe
  classical
  set mk := Ideal.Quotient.mk (Ideal.span {admissibleMonomial C ξ}) with hmk
  set φ0 : S →+* O ⧸ Ideal.span {admissibleMonomial C ξ} :=
    mk.comp (RingHom.comp WittVector.constantCoeff j) with hφ0
  have hker : Ideal.span {(p : S), ∏ i, C.coord i ^ C.α i} ≤ RingHom.ker φ0 := by
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | hx
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_natCast,
        ← map_natCast (Ideal.Quotient.mk (Ideal.span {admissibleMonomial C ξ})) p,
        CharP.cast_eq_zero, map_zero]
    · rw [Set.mem_singleton_iff] at hx; subst hx
      rw [SetLike.mem_coe, RingHom.mem_ker, hφ0, RingHom.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      apply Vp.dvd_of_le
      simp only [RingHom.comp_apply, map_prod, map_pow, admissibleMonomial]
      refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
      by_cases hi : i ∈ C.xs
      · rw [MoveBallIsometry.v_theta_coord_eq Vp C hL hi, hA i hi]
      · rw [C.α_zero i hi, pow_zero, pow_zero]
  set φ1 : QuotientPMonomial p C →+* O ⧸ Ideal.span {admissibleMonomial C ξ} :=
    Ideal.Quotient.lift _ φ0 (fun a ha => hker ha) with hφ1
  have hl : ∀ i : ↥J, ∃ l : O, l * WittVector.constantCoeff (j (C.coord i.1)) = ξ i.1 ∧ IsUnit l :=
    fun i => MoveBallIsometry.exists_isUnit_mul_theta_coord_eq Vp C hL hA (hJ i.2)
  choose l hl using hl
  set vals : ↥J ⊕ Fin r' → O ⧸ Ideal.span {admissibleMonomial C ξ} :=
    Sum.elim (fun i => mk (l i)) (fun e => mk (ξe e)) with hvals
  set ψ := MvPolynomial.eval₂Hom φ1 vals with hψ
  have hu : IsUnit (ψ (torsorDenominator p C J r')) := by
    have : ψ (torsorDenominator p C J r') = mk ((∏ i : ↥J, l i) * ∏ e, ξe e) := by
      rw [torsorDenominator, map_mul, map_prod, map_prod, map_mul, map_prod, map_prod]
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by simp [hψ, hvals]
      · exact Finset.prod_congr rfl fun e _ => by simp [hψ, hvals]
    rw [this]
    apply IsUnit.map
    apply Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isUnit_of_v_eq_one Vp
    rw [map_mul, map_prod, map_prod]
    rw [Finset.prod_eq_one (fun i _ => Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.v_eq_one_of_isUnit Vp (hl i).2),
      Finset.prod_eq_one (fun e _ => hξe e), one_mul]
  refine ⟨IsLocalization.Away.lift _ hu, fun s => ?_, fun i => ⟨l i, (hl i).1, ?_⟩, fun e => ?_⟩
  · rw [IsLocalization.Away.lift_eq]; simp [hψ, hφ1, hφ0, hmk]
  · rw [IsLocalization.Away.lift_eq]; simp [hψ, hvals, hmk]
  · rw [IsLocalization.Away.lift_eq]; simp [hψ, hvals, hmk]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
