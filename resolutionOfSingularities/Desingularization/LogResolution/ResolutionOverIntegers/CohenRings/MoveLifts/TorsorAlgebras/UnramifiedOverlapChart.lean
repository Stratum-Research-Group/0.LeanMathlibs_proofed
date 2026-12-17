import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.UnramifiedOverlap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.UnramifiedOverlapConditions
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight adjoinInverse)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem existsUnramifiedOverlapChart_of_existsOverlapLocalization (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] (hO : ExistsOverlapLocalization.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsUnramifiedOverlapChart Vp Λ kb := by
  intro red mt t KV _ _ j FV TD ek m CD n0 hn T _hp _hek hγ a b _hab R ⟨hRa, hRb⟩ hT
  have H : TwoChartsAtPoint (CD a) (CD b) R ⟨T, hT⟩ := ⟨hRa, hRb, hγ⟩
  obtain ⟨ovl, ut, h1, h2, hU⟩ := exists_formallyUnramified_overlap hO H
  have hnb := hn b
  subst hnb
  letI : Algebra (IntegralCoordinateRing kb TD.r (CD b).zc.n) (LocalizationAtUnitImage H) :=
    (ovl.comp (polynomialToTorsorAlgebra p kb (CD b).zc.C (CD b).P.J (CD b).P.componentLabel)).toAlgebra
  have hval : ∀ x, ut (algebraMap (IntegralCoordinateRing kb TD.r (CD b).zc.n) (LocalizationAtUnitImage H) x) =
      torsorAlgebraToResidueQuotient H (CD b) H.tiltAffineRing_right_le (polynomialToTorsorAlgebra p kb (CD b).zc.C (CD b).P.J (CD b).P.componentLabel x) := fun x => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← RingHom.comp_apply ut, h2]
  refine ⟨LocalizationAtUnitImage H, inferInstance, inferInstance, hU, ut, ?_, ?_⟩
  · intro q
    rcases q with k | i
    · refine ⟨Subalgebra.inclusion H.tiltAffineRing_right_le ((CD b).xbD ((CD b).P.σ.symm (Sum.inl k))),
        (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek (CD b)).1 k, ?_⟩
      rw [hval, polynomialToTorsorAlgebra, MvPolynomial.eval₂Hom_X', Sum.elim_inl, torsorAlgebraToResidueQuotient_torsorCoord]
    · refine ⟨Subalgebra.inclusion H.tiltAffineRing_right_le ((CD b).xbD ((CD b).radiusCoordIndex i)), rfl, ?_⟩
      rw [hval, polynomialToTorsorAlgebra, MvPolynomial.eval₂Hom_X', Sum.elim_inr, torsorAlgebraToResidueQuotient_torsorRadiusCoord]
  · intro i
    refine ⟨Subalgebra.inclusion H.tiltAffineRing_left_le ((CD a).xbD ((CD a).radiusCoordIndex (Fin.cast (hn a).symm i))), rfl, ?_⟩
    rw [← torsorAlgebraToResidueQuotient_torsorRadiusCoord H (CD a) H.tiltAffineRing_left_le]
    exact ⟨algebraMap _ _ (torsorRadiusCoord p (CD a).zc.C (CD a).P.J (CD a).P.numUnmatched (Fin.cast (hn a).symm i)),
      by rw [← RingHom.comp_apply, h1]⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
