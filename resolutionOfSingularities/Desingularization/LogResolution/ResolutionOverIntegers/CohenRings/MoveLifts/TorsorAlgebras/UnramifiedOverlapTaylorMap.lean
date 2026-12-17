import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ReductionOfCongruences
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.UnramifiedOverlapConditions
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight adjoinInverse)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem existsUnramifiedOverlapTaylorMap_of_existsOverlapLocalization (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
    (hO : ExistsOverlapLocalization.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsUnramifiedOverlapTaylorMap Vp Λ kb := by
  intro red mt t KV _ _ j FV TD ek m CD n0 e0 hn he T _hp _hek hγ a b _hab R ⟨hRa, hRb⟩ hT q hq
  have H : TwoChartsAtPoint (CD a) (CD b) R ⟨T, hT⟩ := ⟨hRa, hRb, hγ⟩
  obtain ⟨ovl, ut, h1, h2, hU⟩ := exists_formallyUnramified_overlap hO H
  have hTa : T ∈ (CD a).D.Rb := by
    obtain ⟨γ, -, rfl⟩ := hγ
    exact prod_mem (fun i _ => pow_mem (le_of_eq_away (CD a).hRb (coord_mem_and_tiltCoord_mem TD i).2) _)
  have hChart : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (CD a).D.Rb := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := TD.clauses
    rw [(CD a).hRb]
    exact isChart_localizationAway TD.AAb (CD a).hb (CD a).hb_ne h16
  have hEt := etale_and_separable_coords_cast (CD a) n0 e0 (hn a) (he a)
  have hEq : ∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (R : Set TD.Kb) (q.τ f) :=
    (mixedPresentationHasCoeffsInChart kb TD.Kb (CD a).D.Rb _ T q hChart hEt.1 hEt.2 hTa hq).2 R hRa
  have hfix : q.τ T = MvPowerSeries.C T := by
    rw [← hq.1]
    exact q.apply_radius
  obtain ⟨-, -, e, hX, hθ, -⟩ := hq
  have hrig := congrMod_of_mem_range H ut h1 q hEq hfix hX
    (fun i => ⟨e (Sum.inl (Fin.cast (hn a) i)), hθ (Fin.cast (hn a) i)⟩)
  have hnb := hn b
  subst hnb
  letI : Algebra (IntegralCoordinateRing kb TD.r (CD b).zc.n) (LocalizationAtUnitImage H) :=
    (ovl.comp (polynomialToTorsorAlgebra p kb (CD b).zc.C (CD b).P.J (CD b).P.componentLabel)).toAlgebra
  have hval : ∀ x, ut (algebraMap (IntegralCoordinateRing kb TD.r (CD b).zc.n) (LocalizationAtUnitImage H) x) =
      torsorAlgebraToResidueQuotient H (CD b) H.tiltAffineRing_right_le (polynomialToTorsorAlgebra p kb (CD b).zc.C (CD b).P.J (CD b).P.componentLabel x) := fun x => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← RingHom.comp_apply ut, h2]
  refine ⟨LocalizationAtUnitImage H, inferInstance, inferInstance, hU, ut, MvPowerSeries.C, ?_, ?_,
    fun x e' hx hxe => reduceMod_eq_C_of_congrMod ut q x e' hx (hrig x ⟨e', hxe.symm⟩) hxe⟩
  · intro q'
    rcases q' with k | i
    · refine ⟨Subalgebra.inclusion H.tiltAffineRing_right_le ((CD b).xbD ((CD b).P.σ.symm (Sum.inl k))),
        (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek (CD b)).1 k, ?_⟩
      rw [hval, polynomialToTorsorAlgebra, MvPolynomial.eval₂Hom_X', Sum.elim_inl, torsorAlgebraToResidueQuotient_torsorCoord]
    · refine ⟨Subalgebra.inclusion H.tiltAffineRing_right_le ((CD b).xbD ((CD b).radiusCoordIndex i)), rfl, ?_⟩
      rw [hval, polynomialToTorsorAlgebra, MvPolynomial.eval₂Hom_X', Sum.elim_inr, torsorAlgebraToResidueQuotient_torsorRadiusCoord]
  · intro i
    refine ⟨Subalgebra.inclusion H.tiltAffineRing_right_le ((CD b).xbD ((CD b).radiusCoordIndex i)), rfl,
      ⟨ovl (torsorRadiusCoord p (CD b).zc.C (CD b).P.J (CD b).P.numUnmatched i), ?_⟩⟩
    rw [← RingHom.comp_apply, h2, torsorAlgebraToResidueQuotient_torsorRadiusCoord]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
