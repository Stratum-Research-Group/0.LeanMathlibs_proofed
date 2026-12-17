import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.PrimeUnder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraUnramified
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinateCompatibility
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight adjoinInverse)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}
  {C₁ C₂ : TiltChart TD ek} {R : Subalgebra kb TD.Kb} {T : R}

theorem torsorAlgebraToResidueQuotient_torsorCoord (H : TwoChartsAtPoint C₁ C₂ R T) (C : TiltChart TD ek) (hC : C.D.Rb ≤ R) (k : Fin TD.r) :
    torsorAlgebraToResidueQuotient H C hC (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p C.zc.C C.P.J C.P.componentLabel k) = Ideal.Quotient.mk _ (Subalgebra.inclusion hC (C.xbD (C.P.σ.symm (Sum.inl k)))) := by
  rw [torsorAlgebraToResidueQuotient, RingHom.comp_apply, (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek C).2.1 k, tiltQuotientToResidueQuotient_mk]

theorem torsorAlgebraToResidueQuotient_torsorRadiusCoord (H : TwoChartsAtPoint C₁ C₂ R T) (C : TiltChart TD ek) (hC : C.D.Rb ≤ R) (i : Fin C.zc.n) :
    torsorAlgebraToResidueQuotient H C hC (torsorRadiusCoord p C.zc.C C.P.J C.P.numUnmatched i) = Ideal.Quotient.mk _ (Subalgebra.inclusion hC (C.xbD (C.radiusCoordIndex i))) := by
  rw [torsorAlgebraToResidueQuotient, RingHom.comp_apply, (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek C).2.2.1 i, tiltQuotientToResidueQuotient_mk]

abbrev LocalizationAtUnitImage (H : TwoChartsAtPoint C₁ C₂ R T) : Type u :=
  Localization ((IsUnit.submonoid (R ⧸ Ideal.span {T})).comap (torsorAlgebraToResidueQuotient H C₁ H.tiltAffineRing_left_le))

theorem exists_formallyUnramified_overlap (hO : ExistsOverlapLocalization.{u} p) (H : TwoChartsAtPoint C₁ C₂ R T) :
    ∃ (ovl : TorsorAlgebra p C₂.zc.C C₂.P.J C₂.P.numUnmatched →+* LocalizationAtUnitImage H) (ut : LocalizationAtUnitImage H →+* R ⧸ Ideal.span {T}),
      ut.comp (algebraMap (TorsorAlgebra p C₁.zc.C C₁.P.J C₁.P.numUnmatched) (LocalizationAtUnitImage H)) = torsorAlgebraToResidueQuotient H C₁ H.tiltAffineRing_left_le ∧ ut.comp ovl = torsorAlgebraToResidueQuotient H C₂ H.tiltAffineRing_right_le ∧
      (ovl.comp (polynomialToTorsorAlgebra p kb C₂.zc.C C₂.P.J C₂.P.componentLabel)).FormallyUnramified := by
  have hE : TorsorAlgebraFormallyUnramified.{u} p := torsorAlgebraFormallyUnramified
  have hc := defineSamePoint_torsorAlgebraToResidueQuotient H
  have hJ := C₂.P.hJ
  obtain ⟨ovl, ut, h1, h2, -, h4⟩ := hO hE Λ KV kb (pullback FV.X FV.π) FV.X C₁.zc C₂.zc C₁.P.J C₂.P.J TD.r
    C₁.P.numUnmatched C₂.P.numUnmatched C₁.P.componentLabel C₂.P.componentLabel (R ⧸ Ideal.span {T}) (torsorAlgebraToResidueQuotient H C₁ H.tiltAffineRing_left_le) (torsorAlgebraToResidueQuotient H C₂ H.tiltAffineRing_right_le) hJ hc
  exact ⟨ovl, ut, h1, h2, h4⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization
