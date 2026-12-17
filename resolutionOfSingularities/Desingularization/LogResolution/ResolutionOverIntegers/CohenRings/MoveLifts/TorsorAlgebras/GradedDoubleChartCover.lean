import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TiltProductData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ReductionModPMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.QuasiProjectiveSectionsDefs
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ExistsFiniteGradedDoubleChartCover (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV)
    (good : ZariskiChart p (pullback FV.X FV.π) FV.X → Subalgebra Λ KV → Prop),
    (∀ R₀ ∈ FV.X, (1 : KV) ∉ pullback FV.X FV.π R₀ →
      ∃ zc : ZariskiChart p (pullback FV.X FV.π) FV.X, IsHomogeneousZariskiChart FV zc ∧ R₀ ∈ spec zc.A ∧ good zc R₀) →
    ∃ (m : ℕ) (zc : Fin m → ZariskiChart p (pullback FV.X FV.π) FV.X) (R0 : Fin m → Subalgebra Λ KV)
      (D : Fin m → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ TD.Kh kb TD.Kb) (g : Fin m → TD.AA) (hb : Fin m → TD.AAb),
      (∀ a, good (zc a) (R0 a) ∧ IsHomogeneousZariskiChart FV (zc a) ∧ R0 a ∈ spec (zc a).A ∧ (1 : KV) ∉ pullback FV.X FV.π (R0 a) ∧
        D a ∈ TD.T.ch ∧ IsProductDoubleChartOver FV TD.T.F.G TD.ι TD.coord (D a) (zc a) ∧ IsGradedDoubleChart TD.T.F.G TD.T.Fb.G (D a) ∧ TD.IsGradedDoubleChart (D a) ∧
        (g a : TD.Kh) ≠ 0 ∧ (D a).R = adjoinInverse TD.AA (g a : TD.Kh) ∧ TD.T.F.G.IsHomogeneous (D a).R ∧
        (hb a : TD.Kb) ≠ 0 ∧ (D a).Rb = adjoinInverse TD.AAb (hb a : TD.Kb) ∧ TD.T.Fb.G.IsHomogeneous (D a).Rb ∧
        TD.residueEquiv (Ideal.Quotient.mk _ (g a)) = Ideal.Quotient.mk _ (hb a) ∧
        ∃ R ∈ spec (D a).R, (∀ x ∈ R0 a, TD.ι x ∈ R) ∧ ∀ x ∈ nonUnitsIn (R0 a), TD.ι x ∈ nonUnitsIn R) ∧
      (∀ Rb ∈ TD.T.Fb.X, (1 : TD.Kb) ∉ pullback TD.T.Fb.X TD.T.Fb.π Rb → ∃ a, Rb ∈ spec (D a).Rb) ∧
      ∃ xa : TD.AAb, (xa : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i ∧
        (1 : TD.AAb) ∈ Ideal.span (insert xa (Set.range hb))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
