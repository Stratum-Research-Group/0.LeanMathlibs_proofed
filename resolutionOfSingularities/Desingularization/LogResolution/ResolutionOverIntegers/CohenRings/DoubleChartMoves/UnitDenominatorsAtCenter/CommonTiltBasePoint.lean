import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CommonPointData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.MoveLiftDistance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.UntiltPointOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.RestrictionPreservingLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.GradedDataBaseLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SeparatedBallLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CommonBasePoint

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltRing UntiltField UntiltFieldIsValued untiltNorm)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CommonBasePoint.exists_common_tilt_point_isLiftOf (k K K' : Type u) [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
    [IsScalarTower k K K'] (hBR : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) {mt : ℕ}
    (t : Fin mt → k) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (V : PointSpace k K') (Vp : PerfectCompleteValuation p O) (hN : 1 ≤ N) (hk : ExistsWittBase p red t) (hAC : MonicPolynomialsHaveRoots Vp)
    {r₁ r₂ : ℕ} {R₁ R₂ : Subalgebra k K'} (D₁ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₁ R₁) (D₂ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₂ R₂)
    (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K' t) (j₁ : D₁.c.S →+* WittVector p O) (τ₁ : Fin D₁.c.n → O) (j₂ : D₂.c.S →+* WittVector p O)
    (τ₂ : Fin D₂.c.n → O) (β : Fin D₁.cB.n → O) (jb₁ : D₁.cB.S →+* WittVector p O)
    (hL₁ : IsChartLift D₁.c (AlgHom.id k K') P j₁ τ₁) (hL₂ : IsChartLift D₂.c (AlgHom.id k K') P j₂ τ₂)
    (hM : IsMoveLift Vp D₁.cB.C N (j₁.comp D₁.B.L.Φ) β jb₁) (hD : IsDistinguished Vp (jb₁ (D₁.cB.C.definingEquation p))) :
    ∃ (Qb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) (τb : Fin D₁.cB.n → O) (j'' : D₂.cB.S →+* WittVector p O) (τ'' : Fin D₂.cB.n → O),
      IsChartLift D₁.cB (AlgHom.id k K) Qb jb₁ τb ∧ IsChartLift D₂.cB (AlgHom.id k K) Qb j'' τ'' := by
  obtain ⟨_, _, e0, s0, φ0, hB⟩ := hk
  obtain ⟨τB₁, hB₁, hn₁, -⟩ := gradedDataBaseLiftIsLift k K K' p t F₀ N X' V O Vp hAC r₁ R₁ D₁ P j₁ τ₁ hL₁
  obtain ⟨τB₂, hB₂, -, -⟩ := gradedDataBaseLiftIsLift k K K' p t F₀ N X' V O Vp hAC r₂ R₂ D₂ P j₂ τ₂ hL₂
  obtain ⟨PB, hPB⟩ := existsRestrictionPreservingLifts k K K' p O Vp t (IsScalarTower.toAlgHom k K K') P
  have hPB₁ := hPB _ _ D₁.cB _ _ hB₁
  have hPB₂ := hPB _ _ D₂.cB _ _ hB₂
  obtain ⟨hjbL, hjbd⟩ := moveLiftIsLiftWithinDist Vp D₁.cB.n D₁.cB.S hAC D₁.cB.C N (j₁.comp D₁.B.L.Φ) jb₁ τB₁ β hN
    hB₁.2.1 hM hD
  obtain ⟨Qb, hQ⟩ := existsUntiltPointOfLift k K p O Vp κ red e0 mt s0 t φ0 hB F₀.π F₀.X D₁.cB
    (fun R hR => F₀.algebraMap_mem_boundaryIdeal R (D₁.cB.sub hR)) jb₁ τB₁ hjbL hD
  set ϖ := Vp.v (∏ i, τB₁ i ^ D₁.cB.C.α i) with hϖ
  have hϖ1 : ϖ < 1 := by rw [hn₁]; exact hL₁.2.1.2.2
  have hϖN : ϖ ^ N < 1 := pow_lt_one₀ zero_le hϖ1 (by omega)
  have hIn : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := F₀.π) (U := F₀.X) (AlgHom.id k K) PB Qb (ϖ ^ N) false :=
    ⟨D₁.cB, j₁.comp D₁.B.L.Φ, jb₁, τB₁, τB₁, hPB₁, hQ, hM.1, hjbd⟩
  obtain ⟨j'', τ'', hQ₂, -, -⟩ := hBR K K p O Vp hAC (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) F₀.π F₀.X
    F₀.var.2 (AlgHom.id k K) D₂.cB PB Qb (j₂.comp D₂.B.L.Φ) τB₂ (ϖ ^ N) false hPB₂ hϖN.le
    (fun _ => hϖN) hIn
  exact ⟨Qb, τB₁, j'', τ'', hQ, hQ₂⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CommonBasePoint
