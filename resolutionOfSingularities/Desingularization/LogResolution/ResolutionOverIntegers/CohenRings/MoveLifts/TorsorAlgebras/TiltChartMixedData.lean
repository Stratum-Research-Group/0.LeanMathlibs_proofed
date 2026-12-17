import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.UnramifiedOverlapConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TranslatedCoordinateAtlas
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure TiltChartMixedData {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ KV j}
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t) {m : ℕ} (CD : Fin m → TiltChart TD ek) (r₀ : ℕ) where
  A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb
  D : MixedChartData A.F
  tor_eq : A.c.tor = D.tor
  r₀_eq : D.r₀ = r₀
  chain : ∃ mA mB : PresentationFamily A.F.X, A.c.M = [mA, mB] ∧
    (∀ R, ∀ q ∈ mA.presentationsAt R, ∃ i, (∃ R₀ ∈ spec (D.A i), Dominates R R₀) ∧ IsMixedTaylorPresentation (D.CA i) D.T q) ∧
    (∀ R, ∀ q ∈ mB.presentationsAt R, ∃ i, (∃ R₀ ∈ spec (D.A i), Dominates R R₀) ∧ IsMixedTaylorPresentation (D.CB i) D.T q)
  ib : TD.Kb →ₐ[kb] A.K
  prod : TiltProductStructure TD A D ib
  e : D.ι ≃ Fin m
  productChart_eq : ∀ i, prod.tiltChart i = (CD (e i)).D
  hA : ∀ i, D.A i = (CD (e i)).D.Rb.map ib
  hCB : ∀ i, D.CB i = D.CA i
  σA : ∀ i, Fin (CD (e i)).zc.n ≃ Fin (D.CA i).m
  hθ : ∀ i l, (D.CA i).θ (σA i l) = ib ((CD (e i)).radiusCoord l)
  σω : ∀ i, Fin (CD (e i)).P.e ≃ Fin (D.CA i).e
  hω : ∀ i k, (D.CA i).ω (σω i k) = ib ((CD (e i)).unitCoord k)
  γ : Fin TD.r → ℕ
  hγ : ∀ a, TD.α a = r₀ * γ a
  hT : D.T = ib (∏ a, TD.tiltCoord a ^ γ a)

def TiltChartMixedDataNonempty (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ExistsUnramifiedOverlapChart Vp Λ kb → ExistsUnramifiedOverlapTaylorMap Vp Λ kb →
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (F : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ KV j)
    (eqv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ KV → Prop) (V : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ KV) (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (r₀ : ℕ)
    (FV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ KV j) (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t) {m : ℕ}
    (CD : Fin m → TiltChart TD ek),
    ExistsWittBase p red t → FV.X = V → FV.G = F.G → FV.π = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π → FV.p = F.p → F.p = p →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t → WindowHypotheses (p := p) F eqv V Tv r₀ →
    (∀ Rb ∈ TD.T.Fb.X, (1 : TD.Kb) ∉ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback TD.T.Fb.X TD.T.Fb.π Rb → ∃ a, Rb ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (CD a).D.Rb) →
    (∃ xa : TD.AAb, (xa : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i ∧
      (1 : TD.AAb) ∈ Ideal.span (insert xa (Set.range (fun a => (CD a).hb)))) →
    (∀ a b, (CD a).zc.n = (CD b).zc.n ∧ (CD a).P.e = (CD b).P.e) →
    0 < m → Nonempty (TiltChartMixedData TD ek CD r₀)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
