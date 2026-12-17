import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TiltWithProductCharts
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MixedAtlasResidueMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.LocalizedFrames.LocalizedFrame
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure TiltFrameDictionary (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (red : Λ →+* kb) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
    [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] (F₀ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K₀ 0) {l : ℕ} (X' : FrameOverBase F₀ l KV)
    (V : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ KV) (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (N? : Option ℕ) where
  tiltData : TiltWithProductCharts Vp Λ kb red KV l X'.F
  A : FrameTowers.LocalizedFrame kb
  D : MixedChartAtlas A.F
  tor_eq : A.c.tor = D.tor
  chain : ∃ mA mB : Desingularization.LogResolution.BallPresentations.PresentationFamily A.F.X, A.c.M = [mA, mB] ∧
    (∀ R, ∀ q ∈ mA.presentationsAt R, ∃ i, (∃ R₀ ∈ Desingularization.LogRegularModels.spec (D.A i), Desingularization.LogRegularModels.Dominates R R₀) ∧ IsMixedPresentation (D.CA i) D.T q) ∧
    (∀ R, ∀ q ∈ mB.presentationsAt R, ∃ i, (∃ R₀ ∈ Desingularization.LogRegularModels.spec (D.A i), Desingularization.LogRegularModels.Dominates R R₀) ∧ IsMixedPresentation (D.CB i) D.T q)
  ib : tiltData.Kb →ₐ[kb] A.K
  dict : MoveCorrespondence {P : UntiltPoint Vp Λ KV // P ∈ boundaryUntiltPoints (Vp := Vp) X'.F V} {ζ : TiltPoint Vp kb A.K // ζ.IsLinearOverBase}
  lies_eq : ∀ ζ P, dict.lies ζ P ↔ LiesOver tiltData.T.toTiltPairWithGenerators tiltData.ι ib ζ.1 P.1
  tball_eq : ∀ P P', dict.tball P P' ↔ InBall (p := p) (π := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) (U := V) (AlgHom.id Λ KV) P.1 P'.1
    (Real.toNNReal (untiltIdealNorm V Tv P.1)) true
  om_eq : ∀ P P', dict.om P P' ↔ IsMove N? X' P.1 P'.1 true
  omY_eq : ∀ ζ ζ', dict.omY ζ ζ' ↔ ∃ i q, (IsMixedPresentation (D.CA i) D.T q ∨ IsMixedPresentation (D.CB i) D.T q) ∧
    IsOpenMove Vp (D.A i) q ζ.1 ζ'.1
  torY_eq : ∀ ζ ζ', dict.torY ζ ζ' ↔ ∃ i, IsOpenMove Vp (D.A i) D.tor ζ.1 ζ'.1

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
