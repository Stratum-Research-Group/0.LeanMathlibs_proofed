import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltingSncComparison
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {m : ℕ} {t : Fin m → Λ}
variable {red : Λ →+* kb} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

def liftIdeal (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (I : IdealSheaf Λ KV) : IdealSheaf Λ yy.tiltData.Kh :=
  fun R => spanIn R (yy.tiltData.ι '' (pullback V I (R.comap yy.tiltData.ι) : Set KV))

def prodPullbackIdeal (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (Ib : IdealSheaf kb yy.tiltData.Kb) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K :=
  fun R' => Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' (yy.ib '' (pullback yy.tiltData.T.Fb.X Ib (R'.comap yy.ib) : Set yy.tiltData.Kb))
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
