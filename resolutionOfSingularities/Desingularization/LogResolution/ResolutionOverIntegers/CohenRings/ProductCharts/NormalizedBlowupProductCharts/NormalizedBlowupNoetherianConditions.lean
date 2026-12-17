import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.NormalizedBlowupLocalizationConditions
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

def PullbackExtendsToLiftedBlowup (yy : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltFrame Vp Λ kb red F V Tv r₀ om) : Prop :=
  ∀ (I J : IdealSheaf Λ KV), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsMonomialRadiusStable F om V Tv V I → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsMonomialRadiusStable F om V Tv V J →
  ∀ R ∈ normalizedBlowup V I, ∀ R' ∈ normalizedBlowup yy.tiltData.T.F.X (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.liftIdeal yy I), R'.comap yy.tiltData.ι = R →
    pullback yy.tiltData.T.F.X yy.tiltData.T.F.π R' = spanIn R' (yy.tiltData.ι '' pullback F.X F.π R) ∧
    pullback yy.tiltData.T.F.X (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.liftIdeal yy J) R' = spanIn R' (yy.tiltData.ι '' pullback V J R) ∧
    pullback F.X F.π R ⊆ R ∧ pullback V J R ⊆ R

def IsNoetherianLocalOnHomogeneousBlowups (F : EquivariantBoundaryVariety Λ KV j) (W : PointSpace Λ KV) : Prop :=
  ∀ (I : IdealSheaf Λ KV), IsCoherentIdeal W I → F.G.IsHomogeneousIdeal W I → ∀ R ∈ normalizedBlowup W I, IsNoetherianRing R ∧ IsLocalRing R

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
