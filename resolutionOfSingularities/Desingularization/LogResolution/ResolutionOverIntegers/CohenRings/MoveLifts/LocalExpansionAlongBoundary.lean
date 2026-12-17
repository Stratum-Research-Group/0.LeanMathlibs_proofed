import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)

universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}

structure LocalExpansionDataAt (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (R : Subalgebra Λ K') where
  c : ZariskiChart p (pullback X'.F.X X'.F.π) V
  cB : ZariskiChart p F₀.π F₀.X
  B : BaseLogLift p cB.C l c.C
  r' : ℕ
  τL : LocalTranslation p c.C r' cB.n
  mem : R ∈ spec c.A
  hΦ : ∀ (a : cB.A) (sB : cB.S), Ideal.Quotient.mk _ sB = cB.fch.ι a →
    ∃ a' : c.A, (a' : K') = algebraMap K K' (a : K) ∧ c.fch.ι a' = Ideal.Quotient.mk _ (B.L.Φ sB)
  hv : ∀ a, ∃ a' : c.A, (a' : K') = X'.v a ∧ c.fch.ι a' = Ideal.Quotient.mk _ (B.v a)
  t0 : IdentityOnZeroSection τL
  fixes_baseLift : FixesTorsorCoords B τL
  inv : ExistsNegInvolution τL
  add : AdditivityRing τL
  pt : MoveIsPointWithReduction Vp B N τL

def StandingHypotheses (F₀ : InvertibleBoundaryVariety Λ K 0 p t) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (N : ℕ) : Prop :=
  (∀ R ∈ V, IsStrictNormalCrossingsPrincipal (pullback X'.F.X X'.F.π) R) ∧ X'.F.G.IsCoveredByHomogeneousCharts V ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant Vp t (some N) X' V ∧
    ∃ W, X'.F.IsBlowupModel W ∧ IsOpenSubspace V W

def HasLocalExpansionDataOnBoundary (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ R ∈ V, (1 : K') ∉ pullback X'.F.X X'.F.π R → Nonempty (LocalExpansionDataAt p F₀ N X' V Vp R)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
