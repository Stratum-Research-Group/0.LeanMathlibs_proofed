import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalExpansionAlongBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalPolydiscChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase weightIdeal)

universe u w

structure GradedModPowers (S₁ : Type w) [CommRing S₁] (I : Ideal S₁) (J : ℕ) where
  𝒜 : (Fin J → ℤ) → AddSubgroup S₁
  graded : ∀ M : ℕ, GradedRing (fun l => (𝒜 l).map (Ideal.Quotient.mk (I ^ M)).toAddMonoidHom)
  closed : ∀ (l : Fin J → ℤ) (s : S₁), (∀ M : ℕ, ∃ s' ∈ 𝒜 l, s - s' ∈ I ^ M) → s ∈ 𝒜 l

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}

structure GradedChartAtPoint (F₀ : InvertibleBoundaryVariety Λ K 0 p t) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K')
    (R : Subalgebra Λ K') where
  c : ZariskiChart p (pullback X'.F.X X'.F.π) V
  cB : ZariskiChart p F₀.π F₀.X
  B : BaseLogLift p cB.C l c.C
  mem : R ∈ spec c.A
  hΦ : ∀ (a : cB.A) (sB : cB.S), Ideal.Quotient.mk _ sB = cB.fch.ι a →
    ∃ a' : c.A, (a' : K') = algebraMap K K' (a : K) ∧ c.fch.ι a' = Ideal.Quotient.mk _ (B.L.Φ sB)
  hv : ∀ a, ∃ a' : c.A, (a' : K') = X'.v a ∧ c.fch.ι a' = Ideal.Quotient.mk _ (B.v a)
  dom : IsDomain (c.S ⧸ Ideal.span {(p : c.S)})
  domx : ∀ i ∈ c.C.xs, IsDomain (c.S ⧸ Ideal.span {(p : c.S), c.C.coord i})
  inv : X'.F.G.IsHomogeneous c.A
  𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) c.C l
  hwt : ∀ i ∈ c.C.xs, ((c.xA i : c.A) : K') ∈ X'.F.G.pc (𝒢.wt i)
  hσ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsGradedChartMap 𝒢 X'.F.G c.A (c.C.definingEquation p) c.fch.ι

structure NaturalChartAtPoint (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K')
    (R : Subalgebra Λ K') extends GradedChartAtPoint p F₀ X' V R where
  S₁ : Type u
  [instCommRing : CommRing S₁]
  G : NaturalPolydiscChart p B N S₁
  𝒢₁ : GradedModPowers S₁ (Ideal.span {(p : S₁), G.ι₁ c.C.monomial}) l
  hι₁ : ∀ l s, s ∈ 𝒢.𝒜 l → G.ι₁ s ∈ 𝒢₁.𝒜 l
  hb0 : ∀ i, G.bv i ∈ 𝒢₁.𝒜 0
  hψ0 : ∀ sB, G.ψ sB ∈ 𝒢₁.𝒜 0
  hFFn0 : G.FFn ∈ 𝒢₁.𝒜 0
  hg0 : G.g ∈ 𝒢₁.𝒜 0
  htS : ∀ l s, s ∈ 𝒢.𝒜 l → ∀ M : ℕ, ∃ z ∈ 𝒢₁.𝒜 l, ∃ m : ℕ,
    G.tS s * G.φ (Ideal.Quotient.mk _ G.g) ^ m - G.φ (Ideal.Quotient.mk _ z) ∈ (adicIdeal p G.toNaturalPolydiscAlgebra).map G.φ ^ M
  hu0 : ∀ i ∈ c.C.xs, ∀ M : ℕ, ∃ z ∈ 𝒢₁.𝒜 0, ∃ m : ℕ,
    G.u i * G.φ (Ideal.Quotient.mk _ G.g) ^ m - G.φ (Ideal.Quotient.mk _ z) ∈ (adicIdeal p G.toNaturalPolydiscAlgebra).map G.φ ^ M

attribute [instance] NaturalChartAtPoint.instCommRing

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
