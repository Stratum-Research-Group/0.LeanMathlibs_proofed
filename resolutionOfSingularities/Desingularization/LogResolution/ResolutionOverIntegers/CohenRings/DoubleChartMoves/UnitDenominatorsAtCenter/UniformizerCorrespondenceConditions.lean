import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
  [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

def CorrespondentsMulAgree (L L' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) : Prop :=
  ∀ (φ : L.doubleChart.D.Rb →+* O) (φ' : L'.doubleChart.D.Rb →+* O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.AgreeOnTiltChart L L' φ φ' →
  ∀ (x x₂ x₃ : TD.Kh) (xb : L.doubleChart.D.Rb) (xb₂ xb₃ : L'.doubleChart.D.Rb), x * x₂ = x₃ →
    CorrespondModUniformizer TD L.doubleChart.g L.doubleChart.hb x xb → CorrespondModUniformizer TD L'.doubleChart.g L'.doubleChart.hb x₂ xb₂ → CorrespondModUniformizer TD L'.doubleChart.g L'.doubleChart.hb x₃ xb₃ →
    φ xb * φ' xb₂ - φ' xb₃ ∈ Ideal.span {φ L.doubleChart.D.πRb}

def ExistsCorrespondentOfMemChart (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) : Prop :=
  ∀ x : KV, x ∈ L.doubleChart.zc.A → ∃ xb : L.doubleChart.D.Rb, CorrespondModUniformizer TD L.doubleChart.g L.doubleChart.hb (TD.ι x) xb

def UniformizerPointsAgree (L L' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) : Prop :=
  ∀ (φ : L.doubleChart.D.Rb →+* O) (φ' : L'.doubleChart.D.Rb →+* O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.AgreeOnTiltChart L L' φ φ' → φ L.doubleChart.D.πRb = φ' L'.doubleChart.D.πRb

def ExistsLocalRingDominatingCenters (L L' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (φ : L.doubleChart.D.Rb →+* O) (φ' : L'.doubleChart.D.Rb →+* O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.AgreeOnTiltChart L L' φ φ' → φ' L'.doubleChart.D.πRb ≠ 0 →
    Vp.v (φ' L'.doubleChart.D.πRb) < 1 → ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (j' : L'.tauData.c.S →+* WittVector p O)
    (τ' : Fin L'.tauData.c.n → O), P ∈ untiltTube X'.F V → IsChartLift L'.tauData.c (AlgHom.id Λ KV) P j' τ' → L'.LiesUnder φ' j' τ' →
    ∀ R ∈ spec L'.tauData.c.A, IsCenter P R →
      ∃ B : Subalgebra Λ KV, IsLocalRing B ∧ Dominates B R ∧ ∃ R'' ∈ spec L.tauData.c.A, Dominates B R''
end

section
variable {Vp : PerfectCompleteValuation p O} {Λ : Type u} [CommRing Λ] {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀]
  [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ}
  {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

def ConstantCoeffMulMemSpanOfLifts : Prop :=
  MonicPolynomialsHaveRoots Vp → StandingHypotheses p F₀ X' V Vp N → ∀ (c c' : ZariskiChart p (pullback X'.F.X X'.F.π) V) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t)
    (j : c.S →+* WittVector p O) (τ : Fin c.n → O) (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O),
    P ∈ untiltTube X'.F V → IsChartLift c (AlgHom.id Λ KV) P j τ → IsChartLift c' (AlgHom.id Λ KV) P j' τ' →
    ∀ (a : c.A) (a₂ a₃ : c'.A) (s : c.S) (s₂ s₃ : c'.S), Ideal.Quotient.mk _ s = c.fch.ι a →
      Ideal.Quotient.mk _ s₂ = c'.fch.ι a₂ → Ideal.Quotient.mk _ s₃ = c'.fch.ι a₃ →
      (a : KV) * (a₂ : KV) = (a₃ : KV) →
      WittVector.constantCoeff (j s) * WittVector.constantCoeff (j' s₂) - WittVector.constantCoeff (j' s₃) ∈
        Ideal.span {∏ i, τ' i ^ c'.C.α i}

def IsUnitConstantCoeffOfNormOne : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (c : ZariskiChart p (pullback X'.F.X X'.F.π) V) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t)
    (j : c.S →+* WittVector p O) (τ : Fin c.n → O), IsChartLift c (AlgHom.id Λ KV) P j τ →
    ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a → P.seminorm (a : KV) = 1 →
      IsUnit (WittVector.constantCoeff (j s))

def ExistsFractionWithUnitDenominatorAtCenter : Prop :=
  ∀ (c : ZariskiChart p (pullback X'.F.X X'.F.π) V) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (R : Subalgebra Λ KV),
    R ∈ spec c.A → IsCenter P R → ∀ a ∈ R, ∃ d b : c.A, (d : KV) * a = (b : KV) ∧ P.seminorm (d : KV) = 1

def CenterMemSpecOfChartLift : Prop :=
  MonicPolynomialsHaveRoots Vp → StandingHypotheses p F₀ X' V Vp N → ∀ {κ : Type u} [Field κ] (red : Λ →+* κ), ExistsWittBase p red t →
    ∀ (c : ZariskiChart p (pullback X'.F.X X'.F.π) V) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (j : c.S →+* WittVector p O)
    (τ : Fin c.n → O), IsChartLift c (AlgHom.id Λ KV) P j τ → ∀ R ∈ V, IsCenter P R → R ∈ spec c.A

def EqOfDominatedByLocalRing : Prop :=
  StandingHypotheses p F₀ X' V Vp N → ∀ {κ : Type u} [Field κ] (red : Λ →+* κ), ExistsWittBase p red t → ∀ R ∈ V, ∀ R'' ∈ V,
    ∀ (B : Subalgebra Λ KV), IsLocalRing B → Dominates B R → Dominates B R'' → R = R''
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift
