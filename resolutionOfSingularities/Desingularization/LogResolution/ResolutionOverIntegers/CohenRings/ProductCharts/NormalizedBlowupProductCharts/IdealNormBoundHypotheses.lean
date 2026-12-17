import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity NNReal

universe u

namespace ClosedBallNormBound

def NormBoundOfOpenBallBound {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) : Prop :=
  MonicPolynomialsHaveRoots V → ∀ {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j j' : S →+* WittVector p O)
    (τ τ' : Fin n → O) (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (s : S) (r B : ℝ≥0),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C j J → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j' →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' ≤ r → 0 < r → r < 1 →
    (∀ (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      IsOpenUnitBallPoint V ε ψ → ballRadius V ε < r → untiltNorm V (ψ (J (C.definingEquation p))) (ψ (J s)) ≤ B) →
    untiltNorm V (j' (C.definingEquation p)) (j' s) ≤ B

section
variable (Λ : Type u) [CommRing Λ] (K : Type u) [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {m : ℕ} (t : Fin m → Λ)

def IdealNormLeOfChartBound (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (π : IdealSheaf Λ K) (V : PointSpace Λ K) (J₁ : IdealSheaf Λ K) (c : ZariskiChart p π V) (Q : UntiltPoint Vp Λ K t)
    (j' : c.S →+* WittVector p O) (τ' : Fin c.n → O),
    (∀ R ∈ V, ∀ R' ∈ V, IsCenter Q R → IsCenter Q R' → R = R') → IsCoherentIdeal V J₁ →
    IsChartLift c (AlgHom.id Λ K) Q j' τ' → ∀ B : ℝ, 0 ≤ B →
    (∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a → (∀ R ∈ spec c.A, (a : K) ∈ J₁ R) →
      (untiltNorm Vp (j' (c.C.definingEquation p)) (j' s) : ℝ) ≤ B) →
    untiltIdealNorm V J₁ Q ≤ B

def NormLeIdealNormOfMemChart (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (π : IdealSheaf Λ K) (V : PointSpace Λ K) (J₁ : IdealSheaf Λ K) (c : ZariskiChart p π V) (Q : UntiltPoint Vp Λ K t)
    (j' : c.S →+* WittVector p O) (τ' : Fin c.n → O),
    (∀ R ∈ V, ∃ A : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V) → IsCoherentIdeal V J₁ →
    IsChartLift c (AlgHom.id Λ K) Q j' τ' →
    ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a → (∀ R ∈ spec c.A, (a : K) ∈ J₁ R) →
      (untiltNorm Vp (j' (c.C.definingEquation p)) (j' s) : ℝ) ≤ untiltIdealNorm V J₁ Q

def BoundaryNormPosLtOne (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (eqv : PointSpace Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ)
    (c : ZariskiChart p (pullback F.X F.π) V) (P : UntiltPoint Vp Λ K t) (jP : c.S →+* WittVector p O) (τ : Fin c.n → O),
    (∀ R ∈ V, ∀ R' ∈ V, IsCenter P R → IsCenter P R' → R = R') → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.WindowHypotheses (p := p) F eqv V T r₀ →
    IsChartLift c (AlgHom.id Λ K) P jP τ → 0 < untiltIdealNorm V T P ∧ untiltIdealNorm V T P < 1

end

end ClosedBallNormBound

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection
