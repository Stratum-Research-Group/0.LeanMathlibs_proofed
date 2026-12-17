import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumOnCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SupNormOnBallPowers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PrimeCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SeparatedBallLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations end Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialBallSupPowEqSup : Prop := ∀ {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S], MonicPolynomialsHaveRoots V →
  ∀ (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (H : Finset S) (γ : Fin n → ℕ) (m : ℕ),
    (∀ i ∈ C.xs, 1 ≤ γ i) → (∀ i ∉ C.xs, γ i = 0) → (∀ i, γ i ≤ C.α i) →
    ∃ (d : ℕ) (T : Finset S), 0 < d ∧ (∃ e : ℕ, (∏ i, C.coord i ^ C.α i) ^ e ∈ T) ∧
      ∀ (j : S →+* WittVector p O) (τ₀ : Fin n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀ → IsDistinguished V (j (C.definingEquation p)) →
        (max (H.sup fun h => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V C j (untiltNorm V (j (C.definingEquation p)) (j (∏ i, C.coord i ^ γ i))) h)
            (untiltNorm V (j (C.definingEquation p)) (j (∏ i, C.coord i ^ C.α i)) ^ m)) ^ d =
          T.sup fun t => untiltNorm V (j (C.definingEquation p)) (j t)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.DvdExponentsOfPowEqUnitMulMonomial : Prop := ∀ (k K : Type u) [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) {n : ℕ}
  (x : Fin n → K) (xs : Finset (Fin n)) (α : Fin n → ℕ) (t u : K) (r : ℕ),
  0 < r → (∀ i, x i ∈ R) → (∀ i ∈ xs, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall.IsPrimeElementIn R (x i)) → (∀ i ∈ xs, ¬ IsUnitIn R (x i)) →
  (∀ i ∈ xs, ∀ l ∈ xs, l ≠ i → ¬ ∃ c ∈ R, x l = c * x i) → (∀ i ∉ xs, α i = 0) →
  t ∈ R → IsUnitIn R u → t ^ r = u * ∏ i, x i ^ α i →
  ∃ γ : Fin n → ℕ, ∀ i, r * γ i = α i

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialPowMemSpanLifts : Prop := ∀ (k K : Type u) [CommRing k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] (π : IdealSheaf k K)
  (U : PointSpace k K) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (H : Finset c.A) (lf : c.A → c.S),
  (∀ a ∈ H, Ideal.Quotient.mk _ (lf a) = c.fch.ι a) →
  (∀ R ∈ spec c.A, π R ⊆ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R (spanIn R ((fun a => ((a : c.A) : K)) '' (H : Set c.A)))) →
  ∃ (M : ℕ) (b : c.A → c.S), (∏ i, c.C.coord i ^ c.C.α i) ^ M - ∑ a ∈ H, b a * lf a ∈ Ideal.span {c.C.definingEquation p}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.SupNormOnBallEqSupGenerators (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] {p : ℕ} [Fact p.Prime]
  {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → k) {l : ℕ}
  (F : EquivariantBoundaryVariety k K l) (V : PointSpace k K),
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t → MonicPolynomialsHaveRoots Vp → (∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) →
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace V →
  ∀ (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) V) (I : IdealSheaf k K) (H : Finset c.A) (lf : c.A → c.S),
    (∀ a ∈ H, Ideal.Quotient.mk _ (lf a) = c.fch.ι a) →
    (∀ R ∈ spec c.A, I R = spanIn R ((fun a => ((a : c.A) : K)) '' (H : Set c.A))) →
  ∀ (P : UntiltPoint Vp k K t) (j : c.S →+* WittVector p O) (τ : Fin c.n → O),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) P j τ → IsDistinguished Vp (j (c.C.definingEquation p)) → ∀ r : NNReal, r < 1 →
    sSup {x | ∃ Q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id k K) P Q r false ∧
      x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I Q} =
      ((H.sup fun a => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall Vp c.C j r (lf a) : NNReal) : ℝ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.UntiltIdealNormEqMonomialNorm : Prop := ∀ (k K : Type u) [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {p : ℕ} [Fact p.Prime]
  {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → k) {l : ℕ}
  (F : EquivariantBoundaryVariety k K l) (V : PointSpace k K) (T : IdealSheaf k K) (r₀ : ℕ),
  (∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace V → IsInvertibleMonomialIdeal F V T →
  (∀ R ∈ V, ∀ g, T R = spanIn R {g} → pullback F.X F.π R = spanIn R {g ^ r₀}) → 0 < r₀ →
  ∀ (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) V) (γ : Fin c.n → ℕ), (∀ i, r₀ * γ i = c.C.α i) →
  ∀ (P : UntiltPoint Vp k K t) (j : c.S →+* WittVector p O) (τ : Fin c.n → O),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) P j τ → IsDistinguished Vp (j (c.C.definingEquation p)) →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P = (untiltNorm Vp (j (c.C.definingEquation p)) (j (∏ i, c.C.coord i ^ γ i)) : ℝ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall
