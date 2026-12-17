import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToricData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ToroidalZariskiCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SubalgebraToricChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant (nonnegOrthant)
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ToroidalChartOfZariskiChart : Prop :=
  FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (π : IdealSheaf Λ K) (U : PointSpace Λ K) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U)
    (r : ℕ) (ex : Fin r → Fin c.n) (e : Fin r → Kˣ),
    Function.Injective ex → (∀ j, ex j ∈ c.C.xs) → (∀ i ∈ c.C.xs, ∃ j, ex j = i) →
    (∀ j, (e j : K) = ((c.xA (ex j) : c.A) : K)) →
    ∃ T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SubalgebraToricChart p c.A (nonnegOrthant r) e (fun j => (c.C.α (ex j) : ℤ)),
      ∀ l, ∃ i, i ∉ c.C.xs ∧ T.y l = ((c.xA i : c.A) : K)

def ZariskiChartOfFreeToroidalChart : Prop :=
  FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K₂ : Type u) [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂] (A : Subalgebra Λ K₂) (r : ℕ)
    (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → K₂ˣ) (α : Fin r → ℤ) (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SubalgebraToricChart p A Q e α)
    (s' k : ℕ) (q : Fin s' → Fin r → ℤ) (w : Fin k → Fin r → ℤ) (a : Fin s' → ℕ) (v : Fin k → ℤ),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A →
    (∀ z : Fin r → ℤ, ∃! uv : (Fin s' → ℤ) × (Fin k → ℤ), z = ∑ l, uv.1 l • q l + ∑ m, uv.2 m • w m) →
    (∀ z, z ∈ Q ↔ ∃ (u : Fin s' → ℕ) (v' : Fin k → ℤ), z = ∑ l, (u l : ℤ) • q l + ∑ m, v' m • w m) →
    α = ∑ l, (a l : ℤ) • q l + ∑ m, v m • w m → (∀ l, 1 ≤ a l) → 0 < s' →
    ∀ d₀ ∈ A, d₀ ≠ 0 → ∀ (π₂ : IdealSheaf Λ K₂) (U₂ : PointSpace Λ K₂),
    (∀ R ∈ spec (away A d₀), R ∈ U₂ ∧ π₂ R = spanIn R {unitMonomial e α}) →
    ∃ c'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π₂ U₂, c''.A = away A d₀ ∧
      (∀ l, (∃ l', ((c''.xA l : c''.A) : K₂) = unitMonomial e (q l')) ∨
        (∃ m, ((c''.xA l : c''.A) : K₂) = unitMonomial e (w m)) ∨
        (l ∉ c''.C.xs ∧ ∃ j, ((c''.xA l : c''.A) : K₂) = T.y j)) ∧
      ((∏ l, c''.xA l ^ c''.C.α l : c''.A) : K₂) * unitMonomial e (∑ m, v m • w m) = unitMonomial e α

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
