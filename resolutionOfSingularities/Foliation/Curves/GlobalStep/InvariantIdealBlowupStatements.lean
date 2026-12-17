import Foliation.Curves.GlobalStep.FramesInvariantIdealsPresentations

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep

universe u

def ClosureIdealBlowupIsModel : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W V : Model k K),
    HasCoherentNonGoodLocus D X → IsPrincipalizingBlowupModel D X W → IsOpenSubspace V W →
    ∀ c : IdealSheaf k K, IsCosupportedInNonGoodLocus D X V c →
      IsCoherentIdeal W (extendByClosure V c) ∧ (∀ R ∈ V, extendByClosure V c R = c R) ∧ IsCosupportedIn W (extendByClosure V c) (nonGoodIdealPullback D X) ∧
      IsPrincipalizingBlowupModel D X (normalizedBlowup W (extendByClosure V c)) ∧
      normalizedBlowup V c = preimageModel (normalizedBlowup W (extendByClosure V c)) V ∧ IsOpenSubspace (normalizedBlowup V c) (normalizedBlowup W (extendByClosure V c))

def InvariantIdealBasicProperties : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W V : Model k K),
    HasCoherentNonGoodLocus D X → IsPrincipalizingBlowupModel D X W → IsPreGood D X W V →
      (∀ c : IdealSheaf k K, IsCosupportedInNonGoodLocus D X V c → (IsInvariantIdeal D X W V c ↔ IsInvariantIdealExponentOne D X W V c)) ∧
      (∀ c : IdealSheaf k K, IsCosupportedInNonGoodLocus D X V c → (∀ R ∈ V, IsPrincipalAt c R) → IsInvariantIdeal D X W V c) ∧
      (∀ c₁ c₂ : IdealSheaf k K, IsCosupportedInNonGoodLocus D X V c₁ → IsCosupportedInNonGoodLocus D X V c₂ → IsInvariantIdeal D X W V c₁ → IsInvariantIdeal D X W V c₂ →
        IsInvariantIdeal D X W V (addIdeal c₁ c₂) ∧ IsInvariantIdeal D X W V (mulIdeal c₁ c₂))

def BlowupOfInvariantIdealPreGood : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W V : Model k K),
    HasCoherentNonGoodLocus D X → IsPrincipalizingBlowupModel D X W → IsPreGood D X W V →
    ∀ c : IdealSheaf k K, IsCosupportedInNonGoodLocus D X V c → IsInvariantIdeal D X W V c →
      IsBlowupPreGood D X W V c ∧
      ∀ m : ℕ, 0 < m → ∀ R'' ∈ normalizedBlowup V c, ∀ R ∈ V, Dominates R'' R → ∀ G : K, IsDeltaLocalEquation D X W m R G →
        IsDeltaLocalEquation D X (normalizedBlowup W (extendByClosure V c)) m R'' G

def DerivationBracketIdealsExist : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W V : Model k K),
    HasCoherentNonGoodLocus D X → IsPrincipalizingBlowupModel D X W → IsPreGood D X W V →
    ∀ m : ℕ, 0 < m → (∀ R ∈ V, ∃ G : K, IsDeltaLocalEquation D X W m R G) →
    ∀ a : IdealSheaf k K, IsCosupportedInNonGoodLocus D X V a →
      (∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (ch : KummerChart D X W V L)
        (r' : ℕ) (f : Fin r' → K), IsGeneratedOn ch.A a (Set.range f) → ∀ (j : ℕ) (i : Fin r'),
          (∃ x ∈ ch.A, algebraMap K L x = ((⇑ch.δ)^[j] (algebraMap K L (f i))) ^ ch.m) ∧
          ∀ i₀ : Fin ch.r, ch.T i₀ ∈ ch.A →
            ∃ x ∈ ch.A, algebraMap K L x = (ch.t i₀ ^ j * (⇑ch.δ)^[j] (algebraMap K L (f i))) ^ ch.m) ∧
      (∃ aK : ℕ → IdealSheaf k K, IsBracketPowerFamily D X W V m a aK) ∧
      ∀ Iτ : IdealSheaf k K, IsCosupportedInNonGoodLocus D X V Iτ → (∀ R ∈ V, IsPrincipalAt Iτ R) →
        ∃ aT : IdealSheaf k K, IsTwistedBracketPower D X W V m a Iτ aT

def PrincipalisationByDescentBlowup : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W V : Model k K),
    HasCoherentNonGoodLocus D X → IsPrincipalizingBlowupModel D X W → IsPreGood D X W V →
    ∀ m : ℕ, 0 < m → (∀ R ∈ V, ∃ G : K, IsDeltaLocalEquation D X W m R G) →
    ∀ a : IdealSheaf k K, IsCosupportedInNonGoodLocus D X V a →
    ∀ aK : ℕ → IdealSheaf k K, IsBracketPowerFamily D X W V m a aK →
    ∀ k₀ : ℕ, (∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (ch : KummerChart D X W V L),
        ch.m = m → ∀ (r' : ℕ) (f : Fin r' → K), IsGeneratedOn ch.A a (Set.range f) → ch.derivativeIdeal f (k₀ + 1) = ch.derivativeIdeal f k₀) →
      IsCosupportedInNonGoodLocus D X V (bracketInvariantIdeal aK k₀) ∧ IsCosupportedIn V (bracketInvariantIdeal aK k₀) a ∧ IsBlowupPreGood D X W V (bracketInvariantIdeal aK k₀) ∧
      (∀ R'' ∈ normalizedBlowup V (bracketInvariantIdeal aK k₀), IsPrincipalAt (pullback V a) R'') ∧
      ∀ R'' ∈ normalizedBlowup V (bracketInvariantIdeal aK k₀), ∀ (e : ℕ → K) (n : K),
        (∀ j ≤ k₀, e j ≠ 0 ∧ pullback V (aK j) R'' = spanIn R'' {e j}) →
        n ≠ 0 → pullback V (bracketSumProdErase aK k₀) R'' = spanIn R'' {n} →
          (∏ j ∈ Finset.range (k₀ + 1), e j) / n ∈ R'' ∧
          ∀ R ∈ V, Dominates R'' R → ∀ G : K, IsDeltaLocalEquation D X W m R G →
            IsDeltaLocalEquation D X (normalizedBlowup W (extendByClosure V (bracketInvariantIdeal aK k₀))) m R'' (G * n / ∏ j ∈ Finset.range (k₀ + 1), e j)

end Foliation.Curves.GlobalStep
