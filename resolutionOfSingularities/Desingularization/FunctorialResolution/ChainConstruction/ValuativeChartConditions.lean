import Desingularization.FunctorialResolution.ChainConstruction.ValuationBounds
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient

noncomputable section

def IsValuativeChart {k R : Type u} [Field k] [CommRing R] [Algebra k R] (t : R)
    (Bd : ∀ (κ : Type u) [Field κ] [Algebra k κ], (R →ₐ[k] HahnRing κ) → ℝ → Prop) {A₁ : Type u} [CommRing A₁]
    [Algebra k A₁] (t₁ : A₁) (JS : Ideal A₁) (N : ℕ) (u : R) (u₁ : A₁)
    (Φ : Localization.Away u ≃+* Localization.Away u₁) : Prop :=
  IsNoetherianRing A₁ ∧ IsIntegrallyClosed A₁ ∧ Algebra.FiniteType k A₁ ∧ t₁ ∈ nonZeroDivisors A₁ ∧
    (∀ c : k, Φ (algebraMap R _ (algebraMap k R c)) = algebraMap A₁ _ (algebraMap k A₁ c)) ∧
    Φ (algebraMap R _ t) = algebraMap A₁ _ t₁ ∧ t₁ ^ N ∈ JS ∧ NormalizedBlowupRegularOver JS t₁ ∧
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (η : R →ₐ[k] HahnRing κ) (η₁ : A₁ →ₐ[k] HahnRing κ)
      (hu : IsUnit ((η : R →+* HahnRing κ) u)),
      (∀ a : A₁, η₁ a = IsLocalization.Away.lift u hu (Φ.symm (algebraMap A₁ _ a))) →
      0 < hahnNorm (η t) → hahnNorm (η t) < 1 → ∃ r, Bd κ η r ∧ setNorm η₁ (JS : Set A₁) = r

def ValuationIdealIsIntegralClosureOnCharts : Prop :=
  ∀ (k R : Type u) [Field k] [CommRing R] [Algebra k R] (t : R)
    (Bd : ∀ (κ : Type u) [Field κ] [Algebra k κ], (R →ₐ[k] HahnRing κ) → ℝ → Prop),
    (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : R →ₐ[k] HahnRing κ,
      0 < hahnNorm (η t) → hahnNorm (η t) < 1 → ∀ r r', Bd κ η r → Bd κ η r' → r = r') →
    (∀ 𝔭 : Ideal R, 𝔭.IsPrime → t ∈ 𝔭 →
      ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra k A₁) (t₁ : A₁) (JS : Ideal A₁) (N : ℕ) (u : R) (u₁ : A₁)
        (Φ : Localization.Away u ≃+* Localization.Away u₁), u ∉ 𝔭 ∧ IsValuativeChart t Bd t₁ JS N u u₁ Φ) →
    ∀ (A₁ : Type u) [CommRing A₁] [Algebra k A₁] (t₁ : A₁) (JS : Ideal A₁) (N : ℕ) (u : R) (u₁ : A₁)
      (Φ : Localization.Away u ≃+* Localization.Away u₁), IsValuativeChart t Bd t₁ JS N u u₁ Φ →
      Ideal.map (Φ : Localization.Away u →+* Localization.Away u₁)
          (Ideal.map (algebraMap R (Localization.Away u)) (Ideal.span (boundedValuationSet t Bd))) =
        Ideal.span (integralClosureOfIdeal (Ideal.map (algebraMap A₁ (Localization.Away u₁)) JS))

def NormalizedBlowupRegularOverIntegralClosure : Prop :=
  ∀ (A₁ : Type u) [CommRing A₁] (t₁ : A₁) (JS : Ideal A₁) (N : ℕ) (u₁ : A₁), IsNoetherianRing A₁ →
    IsIntegrallyClosed A₁ → t₁ ∈ nonZeroDivisors A₁ → t₁ ^ N ∈ JS → NormalizedBlowupRegularOver JS t₁ →
    NormalizedBlowupRegularOver (Ideal.span (integralClosureOfIdeal (Ideal.map (algebraMap A₁ (Localization.Away u₁)) JS)))
      (algebraMap A₁ (Localization.Away u₁) t₁)

def NormalizedBlowupRegularOverIsLocal : Prop :=
  ∀ (R : Type u) [CommRing R] (t : R) (J : Ideal R),
    (∀ 𝔭 : Ideal R, 𝔭.IsPrime → t ∈ 𝔭 →
      ∃ (A₁ : Type u) (_ : CommRing A₁) (t₁ : A₁) (u : R) (u₁ : A₁) (Φ : Localization.Away u ≃+* Localization.Away u₁)
        (J₁ : Ideal (Localization.Away u₁)), u ∉ 𝔭 ∧ Φ (algebraMap R _ t) = algebraMap A₁ _ t₁ ∧
        Ideal.map (Φ : Localization.Away u →+* Localization.Away u₁) (Ideal.map (algebraMap R _) J) = J₁ ∧
        NormalizedBlowupRegularOver J₁ (algebraMap A₁ _ t₁)) →
    NormalizedBlowupRegularOver J t

end

end Desingularization.FunctorialResolution.ChainConstruction
