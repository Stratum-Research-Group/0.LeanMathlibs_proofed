import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.RegularModelOfCenter
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RefinedStandardForm
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.TaylorExpansionConditions
open IntermediateField Polynomial
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps

def ExistsNormalModel (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ) : Prop :=
  ∀ (l K : IntermediateField k Ω) (T a : Ω) (j d : ℕ) (κ : ℝ≥0) (ψ : Finset (Polynomial Ω)), LocalUniformizationAbove w l →
    Desingularization.SemistableReduction.RegularModels.IsValuedFunctionFieldOverGround k (restrict w l) → Transcendental l T → HasSameRationalRankAndResidueTranscendenceDegree w l (l ⊔ k⟮T⟯) → K = l ⊔ k⟮T⟯ → w T ≤ 1 → 0 < j →
    a ∈ l → w a ≤ 1 → (∀ P ∈ ψ, P ≠ 0 ∧ ∀ i, P.coeff i ∈ l ∧ w (P.coeff i) ≤ 1) →
    w (p : Ω) < κ → κ ≤ 1 → w (p : Ω) ≤ w (T ^ p ^ j - a) ^ 2 →
    w (T ^ p ^ j - a) < κ ^ 2 → (∀ c ∈ l, κ ≤ w (a - c ^ p)) →
    (∀ P : Polynomial Ω, P ≠ 0 → Coefficients l P → P.natDegree < p ^ j → ∀ τ, P.eval τ = 0 → κ ≤ w (T - τ) ^ p ^ j) →
    count (productOfFactors ψ) (fun τ => w (T - τ) ^ p ^ j ≤ w (T ^ p ^ j - a)) ≤ d →
    LiesBelow k Ω w l (fun U' d' => w U' < 1 ∧ p * d' ≤ d) →
    ∀ A, IsAffine w l A → ∀ Ψ : Finset Ω, (∀ a ∈ Ψ, a ∈ l ∧ a ≠ 0) →
      ∃ C : MonomialChart w K, C.HasDenominatorsOver (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) {T}) ∧ (∀ a ∈ Ψ, C.HasCenterOn a) ∧
        (∀ P ∈ ψ, C.monomial (P.eval T)) ∧ ∃ β, C.monomial β ∧ w β ≤ w (T ^ p ^ j - a) ∧ (T ^ p ^ j - a) / β ∈ C.R

def ExistsSmoothModelOfCountable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ) : Prop :=
  ∀ (l : IntermediateField k Ω) (A : Subalgebra (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) Ω) (T a : Ω) (ψ : Polynomial Ω) (j : ℕ) (κ : ℝ≥0),
    (∀ g ∈ A, g ∈ l ∧ w g ≤ 1) → w T ≤ 1 → a ∈ A → ψ ≠ 0 → (∀ i, ψ.coeff i ∈ A) → T ^ p ^ j ≠ a → 0 < j →
    κ ≤ 1 → w (p : Ω) ≤ w (T ^ p ^ j - a) ^ 2 → w (T ^ p ^ j - a) < κ ^ 2 →
    (∀ P : Polynomial Ω, P ≠ 0 → Coefficients l P → P.natDegree < p ^ j → ∀ τ, P.eval τ = 0 → κ ≤ w (T - τ) ^ p ^ j) →
    ∃ (N : Finset Ω) (m : ℕ), (∀ n ∈ N, n ∈ A ∧ n ≠ 0) ∧
      p ^ j * m ≤ count ψ (fun τ => w (T - τ) ^ p ^ j ≤ w (T ^ p ^ j - a)) ∧
      ∀ (R : Subalgebra (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) Ω) (_ : A ≤ R) (Θ : R →ₐ[Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w] PowerSeries Ω) (r : ℝ≥0), 0 < r → r < κ →
        (∀ f i, w (PowerSeries.coeff i (Θ f)) ≤ 1) →
        (∀ f : R, (f : Ω) = a →
          HighestTerm w r (PowerSeries.C (T ^ p ^ j) - Θ f) 1 (w (T ^ p ^ j - a))) →
        (∀ f : R, (f : Ω) ∈ N → w (PowerSeries.coeff 0 (Θ f) - (f : Ω)) ≤ r * w (f : Ω) ∧
          ∀ i, w (PowerSeries.coeff i (Θ f)) ≤ w (f : Ω)) →
        ∀ φ : Polynomial R, φ.map R.val.toRingHom = ψ →
          ∃ γ, 0 < γ ∧ HighestTerm w r (φ.eval₂ Θ.toRingHom (PowerSeries.C T)) m γ

def ExistsSmoothModelOfCountableForAll : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun p k _ Ω _ _ w => ExistsSmoothModelOfCountable k Ω w p

def ExistsNormalModelForAll : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun p k _ Ω _ _ w => ExistsNormalModel k Ω w p

def ExistsSmoothModelOfReduced : Prop :=
  ExistsNormalModelForAll.{u} → AllReturnToModel.{u} → AllRamifiedReducible.{u} → AllRootReducible.{u} → AllAffineTwoReducible.{u} → AllAffineThreeReducible.{u} → ExistsSmoothModelForAll.{u}

def ExistsModelOfHenselization : Prop := AllAffineTwoReducible.{u} → ExistsModelOverHenselizationForAll.{u}

def ExistsModelOfConstantExtension : Prop := AllAffineOneReducible.{u} → AllRamifiedReducible.{u} → AllRootReducible.{u} → AllConstantReducible.{u}

def ExistsSmoothModelOfNormal : Prop := AllResidueReducible.{u} → ExistsSmoothModelOfCountableForAll.{u} → ExistsNormalModelForAll.{u}

theorem allHaveSemistableModel_of_reductions (hGl : GluesLocalModelsForAll.{u}) (hExistsCenterForAll : ExistsCenterForAll.{u}) (hExistsRegModelOfCenter : ExistsRegularModelOfCenterForAll.{u}) (hRet : AllReturnToModel.{u}) (hSubcaseImplication : SubcaseImplication.{u}) (hD : DescendsAlongFiniteExtensionForAll.{u}) (hP : InductionOnRationalRankForAll.{u})
    (hI : IsHenselizationInvariantForAll.{u}) (hA1 : AllAffineOneReducible.{u}) (hRC : AllRamifiedReducible.{u}) (hRootReducible : AllRootReducible.{u}) (hA2 : AllAffineTwoReducible.{u}) (hA3 : AllAffineThreeReducible.{u})
    (hK1 : AllResidueReducible.{u}) (hCt : ExistsSmoothModelOfCountableForAll.{u}) (hC : ExistsModelOfConstantExtension.{u}) (hH : ExistsModelOfHenselization.{u}) (hN : ExistsSmoothModelOfNormal.{u}) (hR : ExistsSmoothModelOfReduced.{u}) : AllHaveSemistableModel.{u} :=
  forall_of_steps hGl hExistsCenterForAll (hSubcaseImplication hExistsRegModelOfCenter hRC hRet) (hR (hN hK1 hCt) hRet hRC hRootReducible hA2 hA3) (hH hA2) (hC hA1 hRC hRootReducible) hD hP hI

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps
