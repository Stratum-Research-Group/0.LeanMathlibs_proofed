import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.StandardModelRefinement
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartCoordinates
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def Coefficients (l : IntermediateField k Ω) (ψ : Polynomial Ω) : Prop := ∀ i, ψ.coeff i ∈ l

def CoefficientFamily (l : IntermediateField k Ω) (ψ : Finset (Polynomial Ω)) : Prop := ∀ P ∈ ψ, Coefficients l P

def LeadingTermNeZero (ψ : Finset (Polynomial Ω)) : Prop := ∀ P ∈ ψ, P ≠ 0

noncomputable def productOfFactors (ψ : Finset (Polynomial Ω)) : Polynomial Ω := ∏ P ∈ ψ, P

noncomputable def taylorCoefficients (a : Ω) (ψ : Finset (Polynomial Ω)) : Finset (Polynomial Ω) := by
  classical exact ψ.image (taylor a)

def StandardForm (l : IntermediateField k Ω) (U : Ω) : Prop :=
  IsValuedFunctionFieldOverGround k (restrict w l) ∧ Transcendental l U ∧ HasSameRationalRankAndResidueTranscendenceDegree w l (l ⊔ k⟮U⟯) ∧
    (w U < 1 ∨ (w U = 1 ∧ ∀ c ∈ l, 1 ≤ w (U - c)))

def IsGoodModel {K : IntermediateField k Ω} (C : MonomialChart w K) (A : Subalgebra (valuationRing k w) Ω) (U : Ω) (Ψ : Finset Ω)
    (ψ : Finset (Polynomial Ω)) : Prop :=
  C.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {U}) ∧ (∀ a ∈ Ψ, C.HasCenterOn a) ∧ (∀ P ∈ ψ, C.monomial (P.eval U)) ∧
    (w U < 1 → ∃ β, C.monomial β ∧ w β = w U ∧ U / β ∈ C.R)

def OutsidePrimeLocus (l : IntermediateField k Ω) (U : Ω) (ψ : Finset (Polynomial Ω))
    (P : ∀ K : IntermediateField k Ω, MonomialChart w K → Prop) : Prop :=
  ∀ K, K = l ⊔ k⟮U⟯ → ∀ A, IsAffine w l A → ∀ Ψ : Finset Ω, (∀ a ∈ Ψ, a ∈ l ∧ a ≠ 0) →
    ∃ C : MonomialChart w K, IsGoodModel w C A U Ψ ψ ∧ P K C

def HasSmallValuation (l : IntermediateField k Ω) (U : Ω) (h : Polynomial Ω) : Prop :=
  (∀ i, h.coeff i ∈ l ∧ w (h.coeff i) ≤ 1) ∧ w (h.eval U) < 1

def MemValueSet {K : IntermediateField k Ω} (C : MonomialChart w K) (f : Ω) (ρ : ℝ≥0) : Prop :=
  ∃ β, C.monomial β ∧ w β < ρ ∧ f / β ∈ C.R

def OutsideLocusAtZero (l : IntermediateField k Ω) (U : Ω) (ψ : Finset (Polynomial Ω)) : Prop := OutsidePrimeLocus w l U ψ fun _ _ => True

def OutsideLocus (l : IntermediateField k Ω) (U : Ω) (ψ : Finset (Polynomial Ω)) : Prop :=
  ∀ h, HasSmallValuation w l U h → OutsidePrimeLocus w l U ψ fun _ C => C.IsContainedInFull (h.eval U)

def OutsideAffineLocus (l : IntermediateField k Ω) (U : Ω) (ψ : Finset (Polynomial Ω)) (f : Ω) (ρ : ℝ≥0) : Prop :=
  OutsidePrimeLocus w l U ψ fun _ C => MemValueSet w C f ρ

def OutsideAffineHenselizationLocus (l : IntermediateField k Ω) (U : Ω) (ψ : Finset (Polynomial Ω)) (f : Ω) (ρ : ℝ≥0) : Prop :=
  ∀ h, HasSmallValuation w l U h → OutsidePrimeLocus w l U ψ fun _ C => MemValueSet w C f ρ ∧ C.IsContainedInFull (h.eval U)

def ChartData (p : ℕ) (l : IntermediateField k Ω) (U a : Ω) (j : ℕ) (ρ : ℝ≥0) : Prop :=
  a ∈ l ∧ w (U ^ p ^ j - a) < ρ ^ p ^ j ∧ ∀ i < j, ∀ b ∈ l, ρ ^ p ^ i ≤ w (U ^ p ^ i - b)

def FarFromRoots (f : Polynomial Ω) (a : Ω) (ρ : ℝ≥0) : Prop :=
  f.eval a = 0 ∧ (derivative f).eval a ≠ 0 ∧
    ∀ i, 2 ≤ i → w ((hasseDeriv i f).eval a) * ρ ^ (i - 1) ≤ w ((derivative f).eval a)

noncomputable def heightFunction (l : IntermediateField k Ω) : IntermediateField k Ω := adjoin k (henselization w l)

noncomputable def separableDegree (l : IntermediateField k Ω) (ψ : Polynomial Ω) : ℕ :=
  (ψ.roots.map fun τ => (minpoly (heightFunction w l) τ).natDegree).sum

def HighestTerm (r : ℝ≥0) (F : PowerSeries Ω) (n : ℕ) (γ : ℝ≥0) : Prop :=
  w (PowerSeries.coeff n F) * r ^ n = γ ∧ (∀ i, w (PowerSeries.coeff i F) * r ^ i ≤ γ) ∧
    ∀ i, n < i → w (PowerSeries.coeff i F) * r ^ i < γ

noncomputable def count (ψ : Polynomial Ω) (P : Ω → Prop) : ℕ := by
  classical exact Multiset.card (ψ.roots.filter P)

end

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def LiesBelow (l : IntermediateField k Ω) (Q : Ω → ℕ → Prop) : Prop :=
  ∀ (l' : IntermediateField k Ω) (U' : Ω) (ψ' : Finset (Polynomial Ω)), Algebra.trdeg k l' = Algebra.trdeg k l →
    StandardForm w l' U' → LeadingTermNeZero ψ' → CoefficientFamily l' ψ' → Q U' (listPotential w l' U' ψ') → OutsideLocus w l' U' ψ'

def DomainCondition : Prop :=
  ∀ (l : IntermediateField k Ω) (U : Ω) (ψ : Finset (Polynomial Ω)), LocalUniformizationAbove w l → StandardForm w l U → LeadingTermNeZero ψ → CoefficientFamily l ψ →
    w U < 1 → listPotential w l U ψ = 0 → OutsideLocusAtZero w l U ψ

def ExpansionCondition : Prop :=
  ∀ (l : IntermediateField k Ω) (U a : Ω) (j : ℕ) (ψ : Finset (Polynomial Ω)), LocalUniformizationAbove w l → StandardForm w l U → LeadingTermNeZero ψ →
    CoefficientFamily l ψ → 0 < j → ChartData w p l U a j (dist w U l) → (∃ c ∈ l, ∀ b ∈ l, w b ≠ w (U - c)) →
    LiesBelow k Ω w l (fun _ d => p * d ≤ listPotential w l U ψ) →
    OutsideAffineLocus w l U ψ (U ^ p ^ j - a) (dist w U l ^ p ^ j)

def CountCondition : Prop :=
  ∀ (l : IntermediateField k Ω) (U a : Ω) (j : ℕ) (ψ : Finset (Polynomial Ω)), LocalUniformizationAbove w l → StandardForm w l U → LeadingTermNeZero ψ →
    CoefficientFamily l ψ → 0 < j → ChartData w p l U a j (dist w U l) → (∀ c ∈ l, ∃ b ∈ l, w b = w (U - c)) →
    LiesBelow k Ω w l (fun U' d => w U' < 1 ∧ p * d ≤ listPotential w l U ψ) →
    OutsideAffineLocus w l U ψ (U ^ p ^ j - a) (dist w U l ^ p ^ j)

def IsHenselizationClosed : Prop :=
  ∀ (l : IntermediateField k Ω) (U : Ω) (ψ : Finset (Polynomial Ω)),
    (w U < 1 → OutsideLocusAtZero w l U ψ → OutsideLocus w l U ψ) ∧
    (∀ (a : Ω) (j : ℕ) (ρ : ℝ≥0), ρ ≤ 1 → ChartData w p l U a j ρ →
      (w U < 1 ∨ (w U = 1 ∧ ρ = 1)) →
      OutsideAffineLocus w l U ψ (U ^ p ^ j - a) (ρ ^ p ^ j) → OutsideAffineHenselizationLocus w l U ψ (U ^ p ^ j - a) (ρ ^ p ^ j)) ∧
    (∀ (a : Ω) (ρ : ℝ≥0), a ∈ l → w (U - a) < ρ → ρ ≤ w U → w U ≤ 1 →
      OutsideLocusAtZero w l (U - a) (taylorCoefficients a ψ) → OutsideAffineLocus w l U ψ (U - a) ρ)

def IsConstant : Prop :=
  ∀ (l : IntermediateField k Ω) (U τ : Ω), IsIntegral l τ → w (U - τ) < dist w U l →
    ∃ (j : ℕ) (a : Ω) (f : Polynomial Ω), Coefficients l f ∧ FarFromRoots w f a (dist w U l ^ p ^ j) ∧
      ChartData w p (l ⊔ k⟮a⟯) U a j (dist w U l) ∧
      ∀ τ', IsIntegral l τ' → w (U - τ') < dist w U l → a ∈ heightFunction w l ⊔ k⟮τ'⟯

def DescentCondition : Prop :=
  ∀ (l : IntermediateField k Ω) (U a : Ω) (q : ℕ) (ρ : ℝ≥0) (f : Polynomial Ω) (ψ : Finset (Polynomial Ω)),
    LocalUniformizationAbove w l → StandardForm w l U → CoefficientFamily l ψ → Coefficients l f → ρ ≤ 1 → FarFromRoots w f a ρ → w (U ^ q - a) < ρ →
    OutsideAffineHenselizationLocus w (l ⊔ k⟮a⟯) U ψ (U ^ q - a) ρ → OutsideLocus w l U ψ

def DecreasesInvariant : Prop :=
  ∀ (l : IntermediateField k Ω) (U : Ω), StandardForm w l U →
    (∀ τ, IsIntegral l τ → w (U - τ) ≤ dist w U l → ∃ τ', IsIntegral l τ' ∧ w (U - τ') < dist w U l) ∧
    ∀ a, IsIntegral l a → Algebra.trdeg k (l ⊔ k⟮a⟯ : IntermediateField k Ω) = Algebra.trdeg k l ∧
      IsValuedFunctionFieldOverGround k (restrict w (l ⊔ k⟮a⟯)) ∧
      (dist w U l ≤ dist w U (l ⊔ k⟮a⟯) → StandardForm w (l ⊔ k⟮a⟯) U ∧ dist w U (l ⊔ k⟮a⟯) = dist w U l) ∧
      (w (U - a) < 1 → StandardForm w (l ⊔ k⟮a⟯) (U - a)) ∧
      ∀ ψ : Finset (Polynomial Ω), LeadingTermNeZero ψ → CoefficientFamily l ψ → listPotential w (l ⊔ k⟮a⟯) U ψ ≤ listPotential w l U ψ ∧
        listPotential w (l ⊔ k⟮a⟯) (U - a) (taylorCoefficients a ψ) = listPotential w (l ⊔ k⟮a⟯) U ψ ∧
        (w (U - a) < dist w U l →
          (∀ τ', IsIntegral l τ' → w (U - τ') < dist w U l → a ∈ heightFunction w l ⊔ k⟮τ'⟯) →
          0 < listPotential w (l ⊔ k⟮a⟯) U ψ → separableDegree w (l ⊔ k⟮a⟯) (productOfFactors (taylorCoefficients a ψ)) < separableDegree w l (productOfFactors ψ))

def ReducedPart : Prop :=
  ∀ (l : IntermediateField k Ω) (U : Ω) (ψ : Finset (Polynomial Ω)), LocalUniformizationType k Ω w l → StandardForm w l U → LeadingTermNeZero ψ →
    CoefficientFamily l ψ → OutsideLocus w l U ψ

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
