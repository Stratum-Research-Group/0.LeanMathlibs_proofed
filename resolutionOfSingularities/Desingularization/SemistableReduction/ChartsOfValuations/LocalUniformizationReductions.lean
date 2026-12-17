import Desingularization.SemistableReduction.ChartsOfValuations.ChartExistenceProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ExistsToricRefinement : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (Ψ : Finset Ω), (∀ ψ ∈ Ψ, C.IsMonomial ψ) →
    ∃ C' : MonomialChart w K, C.IsDominatedBy C' ∧ (∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ) ∧ (∀ ψ ∈ Ψ, ∀ φ ∈ Ψ, C'.IsAdaptedMonomial (ψ / φ)) ∧
      (∀ i, ∃ a, C'.x i = laurentMonomial C.x a) ∧ C'.HasParameters C'.x C.y ∧ C'.HasResidueCoords C.W ∧
      C'.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range C'.x))

def ToricChartAdjoin : Prop :=
  ∀ (l : IntermediateField k Ω) (C : MonomialChart w l) (U : Ω), w U < 1 → Transcendental l U →
    SameRatRankResTrdeg w l (l ⊔ k⟮U⟯) → ∀ S : Finset (Option (Fin C.r) → ℤ),
    (∀ a ∈ S, w (laurentMonomial (fun o => Option.elim o U C.x) a) < 1) →
    ∃ (C' : MonomialChart w (l ⊔ k⟮U⟯)) (ζ : Ω) (h : Polynomial Ω) (n : Option (Fin C.r) → ℤ),
      ζ = laurentMonomial (fun o => Option.elim o U C.x) n ∧ w ζ = 1 ∧ IsResidueMinpolyLift w C.R ζ h ∧
      (∀ i, ∃ a, C'.x i = laurentMonomial (fun o => Option.elim o U C.x) a) ∧
      C'.HasParameters C'.x (Fin.snoc (α := fun _ => Ω) C.y (h.eval ζ)) ∧
      C'.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k (insert ζ (Set.range C'.x))) ∧
      (∀ a, ∃ (α : Fin C'.r → ℤ) (β : ℤ), laurentMonomial (fun o => Option.elim o U C.x) a = laurentMonomial C'.x α * ζ ^ β ∧
        ((a ∈ S ∨ ∃ o, a = Pi.single o 1) → ∀ j, 0 < α j)) ∧
      ∀ A, C.HasMonomialDenominatorsOver A → C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {U})

def ExistsChartOfAdjoinHenselRoot : Prop :=
  ∀ (K K' : IntermediateField k Ω) (C : MonomialChart w K) (G : Polynomial Ω) (θ₀ θ : Ω), K' = K ⊔ k⟮θ⟯ →
    IsHenselianRoot w C.R G θ₀ θ →
    ∃ C' : MonomialChart w K', C'.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k {θ}) ∧ C'.HasParameters C.x C.y ∧ C'.HasResidueCoords C.W ∧
      (∀ f ∈ K, f ∈ C'.R ↔ f ∈ C.R) ∧ (∀ f, C.IsMonomial f → C'.IsMonomial f) ∧ (∀ f, C.IsMultipleOfFullMonomial f → C'.IsMultipleOfFullMonomial f) ∧
      ∀ A, C.HasMonomialDenominatorsOver A → C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {θ})

def DescendChartOfMinDegree : Prop :=
  ∀ (K K' : IntermediateField k Ω) (A : Subalgebra k Ω) (G : Polynomial Ω) (θ₀ θ : Ω), K ≤ K' →
    A ≤ K.toSubalgebra → IsHenselianRoot w A G θ₀ θ → G.natDegree ≤ (minpoly K θ).natDegree →
    ∀ C' : MonomialChart w K', C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {θ}) → C'.IsMultipleOfFullMonomial (G.eval θ₀) →
    ∃ C : MonomialChart w K, C.IsDescentOfAdjoin C' A θ

def DescendChart : Prop :=
  ∀ (K K' : IntermediateField k Ω) (A : Subalgebra k Ω) (G : Polynomial Ω) (θ₀ θ : Ω), K ≤ K' →
    A ≤ K.toSubalgebra → IsHenselianRoot w A G θ₀ θ →
    ∀ C' : MonomialChart w K', C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {θ}) → C'.IsMultipleOfFullMonomial (G.eval θ₀) →
    C'.MinimalDegreeOrNormalDenominators K A G.natDegree θ → ∃ C : MonomialChart w K, C.IsDescentOfAdjoin C' A θ

def DescendChartScaledRoot : Prop :=
  ∀ (K K' : IntermediateField k Ω) (A : Subalgebra k Ω) (f : Polynomial Ω) (τ c' : Ω), K ≤ K' →
    A ≤ K.toSubalgebra → (∀ i, f.coeff i ∈ A) → τ ∈ A → f.eval c' = 0 →
    ∀ C' : MonomialChart w K', C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {c'}) → C'.IsMonomial ((derivative f).eval c') →
    (∀ i, 2 ≤ i → C'.IsMultipleOfFullMonomial ((τ - c') ^ (i - 1) * (hasseDeriv i f).eval c' / (derivative f).eval c') ∧
      w ((τ - c') ^ (i - 1) * (hasseDeriv i f).eval c' / (derivative f).eval c') < 1) →
    C'.MinimalDegreeOrNormalDenominators K A f.natDegree c' → ∃ (C : MonomialChart w K) (Z : Ω), C.IsDescentOfAdjoin C' A Z

def LocalUniformizationOfAdjoinHenselRoot : Prop :=
  ∀ (K : IntermediateField k Ω) (A : Subalgebra k Ω) (G : Polynomial Ω) (θ₀ θ : Ω),
    Algebra.EssFiniteType k K → A ≤ K.toSubalgebra → (∀ f ∈ A, w f ≤ 1) → IsHenselianRoot w A G θ₀ θ →
    HasLocalMonomialization w K → HasLocalMonomialization w (K ⊔ k⟮θ⟯)

def DescendLocalUniformization : Prop :=
  ∀ (K : IntermediateField k Ω) (A : Subalgebra k Ω) (G : Polynomial Ω) (θ₀ θ : Ω),
    Algebra.EssFiniteType k K → A ≤ K.toSubalgebra → (∀ f ∈ A, w f ≤ 1) → IsHenselianRoot w A G θ₀ θ →
    HasLocalMonomialization w (K ⊔ k⟮θ⟯) → HasLocalMonomialization w K

def LocalUniformizationOfHenselizationEq : Prop :=
  ∀ K K' : IntermediateField k Ω, Algebra.EssFiniteType k K → Algebra.EssFiniteType k K' →
    Desingularization.henselization w K = Desingularization.henselization w K' → HasLocalMonomialization w K → HasLocalMonomialization w K'

def ChartIsRegularLocalRing : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K), ∃ _ : IsRegularLocalRing C.R,
    ringKrullDim C.R = (C.r + C.c : ℕ) ∧ ∀ f : C.R, f ∈ IsLocalRing.maximalIdeal C.R ↔ w f < 1

def TrdegEqOfRegularParameters : Prop :=
  ∀ (K : IntermediateField k Ω) (B : Subalgebra k Ω), IsAffineModel w K B → ∀ (ι : Type) [Fintype ι] (z : ι → Ω)
    (s : ℕ) (W : Fin s → Ω), (∀ i, z i ∈ localizationAtCenterSubalgebra w B ∧ w (z i) < 1) → (∀ l, W l ∈ localizationAtCenterSubalgebra w B) →
    Desingularization.AlgebraicIndependentResidues k w W → (∀ f ∈ localizationAtCenterSubalgebra w B, w f < 1 → MemIdealSpan (localizationAtCenterSubalgebra w B) z f) → ResidueSeparableOver w (localizationAtCenterSubalgebra w B) W →
    ringKrullDim (localizationAtCenterSubalgebra w B) = Fintype.card ι →
    AlgebraicIndependent k (Sum.elim z W) ∧ ((Fintype.card ι + s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K

def LocalUniformizationOfRestrict : Prop :=
  ∀ K : IntermediateField k Ω, Algebra.EssFiniteType k K → Desingularization.MonomialChartUniformization k (Desingularization.restrict w K) → HasLocalMonomialization w K
def LocalUniformizationToRestrict : Prop :=
  ∀ K : IntermediateField k Ω, Algebra.EssFiniteType k K → HasLocalMonomialization w K → Desingularization.MonomialChartUniformization k (Desingularization.restrict w K)

def LocalUniformizationOfTrivial : Prop :=
  ∀ K : IntermediateField k Ω, Algebra.EssFiniteType k K → (∀ f ∈ K, f ≠ 0 → w f = 1) → HasLocalMonomialization w K

end Desingularization.SemistableReduction.Charts
