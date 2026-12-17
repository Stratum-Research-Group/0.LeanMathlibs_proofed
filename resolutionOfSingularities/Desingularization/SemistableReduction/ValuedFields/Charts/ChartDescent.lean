import Desingularization.SemistableReduction.ValuedFields.Charts.StandardChartDefs
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def IsToricChart : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (Ψ : Finset Ω), (∀ ψ ∈ Ψ, C.monomial ψ) → ∀ δ : ℝ≥0, δ < 1 →
    ∃ C' : MonomialChart w K, C.Dominates C' ∧ (∀ ψ ∈ Ψ, C'.HasCenterOn ψ) ∧ (∀ ψ ∈ Ψ, ∀ φ ∈ Ψ, C'.HasCenterOn (ψ / φ)) ∧
      (∃ (e : Fin C.r ≃ Fin C'.r) (γ : Fin C.r → k) (γ₀ : k),
        (∀ i, γ i ≠ 0 ∧ w (algebraMap k Ω (γ i)) ≤ 1 ∧ C.x i = algebraMap k Ω (γ i) * C'.x (e i)) ∧
        γ₀ ≠ 0 ∧ w (algebraMap k Ω γ₀) ≤ 1 ∧ C.x0 = algebraMap k Ω γ₀ * C'.x0) ∧
      (∀ i, δ ≤ w (C'.x i)) ∧ δ ≤ w C'.x0 ∧ C'.HasCoordinatesXY C'.x C.y ∧ C'.HasCoordinateW C.W ∧
      C'.R = center w (C.R ⊔ Algebra.adjoin (valuationRing k w) (insert C'.x0 (Set.range C'.x)))

def ToricAdjacentChart : Prop :=
  ∀ (l : IntermediateField k Ω) (C : MonomialChart w l) (U : Ω), w U < 1 → Transcendental l U →
    HasSameRationalRankAndResidueTranscendenceDegree w l (l ⊔ k⟮U⟯) → ∀ Λ : Finset (k × (Option (Fin C.r) → ℤ)),
    (∀ m ∈ Λ, m.1 ≠ 0 ∧ w (algebraMap k Ω m.1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial (fun o => Option.elim o U C.x) m.2) < 1) →
    ∃ (C' : MonomialChart w (l ⊔ k⟮U⟯)) (ζ : Ω) (γ : k) (h : Polynomial Ω) (n : Option (Fin C.r) → ℤ),
      γ ≠ 0 ∧ ζ = algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial (fun o => Option.elim o U C.x) n ∧ w ζ = 1 ∧ IsMinimalOverResidueField w C.R ζ h ∧
      (∀ i, ∃ (γ' : k) (a : Option (Fin C.r) → ℤ), γ' ≠ 0 ∧
        C'.x i = algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial (fun o => Option.elim o U C.x) a) ∧
      C'.HasCoordinatesXY C'.x (Fin.snoc (α := fun _ => Ω) C.y (h.eval ζ)) ∧
      C'.R = center w (C.R ⊔ Algebra.adjoin (valuationRing k w) (insert ζ (insert C'.x0 (Set.range C'.x)))) ∧
      (∀ a, ∃ (γ' : k) (α : Fin C'.r → ℤ) (β : ℤ), γ' ≠ 0 ∧
        Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial (fun o => Option.elim o U C.x) a = algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial C'.x α * ζ ^ β) ∧
      (∀ m ∈ Λ, C'.IsContainedInFull (algebraMap k Ω m.1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial (fun o => Option.elim o U C.x) m.2)) ∧
      C'.IsContainedInFull U ∧ C'.IsContainedInFull C.x0 ∧ (∀ i, C'.IsContainedInFull (C.x i)) ∧
      ∀ A, C.HasDenominatorsOver A → C'.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {U})

def ChartAscent : Prop :=
  ∀ (K K' : IntermediateField k Ω) (C : MonomialChart w K) (G : Polynomial Ω) (θ₀ θ : Ω), K' = K ⊔ k⟮θ⟯ →
    henselRoot w C.R G θ₀ θ →
    ∃ C' : MonomialChart w K', C'.R = center w (C.R ⊔ Algebra.adjoin (valuationRing k w) {θ}) ∧ C'.HasCoordinatesXY C.x C.y ∧ C'.HasCoordinateW C.W ∧
      C'.HasUniformizer C.π C.x0 ∧ (∀ f ∈ K, f ∈ C'.R ↔ f ∈ C.R) ∧ (∀ f, C.monomial f → C'.monomial f) ∧
      (∀ f, C.IsContainedInFull f → C'.IsContainedInFull f) ∧ ∀ A, C.HasDenominatorsOver A → C'.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {θ})

def DescentToMinimalChart : Prop :=
  ∀ (K K' : IntermediateField k Ω) (A : Subalgebra (valuationRing k w) Ω) (G : Polynomial Ω) (θ₀ θ : Ω), K ≤ K' →
    (∀ f ∈ A, f ∈ K) → IsEssentiallyFiniteType w A → henselRoot w A G θ₀ θ → G.natDegree ≤ (minpoly K θ).natDegree →
    ∀ C' : MonomialChart w K', C'.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {θ}) → C'.IsContainedInFull (G.eval θ₀) →
    ∃ C : MonomialChart w K, C.DescendsFrom C' A θ

def ChartDescent : Prop :=
  ∀ (K K' : IntermediateField k Ω) (A : Subalgebra (valuationRing k w) Ω) (G : Polynomial Ω) (θ₀ θ : Ω), K ≤ K' →
    (∀ f ∈ A, f ∈ K) → IsEssentiallyFiniteType w A → henselRoot w A G θ₀ θ →
    ∀ C' : MonomialChart w K', C'.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {θ}) → C'.IsContainedInFull (G.eval θ₀) →
    C'.IsMinimalOrNormal K A G.natDegree θ → ∃ C : MonomialChart w K, C.DescendsFrom C' A θ

def DescentToStandardChart : Prop :=
  ∀ (K K' : IntermediateField k Ω) (A : Subalgebra (valuationRing k w) Ω) (f : Polynomial Ω) (τ c' : Ω), K ≤ K' →
    (∀ a ∈ A, a ∈ K) → IsEssentiallyFiniteType w A → (∀ i, f.coeff i ∈ A) → τ ∈ A → f.eval c' = 0 →
    ∀ C' : MonomialChart w K', C'.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {c'}) → C'.monomial ((derivative f).eval c') →
    (∀ i, 2 ≤ i → C'.IsContainedInFull ((τ - c') ^ (i - 1) * (hasseDeriv i f).eval c' / (derivative f).eval c') ∧
      w ((τ - c') ^ (i - 1) * (hasseDeriv i f).eval c' / (derivative f).eval c') < 1) →
    C'.IsMinimalOrNormal K A f.natDegree c' → ∃ (C : MonomialChart w K) (Z : Ω), C.DescendsFrom C' A Z

def AscentOfLocalUniformization : Prop :=
  ∀ (K : IntermediateField k Ω) (A : Subalgebra (valuationRing k w) Ω) (G : Polynomial Ω) (θ₀ θ : Ω),
    Algebra.EssFiniteType k K → (∀ f ∈ A, f ∈ K) → (∀ f ∈ A, w f ≤ 1) → henselRoot w A G θ₀ θ →
    LocalUniformizationAbove w K → LocalUniformizationAbove w (K ⊔ k⟮θ⟯)

def DescentOfLocalUniformization : Prop :=
  ∀ (K : IntermediateField k Ω) (A : Subalgebra (valuationRing k w) Ω) (G : Polynomial Ω) (θ₀ θ : Ω),
    Algebra.EssFiniteType k K → (∀ f ∈ A, f ∈ K) → (∀ f ∈ A, w f ≤ 1) → henselRoot w A G θ₀ θ →
    LocalUniformizationAbove w (K ⊔ k⟮θ⟯) → LocalUniformizationAbove w K

def IsHenselizationInvariant : Prop :=
  ∀ K K' : IntermediateField k Ω, Algebra.EssFiniteType k K → Algebra.EssFiniteType k K' →
    henselization w K = henselization w K' → LocalUniformizationAbove w K → LocalUniformizationAbove w K'

end Desingularization.SemistableReduction.RegularModels.ValuationCharts
