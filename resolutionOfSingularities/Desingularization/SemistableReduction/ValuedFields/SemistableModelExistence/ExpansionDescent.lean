import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.TaylorExpansionConditions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def translatedParameter {l : IntermediateField k Ω} (S : MonomialChart w l) (x0' : Ω) (x' : Fin S.r → Ω) : Option S.Index → Ω :=
  fun o => o.elim x0' (Sum.elim x' (Sum.elim S.y S.W))
end

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def Expansion : Prop :=
  ∀ (l : IntermediateField k Ω) (S : MonomialChart w l) (θ : Ω) (G : Polynomial Ω), S.IsStandard θ G → ∀ Gt : (MvPolynomial (Option S.Index) (valuationRing k w))[X], Gt.Monic → specialization Gt (translatedCoordinate S) = G →
    ∃ θ₁ : Ω, (specialization Gt (translatedParameter S 0 0)).eval θ₁ = 0 ∧ w (θ - θ₁) < 1 ∧
      w ((derivative (specialization Gt (translatedParameter S 0 0))).eval θ₁) = 1 ∧
      ∀ (ϖ : k) (D : Subalgebra (valuationRing k w) Ω), (∀ f ∈ D, w f ≤ 1) → (∃ z ∈ D, S.x0 = algebraMap k Ω ϖ * z) →
        (∀ i, ∃ z ∈ D, S.x i = algebraMap k Ω ϖ * z) →
        (∃ r ∈ center w (D ⊔ Algebra.adjoin (valuationRing k w) (insert θ (insert θ₁ (Set.range (translatedCoordinate S))))),
          θ - θ₁ = algebraMap k Ω ϖ * r) ∧
        ∀ f ∈ S.R, ∀ N : ℕ, ∃ f₀ ∈ center w (Algebra.adjoin (valuationRing k w) (insert θ₁ (Set.range (translatedParameter S 0 0)))),
          ∃ P ∈ center w (Algebra.adjoin (valuationRing k w) (insert θ₁ (Set.range (translatedParameter S 0 0)))) ⊔ D,
          ∃ r ∈ center w (D ⊔ Algebra.adjoin (valuationRing k w) (insert θ (insert θ₁ (Set.range (translatedCoordinate S))))),
            f = f₀ + algebraMap k Ω ϖ * P + algebraMap k Ω ϖ ^ N * r

def ExpansionComparison : Prop :=
  ∀ (R S₀ Rp : Subalgebra (valuationRing k w) Ω) (r e j₀ : ℕ) (x0' : Ω) (x' : Fin r → Ω) (u ζ : Ω) (ϖ : k) (φ : Polynomial Ω),
    0 < r → p ∣ e → 0 < e → ϖ ≠ 0 → w (algebraMap k Ω ϖ) < 1 → w ζ = 1 → u ≠ 0 → φ.eval u ≠ 0 →
    φ.coeff j₀ ≠ 0 → (∀ f ∈ Rp, w f ≤ 1) → S₀ ⊔ ZeroTypeCondition (k := k) w x0' x' ζ ≤ Rp →
    (∀ j, φ.coeff j ≠ 0 → ∃ v ∈ R, ∃ (γ : k) (α : Fin r → ℤ) (β : ℤ), γ ≠ 0 ∧ w v = 1 ∧
      φ.coeff j * u ^ j / (φ.coeff j₀ * u ^ j₀) = v * (algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β) ∧
      ((∃ g ∈ PositiveTypeCondition (k := k) w x0' x', algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α = algebraMap k Ω ϖ * g) ∨
        (α = 0 ∧ w (algebraMap k Ω γ) = 1 ∧ (j : ℤ) - j₀ = e * β))) →
    (∀ f ∈ R, ∀ N : ℕ, ∃ f₀ ∈ S₀, ∃ P ∈ S₀ ⊔ ZeroTypeCondition (k := k) w x0' x' ζ, ∃ s ∈ Rp,
      f = f₀ + algebraMap k Ω ϖ * P + algebraMap k Ω ϖ ^ N * s) →
    ∃ (ψ' : Polynomial Ω) (L N : ℕ), ψ' ≠ 0 ∧ (∀ n, ψ'.coeff n ∈ S₀ ⊔ PositiveTypeCondition (k := k) w x0' x') ∧
      p * count ψ' (fun τ => w (ζ - τ) < 1) ≤ count φ (fun τ => w (u - τ) < w u) ∧
      w (algebraMap k Ω ϖ) ^ N < w (ψ'.eval ζ) ∧
      ∃ s ∈ Rp, φ.eval u * ζ ^ L / (φ.coeff j₀ * u ^ j₀) = ψ'.eval ζ + algebraMap k Ω ϖ ^ N * s

def ExpansionRecursion : Prop :=
  ∀ (l l' : IntermediateField k Ω) (ζ : Ω) (ψ' : Finset (Polynomial Ω)) (d : ℕ),
    Algebra.trdeg k l' = Algebra.trdeg k l → Desingularization.SemistableReduction.RegularModels.IsValuedFunctionFieldOverGround k (restrict w l') → Transcendental l' ζ →
    HasSameRationalRankAndResidueTranscendenceDegree w l' (l' ⊔ k⟮ζ⟯) → w ζ = 1 → (∃ j : ℕ, ∃ a ∈ l', w (ζ ^ p ^ j - a) < 1) →
    LeadingTermNeZero ψ' → CoefficientFamily l' ψ' → p * count (productOfFactors ψ') (fun τ => w (ζ - τ) < 1) ≤ d →
    LiesBelow k Ω w l (fun _ d' => p * d' ≤ d) → OutsideLocus w l' ζ ψ'

def ExpansionDescentCondition : Prop :=
  ∀ (l l' K : IntermediateField k Ω) (S : MonomialChart w l) (θ θ₁ u ζ g : Ω) (G : Polynomial Ω)
    (π' ϖ : k) (x0' : Ω) (x' : Fin S.r → Ω) (ψ' : Finset (Polynomial Ω)) (Y : Finset Ω) (h : Polynomial Ω)
    (Rp : Subalgebra (valuationRing k w) Ω),
    K = l ⊔ k⟮u⟯ → Transcendental l u → 0 < S.r → S.IsStandard θ G → ∀ Gt : (MvPolynomial (Option S.Index) (valuationRing k w))[X], Gt.Monic → specialization Gt (translatedCoordinate S) = G →
    π' ≠ 0 → w (algebraMap k Ω π') < 1 → x0' * ∏ i, x' i = algebraMap k Ω π' → w x0' < 1 → ϖ ≠ 0 → w (algebraMap k Ω ϖ) < 1 →
    l' = adjoin k (insert θ₁ (Set.range (translatedParameter S x0' x'))) →
    Rp = center w (ZeroTypeCondition (k := k) w x0' x' ζ ⊔ Algebra.adjoin (valuationRing k w) (insert θ (insert θ₁ (Set.range (translatedCoordinate S))))) →
    (specialization Gt (translatedParameter S 0 0)).eval θ₁ = 0 → w (θ - θ₁) < 1 → w ((derivative (specialization Gt (translatedParameter S 0 0))).eval θ₁) = 1 →
    (∃ r ∈ Rp, θ - θ₁ = algebraMap k Ω ϖ * r) → w ζ = 1 →
    (∀ i, w (x' i) < 1 ∧ ∃ (γ : k) (a : Fin S.r → ℤ) (n : ℤ), γ ≠ 0 ∧ x' i = algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x a * u ^ n) →
    (∃ (γ : k) (a : Fin S.r → ℤ) (n : ℤ), γ ≠ 0 ∧ ζ = algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x a * u ^ n) →
    (∀ z ∈ insert S.x0 (insert u (Set.range S.x)), ∃ (γ : k) (α : Fin S.r → ℤ) (β : ℤ), γ ≠ 0 ∧
      z = algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β ∧
      ∃ g ∈ PositiveTypeCondition (k := k) w x0' x', algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α = algebraMap k Ω ϖ * g) →
    (∀ y ∈ Y, y ∈ K ∧ ∃ P ∈ ψ', ∃ N : ℕ, ∃ e ∈ S.R, ∃ s ∈ Rp, ∃ (γ : k) (a : Fin S.r → ℤ) (n m : ℤ), γ ≠ 0 ∧ w e = 1 ∧
      y = e * (algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x a * u ^ n * ζ ^ m) * (P.eval ζ + algebraMap k Ω ϖ ^ N * s) ∧
      w (algebraMap k Ω ϖ) ^ N < w (P.eval ζ)) →
    HasSmallValuation w l' ζ h → g ∈ K → (∃ s ∈ Rp, ∃ s' ∈ Rp, g = s * h.eval ζ + algebraMap k Ω ϖ * s') →
    OutsideLocus w l' ζ ψ' →
    ∀ A, S.HasDenominatorsOver A → ∀ Ψ : Finset Ω, (∀ a ∈ Ψ, a ∈ l ∧ S.monomial a) →
      ∃ C : MonomialChart w K, C.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {u}) ∧ (∀ a ∈ Ψ, C.HasCenterOn a) ∧ (∀ y ∈ Y, C.monomial y) ∧
        C.monomial u ∧ C.IsContainedInFull g

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
