import Desingularization.SemistableReduction.SameTranscendenceDegree.ExchangeAndTaylorPrinciples
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def coordsWithX {l : IntermediateField k Ω} (S : MonomialChart w l) (x' : Fin S.r → Ω) : S.CoordinateIndex → Ω :=
  Sum.elim x' (Sum.elim S.y S.W)
end

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def ExpansionInCoordinates : Prop :=
  ∀ (l : IntermediateField k Ω) (S : MonomialChart w l) (θ : Ω) (G : (MvPolynomial S.CoordinateIndex k)[X]), S.IsStandardEtale θ G →
    ∃ θ₁ : Ω, (specializeCoeffs G (coordsWithX S 0)).eval θ₁ = 0 ∧ w (θ - θ₁) < 1 ∧
      w ((derivative (specializeCoeffs G (coordsWithX S 0))).eval θ₁) = 1 ∧
      ∀ (μ : Ω) (D : Subalgebra k Ω), (∀ f ∈ D, w f ≤ 1) → μ ∈ D → (∀ i, ∃ z ∈ D, S.x i = μ * z) →
        (∃ r ∈ localizationAtCenterSubalgebra w (D ⊔ Algebra.adjoin k (insert θ (insert θ₁ (Set.range S.coordinates)))), θ - θ₁ = μ * r) ∧
        ∀ f ∈ S.R, ∀ N : ℕ, ∃ f₀ ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ₁ (Set.range (coordsWithX S 0)))),
          ∃ P ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ₁ (Set.range (coordsWithX S 0)))) ⊔ D,
          ∃ r ∈ localizationAtCenterSubalgebra w (D ⊔ Algebra.adjoin k (insert θ (insert θ₁ (Set.range S.coordinates)))),
            f = f₀ + μ * P + μ ^ N * r

def ExistsReducedPolynomial : Prop :=
  ∀ (R S₀ Rp : Subalgebra k Ω) (r e j₀ : ℕ) (x' : Fin r → Ω) (u ζ : Ω) (φ : Polynomial Ω),
    0 < r → p ∣ e → 0 < e → w ζ = 1 → (∀ i, x' i ≠ 0 ∧ w (x' i) < 1) → u ≠ 0 → φ.eval u ≠ 0 →
    φ.coeff j₀ ≠ 0 → (∀ f ∈ Rp, w f ≤ 1) →
    S₀ ⊔ Algebra.adjoin k (insert ζ (insert ζ⁻¹ (Set.range x'))) ≤ Rp →
    (∀ j, φ.coeff j ≠ 0 → ∃ v ∈ R, ∃ (α : Fin r → ℤ) (β : ℤ), w v = 1 ∧
      φ.coeff j * u ^ j / (φ.coeff j₀ * u ^ j₀) = v * (laurentMonomial x' α * ζ ^ β) ∧
      ((∀ i, 0 < α i) ∨ (α = 0 ∧ (j : ℤ) - j₀ = e * β))) →
    (∀ f ∈ R, ∀ N : ℕ, ∃ f₀ ∈ S₀, ∃ P ∈ S₀ ⊔ Algebra.adjoin k (insert ζ (insert ζ⁻¹ (Set.range x'))),
      ∃ s ∈ Rp, f = f₀ + (∏ i, x' i) * P + (∏ i, x' i) ^ N * s) →
    ∃ (ψ' : Polynomial Ω) (L N : ℕ), ψ' ≠ 0 ∧
      (∀ n, ψ'.coeff n ∈ S₀ ⊔ Algebra.adjoin k (Set.range x')) ∧
      p * rootCount ψ' (fun τ => w (ζ - τ) < 1) ≤ rootCount φ (fun τ => w (u - τ) < w u) ∧
      w (∏ i, x' i) ^ N < w (ψ'.eval ζ) ∧
      ∃ s ∈ Rp, φ.eval u * ζ ^ L / (φ.coeff j₀ * u ^ j₀) = ψ'.eval ζ + (∏ i, x' i) ^ N * s

def ExistsGoodChartSmallOfValuationEqOne : Prop :=
  ∀ (l l' : IntermediateField k Ω) (ζ : Ω) (ψ' : Polynomial Ω) (d : ℕ),
    Algebra.trdeg k l' = Algebra.trdeg k l → Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w l') → Transcendental l' ζ →
    SameRatRankResTrdeg w l' (l' ⊔ k⟮ζ⟯) → w ζ = 1 → ψ' ≠ 0 → CoeffsMem l' ψ' →
    p * rootCount ψ' (fun τ => w (ζ - τ) < 1) ≤ d → ExistsGoodChartSmallForSameTrdeg k Ω w l (fun _ d' => p * d' ≤ d) → ExistsGoodChartSmall w l' ζ ψ'

def ChartUpDownValueOutsideGroup : Prop :=
  ∀ (l l' K : IntermediateField k Ω) (S : MonomialChart w l) (θ θ₁ u ζ y g : Ω) (G : (MvPolynomial S.CoordinateIndex k)[X])
    (x' : Fin S.r → Ω) (ψ' h : Polynomial Ω) (N : ℕ) (Rp : Subalgebra k Ω) (a : Fin S.r → ℤ) (n m : ℤ),
    K = l ⊔ k⟮u⟯ → Transcendental l u → 0 < S.r → S.IsStandardEtale θ G →
    l' = adjoin k (insert θ₁ (Set.range (coordsWithX S x'))) →
    Rp = localizationAtCenterSubalgebra w (Algebra.adjoin k (insert ζ (insert ζ⁻¹ (Set.range x'))) ⊔
      Algebra.adjoin k (insert θ (insert θ₁ (Set.range S.coordinates)))) →
    (specializeCoeffs G (coordsWithX S 0)).eval θ₁ = 0 → w (θ - θ₁) < 1 → w ((derivative (specializeCoeffs G (coordsWithX S 0))).eval θ₁) = 1 →
    (∃ r ∈ Rp, θ - θ₁ = (∏ i, x' i) * r) → w ζ = 1 →
    (∀ i, w (x' i) < 1 ∧ ∃ (a : Fin S.r → ℤ) (n : ℤ), x' i = laurentMonomial S.x a * u ^ n) →
    (∃ (a : Fin S.r → ℤ) (n : ℤ), ζ = laurentMonomial S.x a * u ^ n) →
    (∀ i, ∃ (α : Fin S.r → ℤ) (β : ℤ), (∀ j, 0 < α j) ∧ S.x i = laurentMonomial x' α * ζ ^ β) →
    (∃ (α : Fin S.r → ℤ) (β : ℤ), (∀ j, 0 < α j) ∧ u = laurentMonomial x' α * ζ ^ β) →
    y ∈ K → (∃ e ∈ S.R, ∃ s ∈ Rp, w e = 1 ∧
      y = e * (laurentMonomial S.x a * u ^ n * ζ ^ m) * (ψ'.eval ζ + (∏ i, x' i) ^ N * s)) →
    w (∏ i, x' i) ^ N < w (ψ'.eval ζ) →
    IsSmallIntegralAt w l' ζ h → g ∈ K → (∃ s ∈ Rp, ∃ s' ∈ Rp, g = s * h.eval ζ + (∏ i, x' i) * s') →
    ExistsGoodChartSmall w l' ζ ψ' →
    ∀ A, S.HasMonomialDenominatorsOver A → ∀ Ψ : Finset Ω, (∀ a ∈ Ψ, a ∈ l ∧ S.IsMonomial a) →
      ∃ C : MonomialChart w K, C.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {u}) ∧ (∀ a ∈ Ψ, C.IsAdaptedMonomial a) ∧ C.IsMonomial y ∧
        C.IsMonomial u ∧ C.IsMultipleOfFullMonomial g

end Desingularization.SemistableReduction.GoodCharts
