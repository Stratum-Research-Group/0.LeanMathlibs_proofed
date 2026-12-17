import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.StandardFormConditions
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartDescent
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def Descends : Prop :=
  ∀ (l K K' : IntermediateField k Ω) (S : MonomialChart w l) (T : Ω) (D : Subalgebra (valuationRing k w) Ω) (f : Polynomial Ω)
    (τ c : Ω) (C' : MonomialChart w K') (Ψ : Finset Ω), K = l ⊔ k⟮T⟯ → Transcendental l T → K ≤ K' →
    (∀ g ∈ D, g ∈ K) → D ≤ C'.R → (∀ g ∈ S.R ⊔ Algebra.adjoin (valuationRing k w) {T}, C'.HasDenominatorsIn D g) →
    (∀ i, f.coeff i ∈ S.R ⊔ Algebra.adjoin (valuationRing k w) {T}) → τ ∈ S.R ⊔ Algebra.adjoin (valuationRing k w) {T} → f.eval c = 0 →
    C'.HasDenominatorsOver ((S.R ⊔ Algebra.adjoin (valuationRing k w) {T}) ⊔ Algebra.adjoin (valuationRing k w) {c}) →
    C'.monomial ((derivative f).eval c) →
    (∀ i, 2 ≤ i → C'.IsContainedInFull ((τ - c) ^ (i - 1) * (hasseDeriv i f).eval c / (derivative f).eval c) ∧
      w ((τ - c) ^ (i - 1) * (hasseDeriv i f).eval c / (derivative f).eval c) < 1) →
    (∀ a ∈ Ψ, a ∈ K ∧ C'.monomial a) →
    ∃ C : MonomialChart w K, C.HasDenominatorsOver D ∧ (∀ a ∈ Ψ, C.HasCenterOn a) ∧
      (∀ g ∈ K, (g ∈ C'.R → g ∈ C.R) ∧ (C'.monomial g → C.monomial g) ∧ (C'.IsContainedInFull g → C.IsContainedInFull g)) ∧
      ∀ g ∈ K, ∀ β, C'.monomial β → g / β ∈ C'.R → ∃ β₀, C.monomial β₀ ∧ w β₀ = w β ∧ g / β₀ ∈ C.R

def RefinedStandardForm : Prop :=
  ∀ (l l' L : IntermediateField k Ω) (U U' : Ω) (S : MonomialChart w l) (z : S.Index → Ω) (x : Fin S.r → Ω)
    (W : Fin S.s → Ω), IsValuedFunctionFieldOverGround k (restrict w l) → Transcendental l U → HasSameRationalRankAndResidueTranscendenceDegree w l (l ⊔ k⟮U⟯) →
    Algebra.EssFiniteType k l' → (∀ i, z i ∈ l') → (∀ a ∈ l', IsIntegral (adjoin k (Set.range z)) a) →
    l ⊔ k⟮U⟯ ≤ L → l' ⊔ k⟮U'⟯ ≤ L →
    (∀ a ∈ L, IsIntegral (l ⊔ k⟮U⟯ : IntermediateField k Ω) a ∧
      IsIntegral (l' ⊔ k⟮U'⟯ : IntermediateField k Ω) a) →
    (∀ i, x i ∈ l') → IsValueIndependent k w x → (∀ i, W i ∈ l') → IsResidueAlgIndependent k w W →
    Algebra.trdeg k l' = Algebra.trdeg k l ∧ IsValuedFunctionFieldOverGround k (restrict w l') ∧ Transcendental l' U' ∧
      HasSameRationalRankAndResidueTranscendenceDegree w l' (l' ⊔ k⟮U'⟯)

variable {k Ω} in
noncomputable def PositiveTypeCondition {r : ℕ} (x0' : Ω) (x' : Fin r → Ω) : Subalgebra (valuationRing k w) Ω :=
  Algebra.adjoin (valuationRing k w) (insert x0' (Set.range x'))

variable {k Ω} in
noncomputable def ZeroTypeCondition {r : ℕ} (x0' : Ω) (x' : Fin r → Ω) (ζ : Ω) : Subalgebra (valuationRing k w) Ω :=
  Algebra.adjoin (valuationRing k w) (insert ζ (insert ζ⁻¹ (insert x0' (Set.range x'))))

def TorusCoordinates : Prop :=
  ∀ (l : IntermediateField k Ω) (S : MonomialChart w l) (u : Ω), Algebra.EssFiniteType k l → u ≠ 0 →
    HasSameRationalRankAndResidueTranscendenceDegree w l (l ⊔ k⟮u⟯) → ∀ Λ : Finset (k × (Fin S.r → ℤ) × ℤ),
    (∀ m ∈ Λ, m.1 ≠ 0 ∧ w (algebraMap k Ω m.1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x m.2.1 * u ^ m.2.2) < 1) →
    ∃ (e : ℕ) (ν : Fin S.r → ℤ) (γ π' ϖ : k) (x0' : Ω) (x' : Fin S.r → Ω) (ζ : Ω),
      0 < e ∧ γ ≠ 0 ∧ ζ = u ^ e / (algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x ν) ∧ w ζ = 1 ∧
      π' ≠ 0 ∧ w (algebraMap k Ω π') < 1 ∧ x0' * ∏ i, x' i = algebraMap k Ω π' ∧ w x0' < 1 ∧
      ϖ ≠ 0 ∧ w (algebraMap k Ω ϖ) < 1 ∧
      (∀ i, w (x' i) < 1 ∧ ∃ (γ' : k) (a : Fin S.r → ℤ) (n : ℤ), γ' ≠ 0 ∧
        x' i = algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x a * u ^ n) ∧
      IsValueIndependent k w x' ∧
      (∀ (a : Fin S.r → ℤ) (n : ℤ), ∃ (γ' : k) (α : Fin S.r → ℤ) (β : ℤ), γ' ≠ 0 ∧
        Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x a * u ^ n = algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β ∧
        ((∃ c : k, c ≠ 0 ∧ w (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x a * u ^ n) = w (algebraMap k Ω c)) → α = 0 ∧ n = e * β)) ∧
      (∀ m ∈ Λ, ∃ (γ' : k) (α : Fin S.r → ℤ) (β : ℤ), γ' ≠ 0 ∧
        algebraMap k Ω m.1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x m.2.1 * u ^ m.2.2 = algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β ∧
        ∃ g ∈ PositiveTypeCondition (k := k) w x0' x', algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α = algebraMap k Ω ϖ * g) ∧
      (∀ z ∈ insert S.x0 (Set.range S.x), ∃ (γ' : k) (α : Fin S.r → ℤ) (β : ℤ), γ' ≠ 0 ∧
        z = algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β ∧
        ∃ g ∈ PositiveTypeCondition (k := k) w x0' x', algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α = algebraMap k Ω ϖ * g) ∧
      (w u < 1 → ∃ (γ' : k) (α : Fin S.r → ℤ) (β : ℤ), γ' ≠ 0 ∧
        u = algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β ∧
        ∃ g ∈ PositiveTypeCondition (k := k) w x0' x', algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α = algebraMap k Ω ϖ * g)

def RootCondition : Prop :=
  ∀ (P Q : Polynomial Ω) (u : Ω) (e m n : ℕ), p ∣ e → 0 < e → w u = 1 →
    (∀ i, w (P.coeff i) ≤ 1) → (∀ i, w (Q.coeff i) ≤ 1) → (∃ i, w (P.coeff i) = 1) →
    (∀ i, w ((X ^ m * expand Ω e Q - C u * X ^ n * P).coeff i) < 1) →
    Q ≠ 0 ∧ p * count Q (fun τ => w (1 - τ) < 1) ≤ count P (fun τ => w (1 - τ) < 1)

def HighestTermValue : Prop :=
  ∀ r : ℝ≥0, 0 < r →
    (∀ (F G : PowerSeries Ω) (n m : ℕ) (γ δ : ℝ≥0), 0 < γ → 0 < δ → HighestTerm w r F n γ → HighestTerm w r G m δ →
      HighestTerm w r (F * G) (n + m) (γ * δ)) ∧
    (∀ (F G : PowerSeries Ω) (n : ℕ) (γ : ℝ≥0), HighestTerm w r F n γ →
      (∀ i, w (PowerSeries.coeff i G) * r ^ i ≤ γ) →
      (∀ i, n ≤ i → w (PowerSeries.coeff i G) * r ^ i < γ) → HighestTerm w r (F + G) n γ) ∧
    (∀ (F : PowerSeries Ω) (n m : ℕ) (γ δ : ℝ≥0), HighestTerm w r F n γ → HighestTerm w r F m δ → n = m ∧ γ = δ) ∧
    (∀ F : PowerSeries Ω, F ≠ 0 → r < 1 → (∀ i, w (PowerSeries.coeff i F) ≤ 1) →
      ∃ n γ, 0 < γ ∧ HighestTerm w r F n γ) ∧
    (∀ P : Polynomial Ω, P ≠ 0 → ∃ n γ, 0 < γ ∧ HighestTerm w r (P : PowerSeries Ω) n γ) ∧
    (∀ (P : Polynomial Ω) (n : ℕ) (γ : ℝ≥0), HighestTerm w r (P : PowerSeries Ω) n γ →
      P ≠ 0 ∧ count P (fun τ => w τ ≤ r) = n) ∧
    ∀ (F : PowerSeries Ω) (n N : ℕ) (γ : ℝ≥0), HighestTerm w r F n γ → n < N →
      HighestTerm w r ((PowerSeries.trunc N F : Polynomial Ω) : PowerSeries Ω) n γ

def CountingBound : Prop :=
  ∀ (l : IntermediateField k Ω) (A : Subalgebra (valuationRing k w) Ω) (T a : Ω) (ψ : Polynomial Ω) (j : ℕ),
    (∀ g ∈ A, g ∈ l) → w T ≤ 1 → a ∈ A → ψ ≠ 0 → (∀ i, ψ.coeff i ∈ A) → T ^ p ^ j ≠ a →
    (∀ P : Polynomial Ω, P ≠ 0 → Coefficients l P → P.natDegree < p ^ j → ∀ τ, P.eval τ = 0 →
      w (T ^ p ^ j - a) < w (T - τ) ^ p ^ j) →
    ∃ (N : Finset Ω) (m : ℕ), (∀ n ∈ N, n ∈ A ∧ n ≠ 0) ∧
      p ^ j * m ≤ count ψ (fun τ => w (T - τ) ^ p ^ j ≤ w (T ^ p ^ j - a)) ∧
      ∀ (R : Subalgebra (valuationRing k w) Ω) (hR : A ≤ R) (Θ : R →ₐ[valuationRing k w] PowerSeries Ω) (r : ℝ≥0), 0 < r → r < 1 →
        (∀ f i, w (PowerSeries.coeff i (Θ f)) ≤ 1) →
        (∀ f : R, (f : Ω) = a →
          HighestTerm w r (PowerSeries.C (T ^ p ^ j) - Θ f) 1 (w (T ^ p ^ j - a))) →
        (∀ f : R, (f : Ω) ∈ N → HighestTerm w r (Θ f) 0 (w (f : Ω))) →
        ∀ φ : Polynomial R, φ.map R.val.toRingHom = ψ →
          ∃ γ, 0 < γ ∧ HighestTerm w r (φ.eval₂ Θ.toRingHom (PowerSeries.C T)) m γ

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
