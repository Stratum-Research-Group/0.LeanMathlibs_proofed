import Desingularization.SemistableReduction.SameTranscendenceDegree.GoodCharts
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def DescendChart : Prop :=
  ∀ (l K K' : IntermediateField k Ω) (S : MonomialChart w l) (T : Ω) (D : Subalgebra k Ω) (f : Polynomial Ω)
    (τ c : Ω) (C' : MonomialChart w K') (Ψ : Finset Ω), K = l ⊔ k⟮T⟯ → Transcendental l T → K ≤ K' →
    D ≤ K.toSubalgebra → D ≤ C'.R → (∀ g ∈ S.R ⊔ Algebra.adjoin k {T}, C'.HasMonomialDenominator D g) →
    (∀ i, f.coeff i ∈ S.R ⊔ Algebra.adjoin k {T}) → τ ∈ S.R ⊔ Algebra.adjoin k {T} → f.eval c = 0 →
    C'.HasMonomialDenominatorsOver ((S.R ⊔ Algebra.adjoin k {T}) ⊔ Algebra.adjoin k {c}) →
    C'.IsMonomial ((derivative f).eval c) →
    (∀ i, 2 ≤ i → C'.IsMultipleOfFullMonomial ((τ - c) ^ (i - 1) * (hasseDeriv i f).eval c / (derivative f).eval c) ∧
      w ((τ - c) ^ (i - 1) * (hasseDeriv i f).eval c / (derivative f).eval c) < 1) →
    (∀ a ∈ Ψ, a ∈ K ∧ C'.IsMonomial a) →
    ∃ C : MonomialChart w K, C.HasMonomialDenominatorsOver D ∧ (∀ a ∈ Ψ, C.IsAdaptedMonomial a) ∧
      (∀ g ∈ K, (g ∈ C'.R → g ∈ C.R) ∧ (C'.IsMonomial g → C.IsMonomial g) ∧ (C'.IsMultipleOfFullMonomial g → C.IsMultipleOfFullMonomial g)) ∧
      ∀ g ∈ K, ∀ β, C'.IsMonomial β → g / β ∈ C'.R → ∃ β₀, C.IsMonomial β₀ ∧ w β₀ = w β ∧ g / β₀ ∈ C.R

def ExchangedFieldIsState : Prop :=
  ∀ (l l' L : IntermediateField k Ω) (U U' : Ω) (S : MonomialChart w l) (z : S.CoordinateIndex → Ω) (x : Fin S.r → Ω)
    (W : Fin S.s → Ω), Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w l) → Transcendental l U → SameRatRankResTrdeg w l (l ⊔ k⟮U⟯) →
    Algebra.EssFiniteType k l' → (∀ i, z i ∈ l') → (∀ a ∈ l', IsIntegral (adjoin k (Set.range z)) a) →
    l ⊔ k⟮U⟯ ≤ L → l' ⊔ k⟮U'⟯ ≤ L →
    (∀ a ∈ L, IsIntegral (l ⊔ k⟮U⟯ : IntermediateField k Ω) a ∧
      IsIntegral (l' ⊔ k⟮U'⟯ : IntermediateField k Ω) a) →
    (∀ i, x i ∈ l') → Desingularization.MultiplicativelyIndependentValues w x → (∀ i, W i ∈ l') → Desingularization.AlgebraicIndependentResidues k w W →
    Algebra.trdeg k l' = Algebra.trdeg k l ∧ Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w l') ∧ Transcendental l' U' ∧
      SameRatRankResTrdeg w l' (l' ⊔ k⟮U'⟯)

def PerronToricCoordinates : Prop :=
  ∀ (l : IntermediateField k Ω) (S : MonomialChart w l) (u : Ω), Algebra.EssFiniteType k l → u ≠ 0 →
    SameRatRankResTrdeg w l (l ⊔ k⟮u⟯) → ∀ Λ : Finset ((Fin S.r → ℤ) × ℤ),
    (∀ a ∈ Λ, w (laurentMonomial S.x a.1 * u ^ a.2) < 1) →
    ∃ (e : ℕ) (ν : Fin S.r → ℤ) (x' : Fin S.r → Ω) (ζ : Ω), 0 < e ∧ ζ = u ^ e / laurentMonomial S.x ν ∧ w ζ = 1 ∧
      (∀ i, w (x' i) < 1 ∧ ∃ (a : Fin S.r → ℤ) (n : ℤ), x' i = laurentMonomial S.x a * u ^ n) ∧ Desingularization.MultiplicativelyIndependentValues w x' ∧
      ∀ (a : Fin S.r → ℤ) (n : ℤ), ∃ (α : Fin S.r → ℤ) (β : ℤ),
        laurentMonomial S.x a * u ^ n = laurentMonomial x' α * ζ ^ β ∧ ((a, n) ∈ Λ → ∀ i, 0 < α i) ∧
        (w (laurentMonomial S.x a * u ^ n) = 1 → α = 0 ∧ n = e * β)

def RootCountResidueClassExpand : Prop :=
  ∀ (P Q : Polynomial Ω) (u : Ω) (e m n : ℕ), p ∣ e → 0 < e → w u = 1 →
    (∀ i, w (P.coeff i) ≤ 1) → (∀ i, w (Q.coeff i) ≤ 1) → (∃ i, w (P.coeff i) = 1) →
    (∀ i, w ((X ^ m * expand Ω e Q - C u * X ^ n * P).coeff i) < 1) →
    Q ≠ 0 ∧ p * rootCount Q (fun τ => w (1 - τ) < 1) ≤ rootCount P (fun τ => w (1 - τ) < 1)

def TopDominantIndexCalculus : Prop :=
  ∀ r : ℝ≥0, 0 < r →
    (∀ (F G : PowerSeries Ω) (n m : ℕ) (γ δ : ℝ≥0), 0 < γ → 0 < δ → IsTopDominantIndex w r F n γ → IsTopDominantIndex w r G m δ →
      IsTopDominantIndex w r (F * G) (n + m) (γ * δ)) ∧
    (∀ (F G : PowerSeries Ω) (n : ℕ) (γ : ℝ≥0), IsTopDominantIndex w r F n γ →
      (∀ i, w (PowerSeries.coeff i G) * r ^ i ≤ γ) →
      (∀ i, n ≤ i → w (PowerSeries.coeff i G) * r ^ i < γ) → IsTopDominantIndex w r (F + G) n γ) ∧
    (∀ (F : PowerSeries Ω) (n m : ℕ) (γ δ : ℝ≥0), IsTopDominantIndex w r F n γ → IsTopDominantIndex w r F m δ → n = m ∧ γ = δ) ∧
    (∀ F : PowerSeries Ω, F ≠ 0 → r < 1 → (∀ i, w (PowerSeries.coeff i F) ≤ 1) →
      ∃ n γ, 0 < γ ∧ IsTopDominantIndex w r F n γ) ∧
    (∀ P : Polynomial Ω, P ≠ 0 → ∃ n γ, 0 < γ ∧ IsTopDominantIndex w r (P : PowerSeries Ω) n γ) ∧
    (∀ (P : Polynomial Ω) (n : ℕ) (γ : ℝ≥0), IsTopDominantIndex w r (P : PowerSeries Ω) n γ →
      P ≠ 0 ∧ rootCount P (fun τ => w τ ≤ r) = n) ∧
    ∀ (F : PowerSeries Ω) (n N : ℕ) (γ : ℝ≥0), IsTopDominantIndex w r F n γ → n < N →
      IsTopDominantIndex w r ((PowerSeries.trunc N F : Polynomial Ω) : PowerSeries Ω) n γ

def AdicExpansionRootCount : Prop :=
  ∀ (l : IntermediateField k Ω) (A : Subalgebra k Ω) (T a : Ω) (ψ : Polynomial Ω) (j : ℕ),
    A ≤ l.toSubalgebra → w T ≤ 1 → a ∈ A → ψ ≠ 0 → (∀ i, ψ.coeff i ∈ A) → T ^ p ^ j ≠ a →
    (∀ P : Polynomial Ω, P ≠ 0 → CoeffsMem l P → P.natDegree < p ^ j → ∀ τ, P.eval τ = 0 →
      w (T ^ p ^ j - a) < w (T - τ) ^ p ^ j) →
    ∃ (N : Finset Ω) (m : ℕ), (∀ n ∈ N, n ∈ A ∧ n ≠ 0) ∧
      p ^ j * m ≤ rootCount ψ (fun τ => w (T - τ) ^ p ^ j ≤ w (T ^ p ^ j - a)) ∧
      ∀ (R : Subalgebra k Ω) (hR : A ≤ R) (Θ : R →ₐ[k] PowerSeries Ω) (r : ℝ≥0), 0 < r → r < 1 →
        (∀ f i, w (PowerSeries.coeff i (Θ f)) ≤ 1) →
        (∀ f : R, (f : Ω) = a →
          IsTopDominantIndex w r (PowerSeries.C (T ^ p ^ j) - Θ f) 1 (w (T ^ p ^ j - a))) →
        (∀ f : R, (f : Ω) ∈ N → IsTopDominantIndex w r (Θ f) 0 (w (f : Ω))) →
        ∀ φ : Polynomial R, φ.map R.val.toRingHom = ψ →
          ∃ γ, 0 < γ ∧ IsTopDominantIndex w r (φ.eval₂ Θ.toRingHom (PowerSeries.C T)) m γ

end Desingularization.SemistableReduction.GoodCharts
