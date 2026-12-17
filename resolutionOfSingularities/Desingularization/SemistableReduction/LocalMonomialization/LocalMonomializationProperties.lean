import Desingularization.SemistableReduction.LocalMonomialization.MonomialCharts

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LocalMonomialization

def PerronPositiveBasis : Prop :=
  ∀ (r : ℕ) (g : Fin r → ℝ), LinearIndependent ℤ g → ∀ S : Finset (Fin r → ℤ),
    (∀ a ∈ S, 0 < ∑ i, (a i : ℝ) * g i) →
    ∃ b : Module.Basis (Fin r) ℤ (Fin r → ℤ), (∀ j, 0 < ∑ i, (b j i : ℝ) * g i) ∧
      ∀ a ∈ S, ∀ j, 0 < b.repr a j

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def AbhyankarInequality : Prop :=
  ∀ K : IntermediateField k Ω, Algebra.EssFiniteType k K → (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) →
    BddAbove {m | ∃ x : Fin m → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x} ∧
    BddAbove {m | ∃ W : Fin m → K, Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w K) W} ∧
    ((Desingularization.rationalRank (Desingularization.restrict w K) + Desingularization.residueTrdeg k (Desingularization.restrict w K) : ℕ) : Cardinal.{u}) ≤ Algebra.trdeg k K

def LocalMonomializationIffAmbient : Prop :=
  ∀ K : IntermediateField k Ω, Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w K) → (Desingularization.MonomialChartUniformization k (Desingularization.restrict w K) ↔ HasLocalMonomialization w K)

def ChartBasicProperties : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K),
    (∀ f ∈ K, IsIntegral C.R f → f ∈ C.R) ∧
    (∀ a : Fin C.r → ℤ, (∏ i, C.x i ^ a i) ∈ C.R → ∀ i, 0 ≤ a i) ∧
    (∀ f ∈ C.R, ∀ g ∈ C.R, C.IsMonomial (f * g) → C.IsMonomial f) ∧ ∃ d, C.IsDualDerivationBasis d

def LocalMonomializationSingleModelAndDirected : Prop :=
  ∀ K : IntermediateField k Ω, (∀ A₀, IsAffineModel w K A₀ →
    (∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) → ∃ C : MonomialChart w K, C.HasMonomialDenominatorsOver A₀ ∧ ∀ ψ ∈ Ψ, C.IsMonomial ψ) →
    HasLocalMonomialization w K) ∧ (HasLocalMonomialization w K → ∀ C₁ C₂ : MonomialChart w K, ∃ C : MonomialChart w K, C₁.IsDominatedBy C ∧ C₂.IsDominatedBy C)

def LogJacobianProperties : Prop :=
  ∀ (K : IntermediateField k Ω), HasLocalMonomialization w K → ∀ (C C' : MonomialChart w K), C.IsDominatedBy C' →
    ∃ J, C.IsLogJacobian C' J ∧ C'.IsMonomial J ∧ J ∈ C'.R ∧ C.infLogJacobianValuation = w J * C'.infLogJacobianValuation

def LocalMonomializationGaussExtension : Prop :=
  ∀ (K : IntermediateField k Ω) (a : Ω), Algebra.EssFiniteType k K → IsGaussVariable w K a → HasLocalMonomialization w K →
    HasLocalMonomialization w (K ⊔ k⟮a⟯) ∧ (IsFullValuation w K → IsFullValuation w (K ⊔ k⟮a⟯))

def ChartPointLifting : Prop :=
  ∀ (K : IntermediateField k Ω) (C C' : MonomialChart w K) (hle : C.R ≤ C'.R), C.IsDominatedBy C' →
    ∀ (J : C'.R), C.IsLogJacobian C' J →
    ∀ (F : Type u) [Field F] [Algebra k F] [IsAlgClosed F] (v : Valuation F ℝ≥0)
      (P : C'.R →ₐ[k] F) (Q : C.R →ₐ[k] F) (δ : ℝ≥0),
      (∀ f : C'.R, v (P f) ≤ 1 ∧ (w f < 1 → v (P f) < 1)) →
      (∀ i (f : C'.R), (f : Ω) = C'.x i → P f ≠ 0) →
      (∀ f : C.R, v (Q f - P ⟨f, hle f.2⟩) < 1) →
      (∀ i (f n : C.R), (f : Ω) = C.coordinates i → (n : Ω) = C.logNormalizer i →
        v (Q f - P ⟨f, hle f.2⟩) ≤ δ * v (P ⟨n, hle n.2⟩)) →
      δ < v (P J) ^ 2 →
      ∃ Q' : C'.R →ₐ[k] F, (∀ f : C.R, Q' ⟨f, hle f.2⟩ = Q f) ∧ (∀ f, v (Q' f - P f) < 1) ∧
        ∀ i (f n : C'.R), (f : Ω) = C'.coordinates i → (n : Ω) = C'.logNormalizer i →
          v (Q' f - P f) * v (P J) ≤ δ * v (P n)

def HenselizationProperties : Prop :=
  ∀ F : IntermediateField k Ω,
    (∃ E : IntermediateField k Ω, (E : Set Ω) = Desingularization.henselization w F ∧ IsConjugateIsometric w E ∧ IsImmediate w F E) ∧
    (IsConjugateIsometric w F → Desingularization.henselization w F = F ∧ ∀ L, F ≤ L → (∀ a ∈ L, IsIntegral F a) → IsConjugateIsometric w L) ∧
    (∀ (G : Polynomial Ω) (θ₀ : Ω), (∀ i, G.coeff i ∈ Desingularization.henselization w F ∧ w (G.coeff i) ≤ 1) → θ₀ ∈ Desingularization.henselization w F →
      w θ₀ ≤ 1 → w (G.eval θ₀) < w ((derivative G).eval θ₀) ^ 2 →
      ∃ θ ∈ Desingularization.henselization w F, G.eval θ = 0 ∧ w (θ - θ₀) < w ((derivative G).eval θ₀)) ∧
    (∀ s : Finset Ω, (↑s : Set Ω) ⊆ Desingularization.henselization w F → ∃ (A : Subalgebra k Ω) (G : Polynomial Ω) (θ₀ θ : Ω),
      A ≤ F.toSubalgebra ∧ (∀ f ∈ A, w f ≤ 1) ∧ IsHenselianRoot w A G θ₀ θ ∧ ∀ a ∈ s, a ∈ F ⊔ k⟮θ⟯)

def FrobeniusApproxOfStableDiscs : Prop :=
  ∀ (E : IntermediateField k Ω) (T τ : Ω), IsConjugateIsometric w E → IsIntegral E τ →
    (∀ τ', aeval τ' (minpoly E τ) = 0 → w (T - τ') < infDist w T E) →
    ∃ j : ℕ, 0 < j ∧ p ^ j ≤ (minpoly E τ).natDegree ∧ ∃ a ∈ E, w (T ^ p ^ j - a) < infDist w T E ^ p ^ j

def PthRootInfDistLe : Prop :=
  ∀ (E : IntermediateField k Ω) (z τ : Ω), z ^ p ∈ E → z ∉ E → IsIntegral E τ →
    (minpoly E τ).natDegree < p →
    infDist w z E ≤ w (z - τ) ∧ ((∀ c ∈ E, w (z - c) ≠ infDist w z E) → infDist w z E < w (z - τ))

def DualDerivationDetectsPthPowers : Prop :=
  ∀ (l : IntermediateField k Ω) (C : MonomialChart w l) (d : C.CoordinateIndex → Derivation k l Ω), C.IsDualDerivationBasis d →
    ∀ (a : l) (δ : ℝ≥0), 0 < δ → (∀ c ∈ l, δ ≤ w ((a : Ω) - c ^ p)) → ∃ i, δ ≤ w (d i a)

def HenselizationSeparableDescent : Prop :=
  ∀ (K M Ms : IntermediateField k Ω) (T : Ω), Algebra.EssFiniteType k K → Algebra.EssFiniteType k M →
    (∀ a, a ∈ Ms ↔ IsSeparable M a) → (M : Set Ω) ⊆ Desingularization.henselization w K → T ∈ Desingularization.henselization w K →
    (K : Set Ω) ⊆ Desingularization.henselization w (Ms ⊔ k⟮T⟯) →
    ∃ l : IntermediateField k Ω, M ≤ l ∧ l ≤ Ms ∧ Algebra.EssFiniteType k l ∧
      Desingularization.henselization w (l ⊔ k⟮T⟯) = Desingularization.henselization w K

end Desingularization.SemistableReduction.LocalMonomialization
