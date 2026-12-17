import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K L : IntermediateField k Ω}

def IsProductChart (C : MonomialChart w K) (a : Ω) (C' : MonomialChart w L) : Prop :=
  C.R ≤ C'.R ∧ C'.IsMonomial a ∧ (∀ i, C'.IsMonomial (C.x i)) ∧
  (∀ A, C.HasMonomialDenominatorsOver A → ∀ f ∈ C'.R, C'.HasMonomialDenominator (A ⊔ Algebra.adjoin k {a}) f) ∧
  ∃ e : Option C.CoordinateIndex ≃ C'.CoordinateIndex, ∀ d, C'.IsDualDerivationBasis d → ∀ τ : Option C.CoordinateIndex → L,
    (∀ o, (τ o : Ω) = Option.elim o a C.coordinates) →
    w (Matrix.det (Matrix.of fun i j => d (e j) (τ i) / Option.elim i a C.logNormalizer)) = 1

variable {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0)

def IsCentred (C : MonomialChart w K) (P : C.R →ₐ[k] F) : Prop :=
  ∀ f : C.R, v (P f) ≤ 1 ∧ (w f < 1 → v (P f) < 1)

def IsNear (C : MonomialChart w K) (P Q : C.R →ₐ[k] F) (δ : ℝ≥0) : Prop :=
  (∀ f, v (Q f - P f) < 1) ∧ ∀ i (f n : C.R), (f : Ω) = C.coordinates i → (n : Ω) = C.logNormalizer i →
    v (Q f - P f) ≤ δ * v (P n)
end

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def LogJacobianExistsUniqueMul : Prop :=
  ∀ (K : IntermediateField k Ω) (C C' : MonomialChart w K), C.IsDominatedBy C' → (∃ J, C.IsLogJacobian C' J) ∧
    ∀ J, C.IsLogJacobian C' J → C'.IsMonomial J ∧ J ∈ C'.R ∧ (∀ J', C.IsLogJacobian C' J' → J' = J ∨ J' = -J) ∧
      ∀ (C'' : MonomialChart w K) (J' J'' : Ω), C'.IsLogJacobian C'' J' → C.IsLogJacobian C'' J'' →
        J'' = J * J' ∨ J'' = -(J * J')

def GaussExtensionRatRankResTrdeg : Prop :=
  ∀ (K : IntermediateField k Ω) (a : Ω), Algebra.EssFiniteType k K → IsGaussVariable w K a → Transcendental K a ∧
    ((∀ n : ℕ, 0 < n → ∀ h ∈ K, w a ^ n ≠ w h) →
      Desingularization.rationalRank (Desingularization.restrict w (K ⊔ k⟮a⟯)) = Desingularization.rationalRank (Desingularization.restrict w K) + 1 ∧
      Desingularization.residueTrdeg k (Desingularization.restrict w (K ⊔ k⟮a⟯)) = Desingularization.residueTrdeg k (Desingularization.restrict w K)) ∧
    ((∃ n : ℕ, 0 < n ∧ ∃ h ∈ K, w a ^ n = w h) →
      Desingularization.rationalRank (Desingularization.restrict w (K ⊔ k⟮a⟯)) = Desingularization.rationalRank (Desingularization.restrict w K) ∧
      Desingularization.residueTrdeg k (Desingularization.restrict w (K ⊔ k⟮a⟯)) = Desingularization.residueTrdeg k (Desingularization.restrict w K) + 1)

def ExistsProductChartSeeingMonomials : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (a : Ω), IsGaussVariable w K a →
    ∀ S : Finset (Option (Fin C.r) → ℤ), ∃ C' : MonomialChart w (K ⊔ k⟮a⟯), IsProductChart C a C' ∧
      ∀ n ∈ S, C'.IsAdaptedMonomial (laurentMonomial (fun o => Option.elim o a C.x) n)

def ProductChartsCofinal : Prop :=
  ∀ (K : IntermediateField k Ω) (a : Ω), IsGaussVariable w K a → HasLocalMonomialization w K → ∀ (C₀ : MonomialChart w K)
    (A' : Subalgebra k Ω), IsAffineModel w (K ⊔ k⟮a⟯) A' → ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ K ⊔ k⟮a⟯ ∧ ψ ≠ 0) →
    ∃ (C : MonomialChart w K) (C' : MonomialChart w (K ⊔ k⟮a⟯)), C₀.IsDominatedBy C ∧ IsProductChart C a C' ∧ C'.HasMonomialDenominatorsOver A' ∧
      ∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ

def ExpNegEpsLEOfProductChart : Prop :=
  ∀ (K : IntermediateField k Ω) (a : Ω), IsGaussVariable w K a → HasLocalMonomialization w K → ∀ (C : MonomialChart w K)
    (C' : MonomialChart w (K ⊔ k⟮a⟯)), IsProductChart C a C' → C.infLogJacobianValuation ≤ C'.infLogJacobianValuation

def ExistsUniquePointOfCoordinates : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (F : Type u) [Field F] [Algebra k F] [IsAlgClosed F]
    (v : Valuation F ℝ≥0) (P : C.R →ₐ[k] F), IsCentred v C P → ∀ T : C.CoordinateIndex → F,
    (∀ i (f : C.R), (f : Ω) = C.coordinates i → v (T i - P f) < 1) →
    ∃! Q : C.R →ₐ[k] F, (∀ i (f : C.R), (f : Ω) = C.coordinates i → Q f = T i) ∧ ∀ f, v (Q f - P f) < 1

def LipschitzOfNear : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (F : Type u) [Field F] [Algebra k F]
    (v : Valuation F ℝ≥0) (P Q : C.R →ₐ[k] F) (δ : ℝ≥0), IsCentred v C P → IsNear v C P Q δ → δ ≤ 1 →
    (∀ f, v (Q f - P f) ≤ δ) ∧ ∀ f : C.R, C.IsMonomial f → v (Q f - P f) ≤ δ * v (P f)

def ExistsLiftOfNearPoint : Prop :=
  ∀ (K : IntermediateField k Ω), HasLocalMonomialization w K → ∀ (C : MonomialChart w K) (hK : C.R ≤ K.toSubalgebra)
    (F : Type u) [Field F] [Algebra k F] [IsAlgClosed F] (v : Valuation F ℝ≥0) (P : K →ₐ[k] F)
    (Q : C.R →ₐ[k] F) (δ : ℝ≥0), (∀ f : K, v (P f) = w f) →
    IsNear v C (P.comp (Subalgebra.inclusion hK)) Q δ → δ < C.infLogJacobianValuation ^ 2 →
    ∃ Q' : K →ₐ[k] F, (∀ f : C.R, Q' ⟨f, hK f.2⟩ = Q f) ∧
      ∀ f : K, v (Q' f - P f) * C.infLogJacobianValuation ≤ δ * v (P f)

end Desingularization.SemistableReduction.Charts
