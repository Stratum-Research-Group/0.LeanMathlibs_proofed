import Desingularization.SemistableReduction.StableCharts.ThetaGaussBallMaps
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints

section
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def idealNormLtOne {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] (A : Subalgebra k Ω) : Ideal A :=
  Ideal.span {f : A | ‖(f : Ω)‖ < 1}

def HenselianFunctionOfMemHenselization : Prop := ∀ (B : Subalgebra k Ω), (∀ f ∈ B, ‖f‖ ≤ 1) → ∀ z ∈ localHenselization (normValuation Ω) B,
  ∃ (U : Finset Ω) (z₀ : Ω), z₀ ∈ U ∧ (↑U : Set Ω) ⊆ localizationSetAtCenter (normValuation Ω) B ∧ ‖z - z₀‖ < 1 ∧
    ∀ (A : Subalgebra k Ω) (_ : (↑U : Set Ω) ⊆ A) (hz : z₀ ∈ A), (∀ f ∈ A, ‖f‖ ≤ 1) →
      (∀ f ∈ U, ‖f‖ = 1 → f⁻¹ ∈ A) →
      ∃ F : (A →+* Ω) → Ω, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (idealNormLtOne A) F ⟨z₀, hz⟩ ∧ F (A.val : A →+* Ω) = z

def ExistsHomOfHenselianRepresentation : Prop := ∀ (A : Subalgebra k Ω), (∀ f ∈ A, ‖f‖ ≤ 1) → IsIntegrallyClosed A →
  ∀ (g : Ω ≃ₐ[k] Ω) (Hs : Set Ω), (∀ h ∈ Hs, ∃ F, Desingularization.HenselianFunctions.IsHenselianFunction (idealNormLtOne A) F ∧ F (A.val : A →+* Ω) = g h) →
  ∀ χ : A →ₐ[k] Ω, Desingularization.HenselianFunctions.IsAdmissible (idealNormLtOne A) (χ : A →+* Ω) →
    ∃ Γ : Algebra.adjoin k Hs →ₐ[k] Ω, ∀ (h : Algebra.adjoin k Hs),
      (∃ F, Desingularization.HenselianFunctions.IsHenselianFunction (idealNormLtOne A) F ∧ F (A.val : A →+* Ω) = g h) ∧
      ∀ F, Desingularization.HenselianFunctions.IsHenselianFunction (idealNormLtOne A) F → F (A.val : A →+* Ω) = g h → F (χ : A →+* Ω) = Γ h
end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

noncomputable def parameterValues (Y : PushedValuation X) (cv : Fin X.e → Ω) : Fin (N + X.e) → Ω :=
  Fin.append a fun i => Y.s' i - cv i

def ExistsIntegrallyClosedEnvelope : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  StandingHypotheses Z D H₀ → ∀ U : Finset Ω, (↑U : Set Ω) ⊆ productChartRing Z.R₁ (Fin.append a Y.c) →
  IsTrueForGenericSpecialization Z j H₀ fun c ϑ C' S => ∃ (A : Subalgebra k Ω) (ψ : A →ₐ[k] Ω), A ≤ productChartRing Z.R₁ (Fin.append a Y.c) ∧
    IsIntegrallyClosed A ∧ (↑U : Set Ω) ⊆ A ∧ (∀ i, Fin.append a Y.c i ∈ A) ∧ (∀ h ∈ H₀, Z.Qb h ∈ A) ∧
    (∀ f : A, (f : Ω) ∈ U → ‖(f : Ω)‖ = 1 → ‖ψ f‖ = 1) ∧ (∀ f : A, ‖ψ f‖ = 1 → (f : Ω)⁻¹ ∈ A) ∧
    Desingularization.HenselianFunctions.IsAdmissible (idealNormLtOne A) (ψ : A →+* Ω) ∧
    (∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f ∧ ϑ f ∈ C'.R) ∧
    (∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → ψ f' = parameterValues Y (polynomialConstants Z j c) i) ∧
    ∀ (π : S →ₐ[k] Ω), InUnitBall (normValuation Ω) S C'.x π → ∀ d' : Fin (N + X.e) → Ω, (∀ i, ‖d' i - parameterValues Y (polynomialConstants Z j c) i‖ < 1) →
      ∃ χ : A →ₐ[k] Ω, (∀ f, ‖χ f - ψ f‖ < 1) ∧
        (∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A) (z : S), (f' : Ω) = Z.Qb f → (z : Ω) = ϑ f → χ f' = π z) ∧
        ∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → χ f' = d' i

def TargetMemInverseDomain : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  StandingHypotheses Z D H₀ → ∀ Dq : Finset Ω,
  (∀ q ∈ Dq, q ∈ Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) ∧ ‖q‖ = 1) →
  IsTrueForGenericSpecialization Z j H₀ fun c ϑ _ S => (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) →
    ∀ P₀ : Point Z, IsPointOverComp Z ϑ S S.val P₀ → BallPointLevels.IsRestrictionOfPoint X P₀.1 →
      (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P₀.1 f = a i) →
      ∀ π₁ : productChartRing Z.R₁ a →ₐ[k] Ω, IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π₁ → LiesOver Z π₁ (D.Θ (shiftedParam Z j c) P₀) →
      ∀ (B : Subalgebra k Ω) (σ : B →ₐ[k] Ω), B = Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) →
        (∀ (f : B) (f' : productChartRing Z.R₁ a), (f : Ω) ∈ Z.R₁.R → (f : Ω) = f' → σ f = π₁ f') →
        (∀ i (f : B), (f : Ω) = Fin.append a Y.c i → σ f = parameterValues Y (polynomialConstants Z j c) i) →
        ∀ f : B, (f : Ω) ∈ Dq → ‖σ f‖ = 1

end Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation
