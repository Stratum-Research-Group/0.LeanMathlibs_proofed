import Desingularization.LogResolution.StableChartRefinement.ShiftedDynamics
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.IdentityPrinciple
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints

section
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def normLtOneIdeal {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] (A : Subalgebra k Ω) : Ideal A :=
  Ideal.span {f : A | ‖(f : Ω)‖ < 1}

def MemHenselizationIsPresented : Prop := ∀ (κg : Subfield Ω) (B : Subalgebra k Ω), (∀ f ∈ B, ‖f‖ ≤ 1) → ∀ z ∈ localHenselization κg (normValuation Ω) B,
  ∃ (U : Finset Ω) (z₀ : Ω), z₀ ∈ U ∧ (↑U : Set Ω) ⊆ centerLocalization (normValuation Ω) B ∧ ‖z - z₀‖ < 1 ∧
    ∀ (A : Subalgebra k Ω) (_ : (↑U : Set Ω) ⊆ A) (hz : z₀ ∈ A), (∀ c ∈ κg, c ∈ A) → PushedBall.IsFFiniteSubfield κg → (∀ f ∈ A, ‖f‖ ≤ 1) →
      (∀ f ∈ U, ‖f‖ = 1 → f⁻¹ ∈ A) →
      ∃ F : (A →+* Ω) → Ω, IsPresentedFunctionWithResidue (PushedBall.groundSubalgebra κg A) (normLtOneIdeal A) F ⟨z₀, hz⟩ ∧ F (A.val : A →+* Ω) = z

def HasIdentityPrinciple {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] (κg : Subfield Ω) (A : Subalgebra k Ω) : Prop :=
  (∀ c ∈ κg, c ∈ A) ∧ PushedBall.IsFFiniteSubfield κg ∧ ∀ F : (A →+* Ω) → Ω, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra κg A) (normLtOneIdeal A) F → F (A.val : A →+* Ω) = 0 →
    ∀ χ : A →+* Ω, Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) χ → F χ = 0

def ExistsRingHomOfPresentedFunctions : Prop := ∀ (κg : Subfield Ω) (A : Subalgebra k Ω), (∀ f ∈ A, ‖f‖ ≤ 1) → HasIdentityPrinciple κg A →
  ∀ (g : Ω ≃ₐ[k] Ω) (Hs : Set Ω), PushedBall.IsUniformlyNearId κg g → (κg : Set Ω) ⊆ Hs → (∀ h ∈ Hs, ∃ F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra κg A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g h) →
  ∀ χ : A →ₐ[k] Ω, Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) (χ : A →+* Ω) →
    ∃ Γ : Algebra.adjoin k Hs →ₐ[k] Ω,
      (∃ θu : ℝ, θu < 1 ∧ ∀ (h : Algebra.adjoin k Hs) (f : A), (h : Ω) ∈ κg → (h : Ω) = f → ‖Γ h - χ f‖ ≤ θu) ∧
      ∀ (h : Algebra.adjoin k Hs),
      (∃ F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra κg A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g h) ∧
      ∀ F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra κg A) (normLtOneIdeal A) F → F (A.val : A →+* Ω) = g h → F (χ : A →+* Ω) = Γ h
end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

noncomputable def arrowParameterValues (Y : PushedValuationWithFamilies X) (cv : Fin X.e → Ω) : Fin (N + X.e) → Ω :=
  Fin.append a fun i => Y.s' i - cv i

def ExistsAdmissibleLocalSubalgebra : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → ∀ U : Finset Ω, (↑U : Set Ω) ⊆ centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c) →
  EventuallyAtGoodSpecializations Z j H₀ fun c ϑ C' S => ∃ (A : Subalgebra k Ω) (ψ : A →ₐ[k] Ω), A ≤ centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c) ∧
    HasIdentityPrinciple Y.pushedGround A ∧ (↑U : Set Ω) ⊆ A ∧ (∀ i, Fin.append a Y.c i ∈ A) ∧ (∀ h ∈ H₀, Z.Qb h ∈ A) ∧
    (∀ f : A, (f : Ω) ∈ U → ‖(f : Ω)‖ = 1 → ‖ψ f‖ = 1) ∧ (∀ f : A, ‖ψ f‖ = 1 → (f : Ω)⁻¹ ∈ A) ∧
    Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) (ψ : A →+* Ω) ∧
    (∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f ∧ ϑ f ∈ C'.R) ∧
    (∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → ψ f' = arrowParameterValues Y (constantsAtRatio Z j c) i) ∧
    ∀ (π : S →ₐ[k] Ω), IsInUnitBall (normValuation Ω) S C'.x π → ∀ d' : Fin (N + X.e) → Ω, (∀ i, ‖d' i - arrowParameterValues Y (constantsAtRatio Z j c) i‖ < 1) →
      ∃ χ : A →ₐ[k] Ω, (∃ θu : ℝ, θu < 1 ∧ ∀ f, ‖χ f - ψ f‖ ≤ θu) ∧
        (∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A) (z : S), (f' : Ω) = Z.Qb f → (z : Ω) = ϑ f → χ f' = π z) ∧
        ∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → χ f' = d' i

def ArrowTargetMemInverseDomain : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → ∀ Dq : Finset Ω,
  (∀ q ∈ Dq, q ∈ Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) ∧ ‖q‖ = 1) →
  EventuallyAtGoodSpecializations Z j H₀ fun c ϑ _ S => (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) →
    ∀ P₀ : Point Z, IsLiftedPoint Z ϑ S S.val P₀ → SecondChartExtension.IsRestrictionSecondChart X P₀.1 →
      (∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P₀.1 f = a i) →
      ∀ π₁ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω, IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁ → LiesOver Z π₁ (D.Θ (shiftedParameter Z j c) P₀) →
      ∀ (B : Subalgebra k Ω) (σ : B →ₐ[k] Ω), B = Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) →
        (∀ (f : B) (f' : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) ∈ Z.R₁.R → (f : Ω) = f' → σ f = π₁ f') →
        (∀ i (f : B), (f : Ω) = Fin.append a Y.c i → σ f = arrowParameterValues Y (constantsAtRatio Z j c) i) →
        ∀ f : B, (f : Ω) ∈ Dq → ‖σ f‖ = 1

end Desingularization.LogResolution.AdditiveWords.IdentityPrinciple
