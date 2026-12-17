import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ShiftedDynamics
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall

section
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def normLtOneIdeal {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : Ideal A :=
  Ideal.span {f : A | ‖(f : Ω)‖ < 1}

def HenselizationElemIsHenselianFunction : Prop := ∀ (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), (∀ f ∈ B, ‖f‖ ≤ 1) → ∀ z ∈ localHenselization (normValuation Ω) B,
  ∃ (U : Finset Ω) (z₀ : Ω), z₀ ∈ U ∧ (↑U : Set Ω) ⊆ localizationAtCenter (normValuation Ω) B ∧ ‖z - z₀‖ < 1 ∧
    ∀ (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (_ : (↑U : Set Ω) ⊆ A) (hz : z₀ ∈ A), (∀ f ∈ A, ‖f‖ ≤ 1) →
      (∀ f ∈ U, ‖f‖ = 1 → f⁻¹ ∈ A) →
      ∃ F : (A →+* Ω) → Ω, IsHenselianFunctionWithResidue (normLtOneIdeal A) F ⟨z₀, hz⟩ ∧ F (A.val : A →+* Ω) = z

def ExistsHomOfHenselianFunctions : Prop := ∀ (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), (∀ f ∈ A, ‖f‖ ≤ 1) → IsIntegrallyClosed A →
  ∀ (g : Ω ≃ₐ[k] Ω) (Hs : Set Ω), (∀ h ∈ Hs, ∃ F, ValuationAtlases.IsHenselianFunction (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g h) →
  ∀ χ : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, ValuationAtlases.IsAdmissiblePoint (normLtOneIdeal A) (χ : A →+* Ω) →
    ∃ Γ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Hs →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, ∀ (h : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Hs),
      (∃ F, ValuationAtlases.IsHenselianFunction (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g h) ∧
      ∀ F, ValuationAtlases.IsHenselianFunction (normLtOneIdeal A) F → F (A.val : A →+* Ω) = g h → F (χ : A →+* Ω) = Γ h
end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

noncomputable def shiftedParamValues (Y : PushedValuationData X) (cv : Fin X.e → Ω) : Fin (N + X.e) → Ω :=
  Fin.append a fun i => Y.s' i - cv i

def ExistsIntegrallyClosedLocalRingOfPoint : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → ∀ U : Finset Ω, (↑U : Set Ω) ⊆ productChartRing Z.R₁ (Fin.append a Y.c) →
  EventuallyForSpecializations Z j H₀ fun c ϑ C' S => ∃ (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (ψ : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω), A ≤ productChartRing Z.R₁ (Fin.append a Y.c) ∧
    IsIntegrallyClosed A ∧ (↑U : Set Ω) ⊆ A ∧ (∀ i, Fin.append a Y.c i ∈ A) ∧ (∀ h ∈ H₀, Z.Qb h ∈ A) ∧
    (∀ f : A, (f : Ω) ∈ U → ‖(f : Ω)‖ = 1 → ‖ψ f‖ = 1) ∧ (∀ f : A, ‖ψ f‖ = 1 → (f : Ω)⁻¹ ∈ A) ∧
    ValuationAtlases.IsAdmissiblePoint (normLtOneIdeal A) (ψ : A →+* Ω) ∧
    (∀ (f : adjoinParams (adjoinParams K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f ∧ ϑ f ∈ C'.R) ∧
    (∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → ψ f' = shiftedParamValues Y (evalConstantsAtRatio Z j c) i) ∧
    ∀ (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω), IsInUnitBall (normValuation Ω) S C'.x π → ∀ d' : Fin (N + X.e) → Ω, (∀ i, ‖d' i - shiftedParamValues Y (evalConstantsAtRatio Z j c) i‖ < 1) →
      ∃ χ : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, (∀ f, ‖χ f - ψ f‖ < 1) ∧
        (∀ (f : adjoinParams (adjoinParams K ![Y.u]) Z.b) (f' : A) (z : S), (f' : Ω) = Z.Qb f → (z : Ω) = ϑ f → χ f' = π z) ∧
        ∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → χ f' = d' i

def NormEqOneAtShiftedPoint : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → ∀ Dq : Finset Ω,
  (∀ q ∈ Dq, q ∈ Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (Fin.append a Y.c)) ∧ ‖q‖ = 1) →
  EventuallyForSpecializations Z j H₀ fun c ϑ _ S => (∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) →
    ∀ P₀ : ChartPoint Z, IsPointOver Z ϑ S S.val P₀ → BallPointExtension.IsRestrictionOfPoint X P₀.1 →
      (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P₀.1 f = a i) →
      ∀ π₁ : productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π₁ → LiesOver Z π₁ (D.Θ (shiftedParameter Z j c) P₀) →
      ∀ (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (σ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω), B = Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (Fin.append a Y.c)) →
        (∀ (f : B) (f' : productChartRing Z.R₁ a), (f : Ω) ∈ Z.R₁.R → (f : Ω) = f' → σ f = π₁ f') →
        (∀ i (f : B), (f : Ω) = Fin.append a Y.c i → σ f = shiftedParamValues Y (evalConstantsAtRatio Z j c) i) →
        ∀ f : B, (f : Ω) ∈ Dq → ‖σ f‖ = 1

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters
