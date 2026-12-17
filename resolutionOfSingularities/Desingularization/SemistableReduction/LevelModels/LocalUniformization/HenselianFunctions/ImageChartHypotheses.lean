import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormPreservingSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def AmbientHypotheses (Z : LaterGaussExtension Y) : Prop := IsLargeExtension k Ω ∧ CompleteSpace Ω ∧ IsAlgClosed Ω ∧ Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k ∧ ∀ i, Z.R₁.IsGroundMaximalIdealMultiple (allVars Z i)

def GeneratesChartRing (Z : LaterGaussExtension Y) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)) : Prop :=
  (Z.R₁.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _)))

def PreservesNormsOn (Z : LaterGaussExtension Y) (H : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) : Prop :=
  ∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖

def ChartRingEqLocalizationOfImage (Z : LaterGaussExtension Y) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω)
    (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) : Prop :=
  (C'.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _)))

def BoundaryCoordEqImage (Z : LaterGaussExtension Y) (ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) : Prop :=
  ∃ hr : C'.r = Z.R₁.r, ∀ i, SpecializationTransports Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)

def ExistsGenerators : Prop := ∀ Z : LaterGaussExtension Y, ∃ H₀, GeneratesChartRing Z H₀

def ProductChartHypotheses (Z : LaterGaussExtension Y) (A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (C₂' : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₂' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : Prop :=
  IsAffineModel (normValuation Ω) K A₂ ∧ (X.C₂.R : Set Ω) = localizationAtCenter (normValuation Ω) A₂ ∧ IsProductChart Z A₂ C₂' A₂' ∧
    (∀ i (f : adjoinParams (adjoinParams K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → Z.R₁.IsGroundMaximalIdealMultiple (Z.Qb f)) ∧
    ∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) = C₂'.x0 → Z.R₁.IsGroundMaximalIdealMultiple (Z.Qb f)

def ExistsPushedChart : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → AmbientHypotheses Z → ∀ A₂ C₂' A₂', ProductChartHypotheses Z A₂ C₂' A₂' → ∀ H₀, GeneratesChartRing Z H₀ → ∃ H : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b),
  ∀ c ϑ, IsSpecialization Z j c ϑ → PreservesNormsOn Z H ϑ → ∃ C' : ValuationChart (normValuation Ω) ϑ.fieldRange, ChartRingEqLocalizationOfImage Z H₀ ϑ C' ∧ BoundaryCoordEqImage Z ϑ C'

def PushedChartHasMonomialDenominators : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → AmbientHypotheses Z → ∀ H₀, GeneratesChartRing Z H₀ → ∃ H : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b),
  ∀ c ϑ, IsSpecialization Z j c ϑ → PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange, ChartRingEqLocalizationOfImage Z H₀ ϑ C' → BoundaryCoordEqImage Z ϑ C' →
    C'.HasMonomialDenominatorsOver (((adjoinVars Z).comap ((adjoinParams (adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ϑ))

def MemHenselizationPushedChart : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → AmbientHypotheses Z → IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K) → IsGaussTuple (normValuation Ω) K.val a 1 →
  ∀ A₂ C₂' A₂', IsAffineModel (normValuation Ω) K A₂ → (X.C₂.R : Set Ω) = localizationAtCenter (normValuation Ω) A₂ →
  IsProductChart Z A₂ C₂' A₂' → (∀ i (f : adjoinParams (adjoinParams K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → Z.R₁.IsGroundMaximalIdealMultiple (Z.Qb f)) →
    (∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) = C₂'.x0 → Z.R₁.IsGroundMaximalIdealMultiple (Z.Qb f)) →
  (∀ i, ∃ (γ : k) (e : Ω) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), γ ≠ 0 ∧ e ∈ X.C₂.R ∧ ‖e‖ = 1 ∧
      C₂'.x i = algebraMap k Ω γ * e * (∏ j, X.C₂.x j ^ α j) * ∏ l, allVars Z l ^ β l) →
    (∃ Z₁ : Finset Ω, (∀ z ∈ Z₁, ‖z‖ = 1 ∧ ∃ (γ : k) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), γ ≠ 0 ∧
        z = algebraMap k Ω γ * (∏ j, X.C₂.x j ^ α j) * ∏ l, allVars Z l ^ β l) ∧
      (C₂'.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((A₂ : Set Ω) ∪ Set.range (allVars Z) ∪ insert C₂'.x0 (Set.range C₂'.x) ∪ Z₁))) →
  ∀ H₀, GeneratesChartRing Z H₀ → ∃ H : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b),
  ∀ c ϑ, IsSpecialization Z j c ϑ → PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange, ChartRingEqLocalizationOfImage Z H₀ ϑ C' → BoundaryCoordEqImage Z ϑ C' →
    (∀ f ∈ A₂', f ∈ localHenselization (normValuation Ω) C'.R) ∧ (∃ ϖ : k, normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization (normValuation Ω) C'.R, C₂'.x0 = algebraMap k Ω ϖ * g) ∧
    (∀ i, ∃ ϖ : k, normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization (normValuation Ω) C'.R, C₂'.x i = algebraMap k Ω ϖ * g) ∧
    (∀ j, ∃ ϖ : k, normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization (normValuation Ω) C'.R, C₂'.y j = algebraMap k Ω ϖ * g) ∧
    (∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, C₂'.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖C₂'.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1)

def IsAffineModelImageGenerators : Prop := ∀ Z : LaterGaussExtension Y, ∀ H₀, GeneratesChartRing Z H₀ → ∀ ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω, PreservesNormsOn Z H₀ ϑ →
  IsAffineModel (normValuation Ω) ϑ.fieldRange (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _)))

def RationalRankImageEq : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → AmbientHypotheses Z → ∀ A₂ C₂' A₂', ProductChartHypotheses Z A₂ C₂' A₂' → ∀ H₀, GeneratesChartRing Z H₀ →
  ∃ H : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b), ∀ c ϑ, IsSpecialization Z j c ϑ → PreservesNormsOn Z H ϑ →
    rationalRank k (restrictValuation (normValuation Ω) ϑ.fieldRange) = Z.R₁.r

def NumBoundaryCoordLeRationalRankOfSpecialization : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → AmbientHypotheses Z → ∀ H₀, GeneratesChartRing Z H₀ → ∃ H : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b), ∀ c ϑ, IsSpecialization Z j c ϑ → PreservesNormsOn Z H ϑ →
  Z.R₁.r ≤ rationalRank k (restrictValuation (normValuation Ω) ϑ.fieldRange)

def RationalRankOfSpecializationLeRationalRank : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → AmbientHypotheses Z → ∀ A₂ C₂' A₂', ProductChartHypotheses Z A₂ C₂' A₂' → ∀ c ϑ, IsSpecialization Z j c ϑ →
  rationalRank k (restrictValuation (normValuation Ω) ϑ.fieldRange) ≤ rationalRank k (restrictValuation (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b))

def RationalRankLeNumBoundaryCoord : Prop := ∀ Z : LaterGaussExtension Y, AmbientHypotheses Z →
  rationalRank k (restrictValuation (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) ≤ Z.R₁.r

def ImageRingIsRegularAtCenter : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → AmbientHypotheses Z → ∀ A₂ C₂' A₂', ProductChartHypotheses Z A₂ C₂' A₂' → ∀ H₀, GeneratesChartRing Z H₀ → ∃ H : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b),
  ∀ c ϑ, IsSpecialization Z j c ϑ → PreservesNormsOn Z H ϑ → ∃ (π : k) (x0 : Ω) (x : Fin Z.R₁.r → Ω) (c' s' : ℕ) (y : Fin c' → Ω) (W : Fin s' → Ω),
    (∀ i, SpecializationTransports Z ϑ (Z.R₁.x i) (x i)) ∧ ValuesMulIndependent k (normValuation Ω) x ∧
    π ≠ 0 ∧ ‖algebraMap k Ω π‖ < 1 ∧ x0 * ∏ i, x i = algebraMap k Ω π ∧ x0 ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _))) ∧ ‖x0‖ < 1 ∧
    (∀ i, x i ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _))) ∧ ‖x i‖ < 1) ∧
    (∀ j, y j ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _))) ∧ ‖y j‖ < 1) ∧
    (∀ l, W l ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _)))) ∧
    (∀ f ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _))), ‖f‖ < 1 →
      MemIdealSpanSupMaximalIdealOfBase (localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _)))) (Sum.elim (fun _ : Fin 1 => x0) (Sum.elim x y)) f) ∧
    ResiduesAlgebraicIndependent k (normValuation Ω) W ∧ s' = residueTrdeg k (restrictValuation (normValuation Ω) ϑ.fieldRange) ∧
    ((Z.R₁.r + c' + s' : ℕ) : Cardinal.{u}) = Algebra.trdeg k ϑ.fieldRange

end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
