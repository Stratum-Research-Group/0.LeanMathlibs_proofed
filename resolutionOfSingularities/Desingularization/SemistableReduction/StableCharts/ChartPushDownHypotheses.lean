import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.NormPreservingSpecialization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def AmbientHypotheses (Z : LaterGaussExtension Y) : Prop := LargeField k Ω ∧ CompleteSpace Ω ∧ IsAlgClosed Ω ∧ Desingularization.PerfectBaseField k ∧ ∀ i, Z.R₁.IsMultipleOfFullMonomial (parameterAndGaussVariables Z i)

def GeneratesAffineModel (Z : LaterGaussExtension Y) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) : Prop :=
  (Z.R₁.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (H₀ : Set _)))

def PreservesNorms (Z : LaterGaussExtension Y) (H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) : Prop :=
  ∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖

def HasLocalRingEqLocalizationAtCenterImage (Z : LaterGaussExtension Y) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω)
    (C' : MonomialChart (normValuation Ω) ϑ.fieldRange) : Prop :=
  (C'.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _)))

def ChartParametersEqImage (Z : LaterGaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (C' : MonomialChart (normValuation Ω) ϑ.fieldRange) : Prop :=
  ∃ hr : C'.r = Z.R₁.r, ∀ i, PointMapsTo Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)

def ExistsGenerators : Prop := ∀ Z : LaterGaussExtension Y, ∃ H₀, GeneratesAffineModel Z H₀

def ProductChartHypotheses (Z : LaterGaussExtension Y) (A₂ : Subalgebra k Ω) (C₂' : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₂' : Subalgebra k Ω) : Prop :=
  IsAffineModel (normValuation Ω) K A₂ ∧ (X.C₂.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₂ ∧ IsProductChart Z A₂ C₂' A₂' ∧
    ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → Z.R₁.IsMultipleOfFullMonomial (Z.Qb f)

def ExistsMonomialChartOfIsSpecializationMap : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → AmbientHypotheses Z → ∀ A₂ C₂' A₂', ProductChartHypotheses Z A₂ C₂' A₂' → ∀ H₀, GeneratesAffineModel Z H₀ → ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b),
  ∀ c ϑ, IsSpecializationMap Z j c ϑ → PreservesNorms Z H ϑ → ∃ C' : MonomialChart (normValuation Ω) ϑ.fieldRange, HasLocalRingEqLocalizationAtCenterImage Z H₀ ϑ C' ∧ ChartParametersEqImage Z ϑ C'

def ChartDenOverImageAffine : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → AmbientHypotheses Z → ∀ H₀, GeneratesAffineModel Z H₀ → ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b),
  ∀ c ϑ, IsSpecializationMap Z j c ϑ → PreservesNorms Z H ϑ → ∀ C' : MonomialChart (normValuation Ω) ϑ.fieldRange, HasLocalRingEqLocalizationAtCenterImage Z H₀ ϑ C' → ChartParametersEqImage Z ϑ C' →
    C'.HasMonomialDenominatorsOver (((adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map ϑ)

def ProductChartMemLocalHenselization : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → AmbientHypotheses Z → Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K) → IsGaussTuple (normValuation Ω) K.val a 1 →
  ∀ A₂ C₂' A₂', IsAffineModel (normValuation Ω) K A₂ → (X.C₂.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₂ →
  IsProductChart Z A₂ C₂' A₂' → (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → Z.R₁.IsMultipleOfFullMonomial (Z.Qb f)) →
  (∀ i, ∃ (e : Ω) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), e ∈ X.C₂.R ∧ ‖e‖ = 1 ∧
      C₂'.x i = e * (∏ j, X.C₂.x j ^ α j) * ∏ l, parameterAndGaussVariables Z l ^ β l) →
    (∃ Z₁ : Finset Ω, (∀ z ∈ Z₁, ‖z‖ = 1 ∧ ∃ (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ),
        z = (∏ j, X.C₂.x j ^ α j) * ∏ l, parameterAndGaussVariables Z l ^ β l) ∧
      (C₂'.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((A₂ : Set Ω) ∪ Set.range (parameterAndGaussVariables Z) ∪ Set.range C₂'.x ∪ Z₁))) →
  ∀ H₀, GeneratesAffineModel Z H₀ → ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b),
  ∀ c ϑ, IsSpecializationMap Z j c ϑ → PreservesNorms Z H ϑ → ∀ C' : MonomialChart (normValuation Ω) ϑ.fieldRange, HasLocalRingEqLocalizationAtCenterImage Z H₀ ϑ C' → ChartParametersEqImage Z ϑ C' →
    (∀ f ∈ A₂', f ∈ localHenselization (normValuation Ω) C'.R) ∧ (∀ f ∈ C₂'.R, ‖f‖ < 1 → f / ∏ i, C'.x i ∈ localHenselization (normValuation Ω) C'.R) ∧
    (∀ i, ∃ e : Fin C'.r → ℤ, C₂'.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖C₂'.x i / ∏ l, C'.x l ^ e l‖ = 1)

def IsAffineModelAdjoinImageOfPreservesNorms : Prop := ∀ Z : LaterGaussExtension Y, ∀ H₀, GeneratesAffineModel Z H₀ → ∀ ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω, PreservesNorms Z H₀ ϑ →
  IsAffineModel (normValuation Ω) ϑ.fieldRange (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _)))

def RatRankEq : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → AmbientHypotheses Z → ∀ A₂ C₂' A₂', ProductChartHypotheses Z A₂ C₂' A₂' → ∀ H₀, GeneratesAffineModel Z H₀ →
  ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ c ϑ, IsSpecializationMap Z j c ϑ → PreservesNorms Z H ϑ →
    Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) ϑ.fieldRange) = Z.R₁.r

def LeRatRankImage : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → AmbientHypotheses Z → ∀ H₀, GeneratesAffineModel Z H₀ → ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ c ϑ, IsSpecializationMap Z j c ϑ → PreservesNorms Z H ϑ →
  Z.R₁.r ≤ Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) ϑ.fieldRange)

def RatRankImageLe : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → AmbientHypotheses Z → ∀ A₂ C₂' A₂', ProductChartHypotheses Z A₂ C₂' A₂' → ∀ c ϑ, IsSpecializationMap Z j c ϑ →
  Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) ϑ.fieldRange) ≤ Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))

def RatRankAdjoinLe : Prop := ∀ Z : LaterGaussExtension Y, AmbientHypotheses Z →
  Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) ≤ Z.R₁.r

def ExistsRegularParameters : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → AmbientHypotheses Z → ∀ A₂ C₂' A₂', ProductChartHypotheses Z A₂ C₂' A₂' → ∀ H₀, GeneratesAffineModel Z H₀ → ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b),
  ∀ c ϑ, IsSpecializationMap Z j c ϑ → PreservesNorms Z H ϑ → ∃ (x : Fin Z.R₁.r → Ω) (c' s' : ℕ) (y : Fin c' → Ω) (W : Fin s' → Ω),
    (∀ i, PointMapsTo Z ϑ (Z.R₁.x i) (x i)) ∧ Desingularization.MultiplicativelyIndependentValues (normValuation Ω) x ∧
    (∀ i, x i ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _))) ∧ ‖x i‖ < 1) ∧
    (∀ j, y j ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _))) ∧ ‖y j‖ < 1) ∧
    (∀ l, W l ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _)))) ∧
    (∀ f ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _))), ‖f‖ < 1 →
      MemIdealSpan (localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _)))) (Sum.elim x y) f) ∧
    Desingularization.AlgebraicIndependentResidues k (normValuation Ω) W ∧ s' = Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) ϑ.fieldRange) ∧
    ((Z.R₁.r + c' + s' : ℕ) : Cardinal.{u}) = Algebra.trdeg k ϑ.fieldRange

end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
