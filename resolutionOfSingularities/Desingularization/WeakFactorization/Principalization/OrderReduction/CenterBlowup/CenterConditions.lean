import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.RoundInputs
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.Domination
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def AdmissibleCenter (π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : Prop :=
  ∀ P : LogMonomialPresentation π II R,
    (∃ i, C R = _root_.Desingularization.LogRegularModels.spanIn R (insert ((P.coordinates.e i : Kˣ) : K) ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P))) ∧
    II R ⊆ Desingularization.SemistableReduction.BallPresentations.mulIdeal C (monomialHull π II) R

def GoodCenter (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ) (C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  IsPermissibleCenter X π C ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π II) C ∧
    ∀ R ∈ X, (1 : K) ∉ C R → InNonMonomialLocus π II ρ₀ R ∧ AdmissibleCenter π II C R

def GenericCoordinates {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : Prop :=
  P.coordinates.r = 1 ∧ ∀ t : Fin P.coordinates.c, ∃ j ∈ hullIndices P, P.unit j = t

theorem coordFor_of_admissibleCenter {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : AdmissibleCenter π II C R) :
    CoordinatesFor π II C R := by
  intro P
  obtain ⟨⟨i, hi⟩, hsub⟩ := h P
  exact Or.inr ⟨Or.inr ⟨i, hi⟩, hsub⟩

end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def GenericPointsExist : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  ResidualPrincipalInput X π II ρ₀ → ∀ R ∈ X, InNonMonomialLocus π II ρ₀ R → ∃ z ∈ nonMonomialLocusGenericPoints X π II ρ₀, R ≤ z

def GenericPointCharacterization : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  ResidualPrincipalInput X π II ρ₀ →
  (∀ z ∈ nonMonomialLocusGenericPoints X π II ρ₀, ∀ P : LogMonomialPresentation π II z, GenericCoordinates P) ∧
  (∀ z ∈ X, InNonMonomialLocus π II ρ₀ z → (∃ P : LogMonomialPresentation π II z, GenericCoordinates P) → z ∈ nonMonomialLocusGenericPoints X π II ρ₀)

def GoodCenterExists : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  ResidualPrincipalInput X π II ρ₀ → ∀ z ∈ nonMonomialLocusGenericPoints X π II ρ₀, ∃ C, GoodCenter X π II ρ₀ C ∧ (1 : K) ∉ C z

def HypothesesPreservedByBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  ResidualPrincipalInput X π II ρ₀ → GoodCenter X π II ρ₀ C → ResidualPrincipalInput (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀

def InvariantDropsAfterBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ m : ℕ),
  ResidualPrincipalInput X π II ρ₀ → GoodCenter X π II ρ₀ C → ResidualMeasureLE X π II ρ₀ m → (∃ z ∈ nonMonomialLocusGenericPoints X π II ρ₀, (1 : K) ∉ C z) →
  ∃ m' < m, ResidualMeasureLE (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀ m'

def singleBlowupTower {K : Type u} [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hC : IsPermissibleCenter X π C) :
    BlowupTower X π where
  length := 1
  spaces := ![X, _root_.Desingularization.LogRegularModels.normalizedBlowup X C]
  divisors := ![π, _root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)]
  centers := ![C]
  space_zero := rfl
  divisor_zero := rfl
  blowup := fun i => by fin_cases i; rfl
  boundary := fun i => by fin_cases i; rfl
  permissible := fun i => by fin_cases i; exact hC

theorem round_of_center_properties (hG : GenericPointsExist k) (hC : GoodCenterExists k) (hU : HypothesesPreservedByBlowup k) (hM : InvariantDropsAfterBlowup k) : RoundDecreasingResidualMeasure k := by
  intro K _ _ X π II ρ₀ m hin hm hex
  obtain ⟨R, hRX, hR⟩ := hex
  obtain ⟨z, hz, -⟩ := hG K X π II ρ₀ hin R hRX hR
  obtain ⟨C, hgood, hz1⟩ := hC K X π II ρ₀ hin z hz
  have hpb : ∀ S ∈ X, _root_.Desingularization.LogRegularModels.pullback X II S = II S := fun S hS =>
    Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_self_of_mem
      hin.1.1.is_variety hin.1.2.1 hS
  refine ⟨singleBlowupTower k X π C hgood.1, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    show Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X
      (Desingularization.SemistableReduction.BallPresentations.mulIdeal π
        (_root_.Desingularization.LogRegularModels.pullback X II)) C
    intro S hS h1
    have hmul : Desingularization.SemistableReduction.BallPresentations.mulIdeal π
        (_root_.Desingularization.LogRegularModels.pullback X II) S =
        Desingularization.SemistableReduction.BallPresentations.mulIdeal π II S := by
      unfold Desingularization.SemistableReduction.BallPresentations.mulIdeal
      rw [hpb S hS]
    rw [hmul] at h1
    exact hgood.2.1 S hS h1
  · intro i
    fin_cases i
    show ∀ S ∈ X, (1 : K) ∉ C S →
      CoordinatesFor' π (_root_.Desingularization.LogRegularModels.pullback X II) C S
    intro S hS h1
    have hadm := (hgood.2.2 S hS h1).2
    exact coordinatesForPrincipal_congr (hpb S hS).symm
      (coordinatesForPrincipal_of_coordinatesFor (coordFor_of_admissibleCenter hadm)
        (hin.1.2.2.2.1 S hS))
  · show ResidualPrincipalInput (_root_.Desingularization.LogRegularModels.normalizedBlowup X C)
        (_root_.Desingularization.LogRegularModels.pullback X
          (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C))
        (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀ ∧
      ∃ m' < m, ResidualMeasureLE (_root_.Desingularization.LogRegularModels.normalizedBlowup X C)
        (_root_.Desingularization.LogRegularModels.pullback X
          (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C))
        (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀ m'
    exact ⟨hU K X π II C ρ₀ hin hgood, hM K X π II C ρ₀ m hin hgood hm ⟨z, hz, hz1⟩⟩

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
