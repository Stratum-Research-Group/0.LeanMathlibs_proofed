import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

def IsSpannedByMonomials {R : Subalgebra vk.integer K} {πR : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (I : Set K) : Prop :=
  I = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (I ∩ {m | ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ m = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q})

def IsTaylorStableIdeal {R : Subalgebra vk.integer K} {πR : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR)
    (τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K) (I : Set K) : Prop :=
  (∀ f, MvPowerSeries.constantCoeff (τ f) = f) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsLogTranslation C 1 τ ∧ I ⊆ R ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I = I ∧
    ∀ f ∈ I, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn I (τ f)
end

def StableIdealIsMonomialHorizontal {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (R : Subalgebra vk.integer K) (πR : Set K),
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R → ∀ (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR), C.m = 0 →
    ∀ (τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K) (I : Set K), IsTaylorStableIdeal C τ I → IsSpannedByMonomials C I

def StableIdealIsMonomialVertical {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (R : Subalgebra vk.integer K) (πR : Set K),
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R → ∀ (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR), C.m ≠ 0 →
    ∀ (τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K) (I : Set K), IsTaylorStableIdeal C τ I → IsSpannedByMonomials C I

theorem taylorStableIdealEqSpanTerms_of_isMonomial {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hH : StableIdealIsMonomialHorizontal vk) (hV : StableIdealIsMonomialVertical vk) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorStableIdealEqSpanTerms vk := by
  intro K _ _ π R hR C τ I h0 hT hIdealSubset hsp hk
  by_cases hm : C.m = 0
  · exact hH K R (π R) hR C hm τ I ⟨h0, hT, hIdealSubset, hsp, hk⟩
  · exact hV K R (π R) hR C hm τ I ⟨h0, hT, hIdealSubset, hsp, hk⟩

end Desingularization.SemistableReduction.LevelIdeals
