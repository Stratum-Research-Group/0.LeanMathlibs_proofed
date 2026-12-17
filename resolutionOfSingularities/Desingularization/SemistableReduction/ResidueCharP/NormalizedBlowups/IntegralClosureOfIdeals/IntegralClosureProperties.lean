import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.BaseChangeComponents
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

structure IntegralClosureProperties {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (K : Type u) [Field K] [Algebra k K] : Prop where
  val : ∀ {R : Subalgebra vk.integer K} {I : Set K} {f : K}, f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ↔ ∀ O, IsValuationSubalgebra O → R ≤ O → f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O I
  span : ∀ {R : Subalgebra vk.integer K} {I : Set K},
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I
  loc : ∀ {A R : Subalgebra vk.integer K} {I : Set K}, IsLocalizationOf A R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A I)

theorem IntegralClosureProperties.of_integralClosureProperties {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]
    (h : Desingularization.SemistableReduction.LevelIdeals.IntegralClosureProperties vk K) : IntegralClosureProperties vk K := ⟨h.iclVal, h.iclSpan, h.iclLoc⟩
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

namespace Desingularization.SemistableReduction.TerminalPresentations.IntegralClosureOfPowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def integralClosureSpanPow (A : Subalgebra vk.integer K) (S : Set K) (d : ℕ) : Set K :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)

def spanPowMulIntegralClosureSpanPow (O A : Subalgebra vk.integer K) (c S : Set K) (s d : ℕ) : Set K :=
  {f | ∃ x ∈ ((Submodule.span O c ^ s : Submodule O K) : Set K), ∃ h ∈ integralClosureSpanPow A S d, f = x * h}
end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (K : Type u) [Field K] [Algebra k K]

def BlowupLocalRingMemSpecChart : Prop := ∀ (O A T : Subalgebra vk.integer K) (S c : Set K) (j : K)
  (d s : ℕ), O ≤ A → S.Finite → S ⊆ A → 0 < d → c ⊆ O →
  (∀ a ∈ S, a ≠ 0 → normalizedBlowupChart A S a = Algebra.adjoin vk.integer ((A : Set K) ∪ (fun f => f / a ^ d) '' integralClosureSpanPow A S d)) →
  (∀ f ∈ spanPowMulIntegralClosureSpanPow O A c S s d, f ∈ O) →
  (∀ a ∈ S, a ≠ 0 → ∀ T' ∈ spec (normalizedBlowupChart A S a), ∃ g ∈ c, g ≠ 0 ∧ span T' c = span T' {g}) →
  j ∈ span O (spanPowMulIntegralClosureSpanPow O A c S s d) → j ≠ 0 →
  T ∈ spec (Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j) '' span O (spanPowMulIntegralClosureSpanPow O A c S s d))) →
  ∃ a ∈ S, a ≠ 0 ∧ T ∈ spec (normalizedBlowupChart A S a)

def ConductorContainsPowOfNormalLocus : Prop := ∀ (O : Subalgebra vk.integer K) (c : Set K),
  O.FG → IsFractionSubalgebra O → c.Finite → c ⊆ O →
  (∀ R ∈ spec O, (∃ g ∈ c, IsUnitIn R g) → ∀ z : K, IsIntegral R z → z ∈ R) →
  ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ x ∈ ((Submodule.span O c ^ s : Submodule O K) : Set K), ∀ h ∈ normalization O, x * h ∈ O

def BlowupChartOfLocalRingFromChart : Prop := ∀ (O R T : Subalgebra vk.integer K) (E : Set K) (j : K),
  R ∈ spec O → E ⊆ O → j ∈ span R E → j ≠ 0 →
  T ∈ spec (Algebra.adjoin vk.integer ((R : Set K) ∪ (fun f => f / j) '' span R E)) →
  ∃ j' ∈ span O E, j' ≠ 0 ∧ T ∈ spec (Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j') '' span O E))

def LocalSpanPowMulIntegralClosurePow : Prop := ∀ (O A R' : Subalgebra vk.integer K) (c S : Set K) (s d : ℕ)
  (I J : IdealSheaf vk K), O ≤ A → R' ∈ spec A → c ⊆ O → S ⊆ A →
  I R' = span R' c → J R' = span R' S →
  idealMul (idealPow I s) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (idealPow J d)) R' = span R' (spanPowMulIntegralClosureSpanPow O A c S s d)

end Desingularization.SemistableReduction.TerminalPresentations.IntegralClosureOfPowers

namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

def EventuallyBlowupChartEqAdjoinIntegralClosurePow {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (K : Type u) [Field K] [Algebra k K] : Prop :=
  ∀ (A : Subalgebra vk.integer K) (S : Set K), GlobalPrincipalization.IsAffineChart A → S.Finite → S ⊆ A →
  ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ a ∈ S, a ≠ 0 → normalizedBlowupChart A S a = Algebra.adjoin vk.integer ((A : Set K) ∪
    (fun f => f / a ^ d) '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K))
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
