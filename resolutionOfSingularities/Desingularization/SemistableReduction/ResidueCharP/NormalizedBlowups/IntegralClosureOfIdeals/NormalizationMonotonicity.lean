import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.IntegralClosureOfIdeals.IntegralClosureProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
noncomputable section
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.Basics
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
namespace Domination
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra vk.integer K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra vk.integer K} (h₁ : Dominates R₂ R₁) (h₂ : Dominates R₃ R₂) :
    Dominates R₃ R₁ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem span_subset_span_of_le {R₁ R₂ : Subalgebra vk.integer K} (h : R₁ ≤ R₂) (S : Set K) :
    span R₁ S ⊆ span R₂ S := by
  intro x hx
  simp only [span, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨(r : K), h r.2⟩ : R₂) • x := by simp [Subalgebra.smul_def]
    rw [e]; exact Submodule.smul_mem _ _ hx

theorem span_span_of_le {R₁ R₂ : Subalgebra vk.integer K} (h : R₁ ≤ R₂) (S : Set K) :
    span R₂ (span R₁ S) = span R₂ S := by
  have h1 : Submodule.span R₂ (span R₁ S) = Submodule.span R₂ S := by
    refine le_antisymm ?_ (Submodule.span_mono ?_)
    · rw [Submodule.span_le]; exact span_subset_span_of_le h S
    · intro x hx; exact (Submodule.subset_span hx : x ∈ Submodule.span R₁ S)
  simp only [span] at h1 ⊢
  rw [h1]

theorem span_subset_of_subset {R : Subalgebra vk.integer K} {T : Set K} (hT : T ⊆ R) : span R T ⊆ R := by
  intro x hx
  simp only [span, SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

end Domination

namespace IntegralExtensions
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
theorem isIntegral_of_le {A B : Subalgebra vk.integer K} (h : A ≤ B) {z : K} (hz : IsIntegral A z) : IsIntegral B z := by
  letI : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hz.tower_top
end IntegralExtensions

namespace Normalization
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
theorem mem_normalization_of_isIntegral (A : Subalgebra vk.integer K) (x : K) (hx : IsIntegral (GlobalPrincipalization.normalization A) x) :
    x ∈ GlobalPrincipalization.normalization A := by
  refine Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.2 ?_
  letI : Algebra A (GlobalPrincipalization.normalization A) :=
    (Subalgebra.inclusion fun y hy => Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.2
      (isIntegral_algebraMap (R := A) (x := (⟨y, hy⟩ : A)))).toRingHom.toAlgebra
  haveI : IsScalarTower A (GlobalPrincipalization.normalization A) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral A (GlobalPrincipalization.normalization A) :=
    ⟨fun y => (isIntegral_algebraMap_iff (B := K)).1
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.1 y.2)⟩
  exact isIntegral_trans x hx

theorem mem_of_isIntegral_of_isIntegrallyClosed {R : Subalgebra vk.integer K} (hF : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsFractionSubalgebra R) (h : IsIntegrallyClosed R)
    (x : K) (hx : IsIntegral R x) : x ∈ R := by
  haveI := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isFractionRing_of_isFractionSubalgebra hF
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).1 hx
  exact y.2

end Normalization
end Desingularization.SemistableReduction.TerminalPresentations.Basics

namespace Desingularization.SemistableReduction.TerminalPresentations.IntegralClosureOfPowers.NormalizationMonotonicity
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.Basics
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ normalization A := fun z hz =>
  Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := (⟨z, hz⟩ : A)))

theorem normalization_le {A R : Subalgebra vk.integer K} (h : A ≤ R) (hR : ∀ z : K, IsIntegral R z → z ∈ R) :
    normalization A ≤ R := fun z hz => hR z (IntegralExtensions.isIntegral_of_le h (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.1 hz))

end Desingularization.SemistableReduction.TerminalPresentations.IntegralClosureOfPowers.NormalizationMonotonicity
