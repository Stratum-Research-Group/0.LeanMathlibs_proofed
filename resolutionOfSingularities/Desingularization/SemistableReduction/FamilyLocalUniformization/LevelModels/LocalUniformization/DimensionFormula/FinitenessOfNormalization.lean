import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationFinite
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.NormalizationFinite.mem_normalization_iff_isIntegral {A : Subalgebra vk.integer K} {x : K} : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap vk.integer A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.NormalizationFinite.exists_finset_integral_span_integralClosure (hR : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG vk) {A : Subalgebra vk.integer K} (hA : A.FG) (hF : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsFractionSubalgebra A) :
    ∃ Y : Finset K, (∀ y ∈ Y, IsIntegral A y) ∧
      ∀ x : K, IsIntegral A x → x ∈ Submodule.span A (Y : Set K) := by
  classical
  have hN : (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A).FG := hR K A hA hF
  have hAN : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A := fun a ha => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.NormalizationFinite.mem_normalization_iff_isIntegral.2 (isIntegral_algebraMap (R := A) (x := (⟨a, ha⟩ : A)))
  letI : Algebra A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) := (Subalgebra.inclusion hAN).toAlgebra
  haveI : IsScalarTower vk.integer A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType vk.integer (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) := (Subalgebra.fg_iff_finiteType _).1 hN
  haveI : Algebra.FiniteType A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) := Algebra.FiniteType.of_restrictScalars_finiteType vk.integer A _
  haveI : Algebra.IsIntegral A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) := ⟨fun y => by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) K) Subtype.val_injective]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.NormalizationFinite.mem_normalization_iff_isIntegral.1 y.2⟩
  haveI : Module.Finite A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) := Algebra.IsIntegral.finite
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A)).FG)
  refine ⟨s.image Subtype.val, fun y hy => ?_, fun x hx => ?_⟩
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.NormalizationFinite.mem_normalization_iff_isIntegral.1 z.2
  · have h1 : (⟨x, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.NormalizationFinite.mem_normalization_iff_isIntegral.2 hx⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) ∈ Submodule.span A (s : Set (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A)) :=
      hs ▸ Submodule.mem_top
    have h2 := Submodule.mem_map_of_mem (f := (IsScalarTower.toAlgHom A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) K).toLinearMap) h1
    rw [Submodule.map_span] at h2
    have hset : ((s.image Subtype.val : Finset K) : Set K) =
        (IsScalarTower.toAlgHom A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) K).toLinearMap '' (s : Set (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A)) := by
      rw [Finset.coe_image]; rfl
    rw [hset]; exact h2

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationFinite

open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationFinite in
theorem normalizationFinite_of_normalizationIsFG (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hR : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG vk) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationFinite vk := by
  classical
  intro K _ _ A hA hF
  obtain ⟨Y, hYi, hY⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.NormalizationFinite.exists_finset_integral_span_integralClosure hR hA hF
  have hAN : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A := fun a ha => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.NormalizationFinite.mem_normalization_iff_isIntegral.2 (isIntegral_algebraMap (R := A) (x := (⟨a, ha⟩ : A)))
  have hset : (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A (Y : Set K) := by
    ext x
    show x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A ↔ x ∈ Submodule.span A (Y : Set K)
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.NormalizationFinite.mem_normalization_iff_isIntegral]
    refine ⟨hY x, fun hx => ?_⟩
    have hle : Submodule.span A (Y : Set K) ≤ (integralClosure A K).toSubmodule :=
      Submodule.span_le.2 (fun y hy => hYi y hy)
    exact hle hx
  obtain ⟨T, hT⟩ := hA
  refine ⟨⟨⟨T ∪ Y, ?_⟩, ?_, ?_⟩, Y, Y.finite_toSet, hset⟩
  · apply le_antisymm
    · rw [Finset.coe_union, Algebra.adjoin_le_iff]
      rintro z (hz | hz)
      · exact hAN (hT ▸ Algebra.subset_adjoin hz)
      · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.NormalizationFinite.mem_normalization_iff_isIntegral.2 (hYi z hz)
    · intro x hx
      have hx' : x ∈ Submodule.span A (Y : Set K) := (show x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A (Y : Set K) from hset ▸ hx)
      clear hx
      induction hx' using Submodule.span_induction with
      | mem z hz => exact Algebra.subset_adjoin (by simp [hz])
      | zero => exact Subalgebra.zero_mem _
      | add z z' _ _ h h' => exact Subalgebra.add_mem _ h h'
      | smul a z _ h =>
        have ha : (a : K) ∈ Algebra.adjoin vk.integer ((T ∪ Y : Finset K) : Set K) := by
          have : (a : K) ∈ Algebra.adjoin vk.integer (T : Set K) := hT.symm ▸ a.2
          exact Algebra.adjoin_mono (by simp) this
        rw [Algebra.smul_def]
        exact Subalgebra.mul_mem _ ha h
  · intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF x
    exact ⟨a, hAN ha, b, hAN hb, hb0, rfl⟩
  · intro x hx
    let _ : Algebra A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) := (Subalgebra.inclusion hAN).toAlgebra
    have : IsScalarTower A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) K := IsScalarTower.of_algebraMap_eq fun a => rfl
    have : Algebra.IsIntegral A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) := ⟨fun y => by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) K) Subtype.val_injective]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.NormalizationFinite.mem_normalization_iff_isIntegral.1 y.2⟩
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.NormalizationFinite.mem_normalization_iff_isIntegral.2 (isIntegral_trans x hx)

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra
