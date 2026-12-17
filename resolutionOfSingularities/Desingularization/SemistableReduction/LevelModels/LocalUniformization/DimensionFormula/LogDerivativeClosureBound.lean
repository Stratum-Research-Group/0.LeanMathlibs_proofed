import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorBoundsOfUnitParts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace UnitParts
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_subset {R : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ R) : span R S ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hx

theorem le_localizationAt (A : Subalgebra vk.integer K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem boundaryIdeal_subset {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {R : Subalgebra vk.integer K} (hR : R ∈ F.X) : F.π R ⊆ R := by
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := F.var
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hAX : spec A ⊆ F.X := by rw [hX]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, -, hSA, -, hS⟩ := F.idl A (hs A hA) hAX
  rw [hS R hRA]
  obtain ⟨p, -, rfl⟩ := hRA
  exact span_subset fun x hx => le_localizationAt A p (hSA hx)

theorem pullback_boundaryIdeal_subset {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) (R : Subalgebra vk.integer K) : pullback F.X F.π R ⊆ R := by
  apply span_subset
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  exact hdom.1 (boundaryIdeal_subset F hR₀ hf)

end UnitParts

theorem logDerivativeClosureBoundedOfTaylorBounded (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hPt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties vk)
    (hMod : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties vk) (hTP : TaylorMapExistsUnique vk) (hTermMemMonomialsAndNonUnitIff : TermMemMonomialsAndNonUnitIff vk) (hTaylorCoeffSpanOfMemRadical : TaylorCoeffSpanOfMemRadical vk) (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk)
    (hPowerSeriesExtensionProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesExtensionProperties vk) (hGs : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormProperties vk) : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.LogDerivativeClosureBoundedOfTaylorBounded vk := by
  intro K _ _ j F W R A B hW hR hA hM w _ hwR t ht hS
  have hRpt : IsPoint R := by
    obtain ⟨s, -, -, hs, hWs⟩ := (hMod.var hW).1.1
    rw [hWs] at hR
    simp only [Set.mem_iUnion] at hR
    obtain ⟨A', hA', hRA⟩ := hR
    exact ⟨A', hs A' hA', hRA⟩
  exact UnitParts.toFun_le_of_taylorBoundedBy hTP hTermMemMonomialsAndNonUnitIff hTaylorCoeffSpanOfMemRadical hSA hGs _ R hRpt (UnitParts.pullback_boundaryIdeal_subset F R) A B hA hM w hwR t ht hS

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
