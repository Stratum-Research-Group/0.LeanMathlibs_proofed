import Foliation.AllRanks.Global.DimensionInduction.Statement
import Foliation.AllRanks.Global.ListedStructures.GluingStatements

universe u

namespace Foliation.AllRanks.Global.DimensionInduction

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem listedStructureUnion_of_effective (h : ListedStructures.ListedStructuresGlue K F X π) : ListedStructureUnion K F X π := by
  intro hS ff Kc₀ Kc₁ _ h₀ h₁ ⟨W₀, V₀, La₀, s₀⟩ ⟨W₁, V₁, La₁, s₁⟩
  obtain ⟨W', V, La, hL, -⟩ := h hS ff Kc₀ Kc₁ W₀ V₀ W₁ V₁ La₀ La₁ h₀ h₁ s₀ s₁
  exact ⟨W', V, La, hL⟩

end Foliation.AllRanks.Global.DimensionInduction
