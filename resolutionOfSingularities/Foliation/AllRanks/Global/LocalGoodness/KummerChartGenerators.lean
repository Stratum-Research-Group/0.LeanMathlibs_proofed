import Mathlib
import Foliation.Statement.RationalCharts
import Foliation.Curves.GlobalStep.FramesInvariantIdealsPresentations
import Foliation.AllRanks.Global.KummerCharts.KummerChartBasic
import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealDefinitions

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def toEFamily {K : IntermediateField k E} {n : ℕ} (g : Fin n → K) : Fin n → E := fun i => ((g i : K) : E)

abbrev piGens (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K) (A : Subalgebra k K) : Set E :=
  InvariantIdeals.sectionsOnPiece K (pullback X π) A

theorem piGens_subset (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K) (A : Subalgebra k K) :
    piGens K X π A ⊆ Statement.mapToExtension K A := by
  rintro x ⟨f, hf, -, rfl⟩
  exact Subalgebra.mem_map.2 ⟨f, hf, rfl⟩

theorem mem_of_mem_toE (K : IntermediateField k E) (A : Subalgebra k K) : ∀ a ∈ Statement.mapToExtension K A, a ∈ K := by
  intro a ha
  obtain ⟨f, -, rfl⟩ := Subalgebra.mem_map.1 ha
  exact f.2

end Foliation.AllRanks.Global.LocalGoodness
