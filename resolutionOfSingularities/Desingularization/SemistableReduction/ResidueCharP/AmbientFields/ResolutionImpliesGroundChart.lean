import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.ChartTheoremOfCorankInduction
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInduction
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.HahnEmbeddingExistence
import Desingularization.SemistableReduction.EquivariantFamilies.HahnEmbedding
universe u

namespace Desingularization.SemistableReduction.LevelIdeals

theorem infiniteTrdegAlgClosedExtension_exists : InfiniteTrdegAlgClosedExtensionExists.{u} := by
  intro kk _
  obtain ⟨κ, i1, i2, i3, hinf, -⟩ := Desingularization.SemistableReduction.EquivariantActions.existsHahnEmbedding.{u} kk
  exact ⟨κ, i1, i2, i3, hinf⟩

end Desingularization.SemistableReduction.LevelIdeals
