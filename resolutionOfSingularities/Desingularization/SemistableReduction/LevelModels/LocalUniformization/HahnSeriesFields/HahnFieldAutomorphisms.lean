import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.RealHahnSeriesField

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
universe u

def HahnFieldSphericallyComplete : Prop := ∀ (κ : Type u) [Field κ], SphericallyComplete (RealHahnSeriesField κ)

def HahnFieldIsAlgClosed : Prop := ∀ (κ : Type u) [Field κ] [IsAlgClosed κ], IsAlgClosed (RealHahnSeriesField κ)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
