import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.HahnSeriesField
namespace Desingularization.SemistableReduction.RegularModels.GeometricFields
universe u

def HahnSeriesIsSphericallyComplete : Prop := ∀ (κ : Type u) [Field κ], IsSphericallyComplete (HahnSeriesField κ)

def HahnSeriesIsAlgClosed : Prop := ∀ (κ : Type u) [Field κ] [IsAlgClosed κ], IsAlgClosed (HahnSeriesField κ)

end Desingularization.SemistableReduction.RegularModels.GeometricFields
