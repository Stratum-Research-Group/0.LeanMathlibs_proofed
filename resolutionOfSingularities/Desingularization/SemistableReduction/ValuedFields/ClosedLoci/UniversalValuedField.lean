import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.UniversalExtension
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.UniversalEmbedding
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u

theorem exists_universal_extension : universalExtension.{u} := MaximalImmediateExtension.universal_extension

theorem exists_universal_embedding (hA : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ambientAlgebraicClosure.{u}) : universalEmbedding.{u} := MaximalImmediateExtension.universal_embedding hA

end Desingularization.SemistableReduction.RegularModels.HullDynamics
