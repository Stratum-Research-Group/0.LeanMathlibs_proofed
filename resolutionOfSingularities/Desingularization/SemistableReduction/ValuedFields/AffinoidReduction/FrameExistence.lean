import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.FrameGeneratorSpan
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.FiniteSpanExistence
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem exists_frame {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hW : ExistsWeightFrame k p) (hI : IdempotentLifting.{u} p) (hT : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.tateAlgebra.{u}) (hEt : etaleGenerator.{u} p) (hPolyIndep : PolynomialIndependent.{u} p) :
    ExistsFrame k p :=
  RelationIdeals.exists_of_finite_span hW hI hT hEt hPolyIndep

theorem generators_isAlgebraic {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hO : ExistsOrthogonalBasis k p) (hW : ExistsWeightFrame k p) (h4 : FiniteExtensionBound k p) (hA : AffineSemistableReduction k p) (hF : ExistsFrame k p)
    (hR : ResidueFieldProperties k p) : ChartAlgebra k p :=
  Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals.generators_isAlgebraic hO hW h4 hA hF hR

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
