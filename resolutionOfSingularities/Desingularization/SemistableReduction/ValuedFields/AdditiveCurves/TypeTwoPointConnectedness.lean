import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TypeTwoPointCriterion
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

theorem isTypeTwoPoint_of {p : ℕ} (hO : OpenFinitenessCondition.{u}) (h1 : onePoint.{u} p) :
    DiskConnectedness.typeTwoPoint.{u} p :=
  TypeTwoPoints.isTypeTwoPoint hO h1

theorem isConnected_of_dim_one {p : ℕ} [Fact p.Prime] (hO : OpenFinitenessCondition.{u}) (h1 : onePoint.{u} p) :
    IsOneMinusConnected.{u} p :=
  isConnected_of_isTypeTwo exists_amalgamation exists_isAlgClosed_ambient_field (isTypeTwoPoint_of hO h1)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
