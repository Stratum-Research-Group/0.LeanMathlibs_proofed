import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.UnipotentInduction
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem exists_central_additiveGroup {p : ℕ} (hU : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.UnipotentCurve.{u} p) : IsCentralAdditiveGroup.{u} p :=
  UnipotentGroups.exists_central_additiveGroup_subgroup hU

theorem exists_triangular_basis_of_unipotent {p : ℕ} [Fact p.Prime] (hC : IsCentralAdditiveGroup.{u} p) : unipotentDatum.{u} p :=
  UnipotentGroups.unipotent_action hC

end Desingularization.SemistableReduction.RegularModels.HullDynamics
