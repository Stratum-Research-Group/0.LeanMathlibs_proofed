import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TaylorSumOrder
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem taylor_factorization {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTaylorExpansion : HullDynamics.taylorExpansion.{u} p) : TaylorFactorization k p := by
  intro K P _ _ _ _ _ η n n' j T _
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  exact TaylorPoints.exists_taylor_factorization hTaylorExpansion T

theorem taylor_expansion_at_point {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hUU : HullDynamics.unitSubgroup.{u} p) : TaylorExpansionAtPoint k p := by
  intro K P _ _ _ _ _ η n n' j T _ E
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  exact TaylorPoints.hasTaylorExpansion_at hUU T E

theorem residueField_extension_finite {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTaylorExpansion : HullDynamics.taylorExpansion.{u} p) : ResidueFieldProperties k p := by
  intro K P _ _ _ _ _ η n n' j m T _
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  exact TaylorPoints.reduction_map_ops hTaylorExpansion T

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
