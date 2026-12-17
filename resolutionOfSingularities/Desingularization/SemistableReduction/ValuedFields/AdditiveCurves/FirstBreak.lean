import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.OrthogonalBasisOfBases
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ZeroVariables
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

theorem finiteZeros {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    FiniteZeros.{u} :=
  EtaleNewton.of_fin_zero

theorem firstBreak_of_prime {p : ℕ} [Fact p.Prime] : firstBreak.{u} p :=
  EtaleNewton.exists_firstBreak p

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
