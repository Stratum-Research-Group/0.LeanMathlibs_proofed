import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.Algebraicity
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

theorem endomorphismAlgebra_of_existsFrame {p : ℕ} [Fact p.Prime] (hExistsFrame : ExistsFrame.{u} p) (hA : ambientAlgebraicClosure.{u}) : endomorphismAlgebra.{u} p := by
  intro κ L _ _ _ _ _ k₁ N m j u w x J Γ hu hJ hW hwi hxi hxw halg hΓ i
  exact EndomorphismAlgebraicity.isAlgebraic hExistsFrame hA κ L k₁ N m j u w x J Γ hu hJ hW hwi hxi hxw halg hΓ i

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
