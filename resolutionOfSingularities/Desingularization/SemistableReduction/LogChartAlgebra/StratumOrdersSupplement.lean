import Desingularization.SemistableReduction.LogChartAlgebra.LocalToricStructure
import Desingularization.SemistableReduction.LogChartAlgebra.VarietyCharts
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasics
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrders
import Desingularization.Statements

open scoped BigOperators

namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

end

section
variable (hL : LocalToricStructure k) {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hP : IsPoint ξ) (hC : IsBoundaryComponent π ξ)
include hL hP hC

theorem ord_eq_zero_iff_isUnit {m : K} (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials π ξ) : ord π ξ m = 0 ↔ _root_.Desingularization.LogRegularModels.IsUnitIn ξ m :=
  ((hL.ordF K π ξ hP hC).1 m hm m hm).2.2.2

end

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices

