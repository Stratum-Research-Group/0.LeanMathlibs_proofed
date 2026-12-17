import Desingularization.SemistableReduction.LogChartAlgebra.LocalToricStructure
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrders
import Desingularization.SemistableReduction.LevelModels.RationalCones.LatticeForms
namespace Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem tropicalization_mem_monomialLattice {V : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} {η : Subalgebra k K} {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π η) :
    tropicalization V π η m ∈ monomialLattice V π η :=
  AddSubgroup.subset_closure ⟨m, hm, rfl⟩

end

end Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
