import Desingularization.WeakFactorization.WallCharts.CenterLocalization
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord Desingularization.WeakFactorization
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

structure OrbitPoint {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (F : GradedExtension k K L) (Wd : Wall F Y I) (R0 : Subalgebra k K) where
  chartAlgebra : Subalgebra k L
  chartAlgebra_mem_charts : chartAlgebra ∈ Wd.charts
  base_mem_spec : R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero chartAlgebra)
  chartAlgebra_invariant : Desingularization.SemistableReduction.BallFamilies.IsMuInvariant F.embedding F.gradingElement chartAlgebra
  localAlgebra : Subalgebra k L
  localAlgebra_mem_spec : localAlgebra ∈ _root_.Desingularization.LogRegularModels.spec chartAlgebra
  comap_localAlgebra : localAlgebra.comap F.embedding = R0
  exists_eq_unit_mul_of_hasWeight : ∀ {w : ℤ} {x : L}, x ∈ localAlgebra → Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement w x → ∃ g, _root_.Desingularization.LogRegularModels.IsUnitIn R0 g ∧ ∃ a ∈ chartAlgebra, Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement w a ∧ x = F.embedding g * a
  isU : ∀ {n : ℤ} {a : L}, a ∈ chartAlgebra → Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement n a →
    (_root_.Desingularization.LogRegularModels.IsUnitIn localAlgebra a ↔ ∃ b ∈ chartAlgebra, Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (-n) b ∧ ∃ u, _root_.Desingularization.LogRegularModels.IsUnitIn R0 u ∧ a * b = F.embedding u)
  logCoords : _root_.Desingularization.LogRegularModels.LogCoordinates localAlgebra (Wd.boundary localAlgebra)
  mem_exponentCone_iff_nonneg : ∀ a, a ∈ logCoords.Q ↔ ∀ j, 0 ≤ a j
  isHomogeneous_monomialCoord : ∀ j, Desingularization.SemistableReduction.BallFamilies.IsMuHomogeneous F.embedding F.gradingElement (logCoords.e j : L)
  isHomogeneous_freeCoord : ∀ j, Desingularization.SemistableReduction.BallFamilies.IsMuHomogeneous F.embedding F.gradingElement (logCoords.y j)

theorem isHomogeneous_of_mem_gradedPiece (F : GradedExtension k K L) {f : L} (h : ∃ l, f ∈ F.grading.pc l) : Desingularization.SemistableReduction.BallFamilies.IsMuHomogeneous F.embedding F.gradingElement f := by
  obtain ⟨l, hl⟩ := h
  have hl' : l = fun _ => l 0 := funext fun i => congrArg l (Subsingleton.elim i 0)
  rw [hl'] at hl
  exact ⟨l 0, (F.6 (l 0) f).mp hl⟩

end Desingularization.WeakFactorization.WallCharts
