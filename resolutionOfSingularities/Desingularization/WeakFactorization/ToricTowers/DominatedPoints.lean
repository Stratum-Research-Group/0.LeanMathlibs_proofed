import Desingularization.WeakFactorization.ToricTowers.TowerHypotheses
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

variable (k : Type u) [Field k] [PerfectField k]

private theorem exists_affineChart_of_mem_normalVariety {K : Type u} [Field K] [Algebra k K]
    {X : _root_.Desingularization.LogRegularModels.Model k K} {R : Subalgebra k K}
    (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hR : R ∈ X) :
    ∃ A, _root_.Desingularization.LogRegularModels.IsAffineChart A ∧
      R ∈ _root_.Desingularization.LogRegularModels.spec A := by
  obtain ⟨⟨s, -, -, hs, hXs⟩, -⟩ := hX
  rw [hXs] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.mp hR
  exact ⟨A, hs A hA, hRA⟩

private theorem isLocal_of_mem_normalVariety {K : Type u} [Field K] [Algebra k K]
    {X : _root_.Desingularization.LogRegularModels.Model k K} {R : Subalgebra k K}
    (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hR : R ∈ X) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA⟩ := exists_affineChart_of_mem_normalVariety k hX hR
  exact Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.isLocalSubalgebra_of_mem_spec
    (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k) hRA

theorem dominated_point_unique : DominatedPointUnique k := by
  intro K _ _ X X' R R1 R2 hX hX' hR hR1 hR2 hd1 hd2
  obtain ⟨O, hO, hOR⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isValuationSubalgebra_dominates
      (isLocal_of_mem_normalVariety k hX' hR)
  exact hX.2 R1 hR1 R2 hR2 O hO
    (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_trans hOR hd1)
    (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_trans hOR hd2)

theorem isLocal_of_mem_variety {K : Type u} [Field K] [Algebra k K] {X : _root_.Desingularization.LogRegularModels.Model k K} {R : Subalgebra k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    (hR : R ∈ X) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  exact isLocal_of_mem_normalVariety k hX hR

theorem isPoint_of_mem_variety {K : Type u} [Field K] [Algebra k K] {X : _root_.Desingularization.LogRegularModels.Model k K} {R : Subalgebra k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    (hR : R ∈ X) : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := by
  exact exists_affineChart_of_mem_normalVariety k hX hR

end Desingularization.WeakFactorization.ToricTowers
