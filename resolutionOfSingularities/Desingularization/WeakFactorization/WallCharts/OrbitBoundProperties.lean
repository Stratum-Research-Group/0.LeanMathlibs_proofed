import Desingularization.WeakFactorization.WallCharts.OrbitChartData.OrbitChartDefinitions
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.WeakFactorization
universe u

def OrbitCoordDimension (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Prop :=
  ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (Wd : Wall F Y I) (R0 : Subalgebra k K) (o : OrbitPoint F Wd R0) (p : Ideal o.chartAlgebra), p.IsPrime →
    (∀ a : o.chartAlgebra, a ∈ p ↔ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (a : L)) → Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.localizationAtLargestHomogeneousIdeal F.transcendental o.chartAlgebra_invariant p = o.localAlgebra →
    ∀ (lam : ℤ) (ν : L), _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra ν → Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement lam ν →
    (∀ (a : L) (w : ℤ), _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra a → Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement w a → ∃ n : ℤ, w = n * lam) →
    ∀ (d : ℕ) (W : Fin d → K), _root_.Desingularization.LogRegularModels.IsResidueTranscendenceBasis R0 W → Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate.IsResidueSeparating R0 W →
      o.logCoords.d = d + (if lam = 0 then 0 else 1)

def OrbitWeightBound (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Prop :=
  ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (Wd : Wall F Y I), ∃ N : ℕ, ∀ (R0 : Subalgebra k K) (o : OrbitPoint F Wd R0),
    (∀ (x : L) (w : ℤ), _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra x → Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement w x → w ≠ 0 →
      ∃ (x' : L) (w' : ℤ), _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra x' ∧ Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement w' x' ∧ w' ≠ 0 ∧ |w'| ≤ N) ∧
    ((∀ (x : L) (w : ℤ), _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra x → Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement w x → w = 0) →
      (∀ i w, Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement w (o.logCoords.e i : L) → |w| ≤ N) ∧ ∀ j w, Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement w (o.logCoords.y j) → |w| ≤ N)

end Desingularization.WeakFactorization.WallCharts
