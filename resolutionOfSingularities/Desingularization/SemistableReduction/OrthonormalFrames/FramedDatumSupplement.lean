import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PowerSeriesModels
import Desingularization.CompleteValuedFields.GaussField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TriangularPBasisFrames
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.StableArcs
import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierTowerDefs
import Desingularization.SemistableReduction.OrthonormalFrames.FramedDatum
import Desingularization.Statements

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus

attribute [instance] _root_.Desingularization.SemistableReduction.AffinoidFrames.BigIsometricExtension.instNormedField _root_.Desingularization.SemistableReduction.AffinoidFrames.BigIsometricExtension.um _root_.Desingularization.SemistableReduction.AffinoidFrames.BigIsometricExtension.instAlgebra

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

variable (S : PowerSeriesModel p ι t j) (hj : j ≤ n)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

variable [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

end

end Desingularization.SemistableReduction.AffinoidFrames

