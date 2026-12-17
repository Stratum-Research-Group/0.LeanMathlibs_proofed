import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.LogResolution.TorusFamilies.PowerSeriesDeformations
open MvPowerSeries
namespace Desingularization.LogResolution.Torification.BallCoefficientAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

noncomputable def cAlgHom : K →ₐ[k] MvPowerSeries σ K :=
  { (C : K →+* MvPowerSeries σ K) with
    commutes' := fun c => (MvPowerSeries.algebraMap_apply (σ := σ) (A := K) (r := c)).symm }

@[simp] theorem cAlgHom_apply (f : K) : (cAlgHom (k := k) (σ := σ) f) = C f := rfl

end Desingularization.LogResolution.Torification.BallCoefficientAlgebra
