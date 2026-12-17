import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RescaleRenameTranslation
open scoped BigOperators
open MvPowerSeries IntermediateField
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem generatesOverPthPowers_sumElim (i : K →ₐ[k] K') (T : K') {σ : Type} (x : σ → K) (hv : IsAlgIndepGenerators i ![T]) (hs : GeneratesOverPthPowers k x) :
    GeneratesOverPthPowers k (Sum.elim (fun a => i (x a)) (fun _ : Unit => T)) :=
  Desingularization.LogResolution.FFiniteRings.PDegree.IsPGenerating.top_of_adjoin_eq_top i hs hv.2
    (by
      rintro _ ⟨a, rfl⟩
      exact ⟨Sum.inl a, rfl⟩)
    (by
      rintro _ ⟨a, rfl⟩
      rw [Fin.fin_one_eq_zero a]
      exact ⟨Sum.inr (), rfl⟩)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations
