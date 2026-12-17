import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.TriangularAutomorphismDefs
import Desingularization.SemistableReduction.LevelSubgroups.ModelEmbeddingTranslation
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

theorem statesDifferByTriangularAut {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hVC : UniversalPolydiscs.VirtualCoordinatesAreUniversalPolydiscFibers k p) (hFV : UniversalPolydiscs.UniversalPolydiscFiberBaseChangeAndVolume k p) (hFH : UniversalPolydiscs.UniversalPolydiscFiberIsHomogeneous k) : StatesDifferByTriangularAut k p := by
  intro K P _ _ _ _ _ v η hV _ _ n t j hj hP ht
  have : Algebra.EssFiniteType k K := hV.1
  refine ⟨?_, ?_⟩
  · intro S S' hM
    exact TangentSubstitution.exists_isAut_embedding_eq_subst_of_model_eq hVC hFH η t j hj hP ht S S' hM
  · intro S a ha
    exact TangentSubstitution.exists_model_embedding_eq_cmp_translate hVC hFV hFH η t j hj hP ht S a ha

end Desingularization.SemistableReduction.AnalyticFrames
