import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StructureOfStrictNormalCrossings
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TranscendenceDegree
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

variable {Λ : Type u} [CommRing Λ]

theorem pullback_eq_of_eq_spanIn {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {X : PointSpace Λ K} (hX : IsNormalVariety X)
    {J : IdealSheaf Λ K} {R : Subalgebra Λ K} (hR : R ∈ X) (hJ : ∃ S : Set K, J R = spanIn R S) :
    pullback X J R = J R := by
  have hset : {f | ∃ R' ∈ X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R' ∧ f ∈ J R'} = J R := by
    ext f
    constructor
    · rintro ⟨R', hR', hd, hf⟩
      obtain ⟨O, hO, hdO⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_isValuationSubalgebra_dominates (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.isLocalSubalgebra_of_mem hX hR)
      have e : R' = R := hX.2 R' hR' R hR O hO (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.dominates_trans hdO hd) hdO
      rw [← e]
      exact hf
    · intro hf
      exact ⟨R, hR, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.dominates_refl _, hf⟩
  obtain ⟨S, e⟩ := hJ
  unfold pullback
  rw [hset, e]
  unfold spanIn
  rw [Submodule.span_eq]

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TranscendenceDegree
