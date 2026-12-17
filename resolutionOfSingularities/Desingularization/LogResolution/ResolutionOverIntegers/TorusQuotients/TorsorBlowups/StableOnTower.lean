import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSliceGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GeometricInputs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereCompactness
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenMonomialBoundOnSlice
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.BoundaryMonoidGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RatioLevelIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.LevelIdealStability
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']

theorem pullback_pullToExtension (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X : PointSpace k K} {X'' : PointSpace k K'} (hX : IsNormalVariety X)
    (hX'' : IsNormalVariety X'') (hov : ∀ R' ∈ X'', ∃ R ∈ X, Dominates (comapBase (K := K) R') R)
    (J : IdealSheaf k K) {R Rx : Subalgebra k K'} (hRx : Rx ∈ X'') (hl : IsLocalSubalgebra R) (hd : Dominates R Rx) :
    pullback X'' (pullToExtension X J) R = pullToExtension X J R := by
  rw [hI.pull_at hX'' hRx hl hd]
  obtain ⟨R0, hR0, hd0⟩ := hov Rx hRx
  have hlR := CubeExtension.isLocalSubalgebra_comapBase (K := K) hl
  have hdR : Dominates (comapBase (K := K) R) R0 := PrincipalBoundaryGenerator.dominates_trans (PrincipalBoundaryGenerator.dominates_comapBase hd) hd0
  have key : ∀ R' : Subalgebra k K', Dominates (comapBase (K := K) R) (comapBase (K := K) R') →
      Dominates (comapBase (K := K) R') R0 →
      {f | ∃ R1 ∈ X, Dominates (comapBase (K := K) R') R1 ∧ f ∈ J R1} = J R0 := by
    intro R' hR' hR'0
    ext f
    constructor
    · rintro ⟨R1, hR1, hd1, hf⟩
      have : R1 = R0 := hV.dom_eq hX hR1 hR0 hlR (PrincipalBoundaryGenerator.dominates_trans hR' hd1) hdR
      rw [← this]
      exact hf
    · intro hf
      exact ⟨R0, hR0, hR'0, hf⟩
  unfold pullToExtension
  rw [key Rx (PrincipalBoundaryGenerator.dominates_comapBase hd) hd0, key R (PrincipalBoundaryGenerator.dominates_refl _) hdR, CoherentIdeal.spanIn_spanIn hd.1]
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.LevelIdealStability
