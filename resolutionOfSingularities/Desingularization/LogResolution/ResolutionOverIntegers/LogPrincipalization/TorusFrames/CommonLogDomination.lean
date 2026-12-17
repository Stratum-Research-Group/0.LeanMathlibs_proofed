import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominationAndHull
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.AdmissibleIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizationAndRadical
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace RadiusTorsorCentering

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem mem_boundaryMonoid_pullback_of_dominates (hP : ValuativePointProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {w : LocalSeminorm Λ K} {Rs R' R1 : Subalgebra Λ K}
    (hc' : w.IsCentredAt R') (hR1 : R1 ∈ F.X) (hds : Dominates Rs R1) (hcs : w.IsCentredAt Rs) (hd : Dominates R' Rs)
    {m : K} (hm : m ∈ boundaryMonoid (pullback F.X F.π) Rs) : m ∈ boundaryMonoid (pullback F.X F.π) R' := by
  refine ⟨hd.1 hm.1, hm.2.1, ?_⟩
  show spanIn R' _ ⊆ _
  refine RadicalsAndNormalization.spanIn_subset_radicalIn (hd.1 hm.1) ?_
  rintro f ⟨R0, hR0, hd0, hf⟩
  obtain rfl := hP.cen_uniq F.var hR0 hR1 (EmptyNormSphere.isCentredAt_of_dominates hc' hd0) (EmptyNormSphere.isCentredAt_of_dominates hcs hds)
  exact RadicalsAndNormalization.radicalIn_mono hd.1 (hm.2.2 (NormSphereGermAxioms.mem_pullback_of_dominates hR0 hds hf))

theorem pullback_subset_spanIn_of_dominates (hP : ValuativePointProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {w : LocalSeminorm Λ K} {Rs R' R1 : Subalgebra Λ K}
    (hc' : w.IsCentredAt R') (hR1 : R1 ∈ F.X) (hds : Dominates Rs R1) (hcs : w.IsCentredAt Rs) (hd : Dominates R' Rs)
    {J : IdealSheaf Λ K} {T : Set K} (hcov : pullback F.X J Rs ⊆ spanIn Rs T) : pullback F.X J R' ⊆ spanIn R' T := by
  refine NormSphereGermAxioms.spanIn_subset_spanIn_of_le le_rfl ?_
  rintro f ⟨R0, hR0, hd0, hf⟩
  obtain rfl := hP.cen_uniq F.var hR0 hR1 (EmptyNormSphere.isCentredAt_of_dominates hc' hd0) (EmptyNormSphere.isCentredAt_of_dominates hcs hds)
  exact NormSphereGermAxioms.spanIn_subset_spanIn_of_le hd.1 (fun y hy => Submodule.subset_span hy) (hcov (NormSphereGermAxioms.mem_pullback_of_dominates hR0 hds hf))

end

end RadiusTorsorCentering
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
