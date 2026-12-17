import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.StableOnTower
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.LevelIdealStability
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K']

theorem LevelIdealStability.mem_boundaryMonoid_of_pullback_eq_spanIn (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K' j) {I : IdealSheaf k K'} (hQ : F.IsAdmissibleIdeal F.X I)
    {R Rx : Subalgebra k K'} (hRx : Rx ∈ F.X) (hl : IsLocalSubalgebra R) (hd : Dominates R Rx) {g : K'}
    (hg : pullback F.X I R = spanIn R {g}) : g ∈ boundaryMonoid (pullback F.X F.π) R := by
  have hgI : g ∈ pullback F.X I R := by
    rw [hg]
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn _ _ (Set.mem_singleton g)
  have hsub : pullback F.X I R ⊆ (R : Set K') := by
    rw [hI.pull_at F.var hRx hl hd]
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_of_subset (fun x hx => hd.1 (idealSheaf_subset_of_isCoherentIdeal F.X I F.var hQ.1 Rx hRx hx))
  have hgR : g ∈ R := hsub hgI
  refine ⟨hgR, ?_, ?_⟩
  · rintro rfl
    obtain ⟨f, hf, hf0⟩ := PrincipalBoundaryGenerator.exists_ne_zero_mem_of_isCoherentIdeal hv F.var hQ.1 hRx
    have hfI : f ∈ pullback F.X I R := by
      rw [hI.pull_at F.var hRx hl hd]
      exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn _ _ hf
    rw [hg] at hfI
    obtain ⟨r, hr⟩ := PrincipalBoundaryGenerator.mem_spanIn_singleton_iff.1 hfI
    exact hf0 (by rw [← hr, mul_zero])
  · rw [hI.pull_at F.var hRx hl hd]
    apply PrincipalBoundaryGenerator.spanIn_subset_radicalIn hgR
    intro x hx
    have hx' : x ∈ pullback F.X F.π Rx := by
      rw [hI.pull_self F.var F.idl hRx]
      exact hx
    obtain ⟨hxR, n, hn⟩ := hQ.2.2 Rx hRx hx'
    refine ⟨hd.1 hxR, n, ?_⟩
    rw [← hg, hI.pull_at F.var hRx hl hd]
    exact PrincipalBoundaryGenerator.spanIn_mono_subalgebra hd.1 hn
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
