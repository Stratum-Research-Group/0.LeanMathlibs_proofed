import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BlowupFrameStructure
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BlowupFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

def NormalizedBlowupPreservesQuasiProjective (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (X : PointSpace k K) (J : IdealSheaf k K),
    IsNormalVariety X → IsCoherentIdeal X J → IsQuasiProjective X → IsQuasiProjective (normalizedBlowup X J)

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem idealsCosupportedInBoundary_blowupFrame (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hM : ModelProperties k) (F : EquivariantBoundaryVariety k K 0) {l : ℕ} (Is : Fin l → IdealSheaf k K)
    (hIZ : IdealsCosupportedInBoundary F Is) : IdealsCosupportedInBoundary (normalizedBlowupBoundaryFrame hI hM F) (fun i => pullback F.X (Is i)) := fun i =>
  have h := hI.pull_idl F.var (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.isOpenSubspace_self hV (normalizedBlowup_isNormalVariety_and_isModification hM F).1) (normalizedBlowup_isNormalVariety_and_isModification hM F).2.2.1.1 (hIZ i).1
  ⟨h.1, h.2.1 F.π (hIZ i).2⟩

theorem logPrincipalizationNearBoundary_of_blowupFrame (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hM : ModelProperties k) (F : EquivariantBoundaryVariety k K 0)
    {l : ℕ} (Is : Fin l → IdealSheaf k K) (hE : LogPrincipalizationNearBoundary (normalizedBlowupBoundaryFrame hI hM F) (fun i => pullback F.X (Is i))) :
    LogPrincipalizationNearBoundary F Is := by
  obtain ⟨J', hJ', hc⟩ := hE
  have hJ'F : F.IsAdmissibleIdeal (normalizedBlowup F.X F.π) J' := (isAdmissibleIdeal_blowupFrame_iff hI hM F J').1 hJ'
  obtain ⟨J'', d, hJ'', heq, -⟩ := hM.blowupBlowup K 0 F F.π J' (hM.self F).2 hJ'F
  refine ⟨J'', hJ'', fun R hR => ?_⟩
  rw [heq] at hR
  have nv := hN.var (normalizedBlowup_isNormalVariety_and_isModification hM F).1 hJ'.1
  obtain ⟨A, hA, hRA, -⟩ := hV.pt nv.1 hR
  have hloc : IsLocalSubalgebra R := (hB.pt ⟨A, hA, hRA⟩).1
  have hov := nv.2.1.1 R hR
  have e : ∀ J, pullback (normalizedBlowup F.X F.π) (pullback F.X J) R = pullback F.X J R := fun J =>
    hI.pull_pull F.var (normalizedBlowup_isNormalVariety_and_isModification hM F).1 (normalizedBlowup_isNormalVariety_and_isModification hM F).2.2.1.1 hloc hov
  obtain ⟨h1, h2⟩ := hc R hR
  refine ⟨fun hn => ?_, fun i => ?_⟩
  · have h1' : (1 : K) ∉ pullback (normalizedBlowup F.X F.π) (pullback F.X F.π) R → IsStrictNormalCrossingsPrincipal (pullback (normalizedBlowup F.X F.π) (pullback F.X F.π)) R := h1
    exact isStrictNormalCrossingsPrincipal_congr (e F.π) (h1' (by rw [e]; exact hn))
  · have h2' : IsPrincipalAt (pullback (normalizedBlowup F.X F.π) (pullback F.X (Is i))) R := h2 i
    unfold IsPrincipalAt at *
    rw [← e]; exact h2'
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BlowupFrames
