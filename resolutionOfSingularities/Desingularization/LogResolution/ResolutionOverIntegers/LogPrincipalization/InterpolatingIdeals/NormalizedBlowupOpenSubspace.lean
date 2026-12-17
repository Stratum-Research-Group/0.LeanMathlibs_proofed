import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.NormalizedBlowupChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace NormalizedBlowupOpenSubspace
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem exists_isOpenSubspace_normalizedBlowup (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hM : ModelProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {Vt V' : PointSpace Λ K}
    (hVt : StablePrincipalization.IsSncInvariantOpen F Vt) (hV' : StablePrincipalization.IsSncInvariantOpen F V') (hOv : StablePrincipalization.LiesOver V' Vt) :
    ∃ I : IdealSheaf Λ K, IsCoherentIdeal Vt I ∧ IsCosupportedIn Vt I (StablePrincipalization.frameBoundaryIdeal F) ∧ IsOpenSubspace V' (normalizedBlowup Vt I) := by
  obtain ⟨⟨Wt, hWt, hVtW⟩, -⟩ := hVt
  obtain ⟨⟨W1, ⟨s', hs', rfl⟩, hV'o⟩, -⟩ := hV'
  have hQ := hM.pullbackIdealQuasiCoherent K j F Wt Vt s' hWt hVtW hs'
  refine ⟨pullback F.X s', hQ.1, hQ.2.2, fun R hR => ?_, hV'o.2⟩
  have hRn := hV'o.1 hR
  obtain ⟨R₀, hR₀, j, hj, hj0, A, hA, hRA, hdom⟩ := id hRn
  obtain ⟨Rt, hRt, hdomt⟩ := hOv R hR
  obtain ⟨Jt, -, rfl⟩ := hWt
  have hRtn := hVtW.1 hRt
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hdom1⟩ := id hRtn
  have hLocR : IsLocalSubalgebra R := isLocalSubalgebra_of_mem_normalizedBlowup hB hRn
  have hLocRt : IsLocalSubalgebra Rt := isLocalSubalgebra_of_mem_normalizedBlowup hB hRtn
  have hvar := F.var
  have h10 : R₁ = R₀ := hV.dom_eq hvar hR₁ hR₀ hLocR (dominates_trans hdomt hdom1) hdom
  subst h10
  have hunder : ∀ R' ∈ F.X, Dominates Rt R' → R' = R₁ := fun R' hR' hd =>
    hV.dom_eq hvar hR' hR₁ hLocRt hd hdom1
  have hsub : s' R₁ ⊆ pullback F.X s' Rt := fun g hg => Submodule.subset_span ⟨R₁, hR₁, hdom1, hg⟩
  have hAR : A ≤ R := NormalizedBlowupProperties.le_of_mem_spec hRA
  have hdivA : ∀ g ∈ s' R₁, g / j ∈ R := fun g hg => by
    apply hAR; rw [hA]; apply NormalizedBlowupProperties.le_normalization
    exact Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩)
  refine ⟨Rt, hRt, j, hsub hj, hj0, _, rfl, ?_, hdomt⟩
  refine hB.mid hRA ?_ ?_
  · rw [hA]
    apply NormalizedBlowupProperties.normalization_mono hB
    apply Algebra.adjoin_mono
    exact Set.union_subset_union hdom1.1 (Set.image_mono hsub)
  · apply NormalizedBlowupProperties.normalization_le hB _ (isNormal_of_mem_normalizedBlowup hB hRn)
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hdomt.1 hx
    · refine div_mem_of_mem_spanIn hdomt.1 ?_ hf
      rintro g ⟨R', hR', hd, hg⟩
      rw [hunder R' hR' hd] at hg
      exact hdivA g hg

end NormalizedBlowupOpenSubspace
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
