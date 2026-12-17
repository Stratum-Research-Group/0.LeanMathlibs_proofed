import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CenteredCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormCenteredWithBoundaryNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.PointAtCenter
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterOnNormalizedBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsSeminormCentredWithCharNorm Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem idealNorm_bounds_of_one_not_mem_pullback (hPF : ValuativePointProperties k) (hI : IdealSheafProperties k) {jj : ℕ} (F : EquivariantBoundaryVariety k K jj) {w : LocalSeminorm k K} {R R₀ : Subalgebra k K}
    (hwR : w.R = ⊤) (hwc : w.IsCentredAt R) (hR₀X : R₀ ∈ F.X) (hdom : Dominates R R₀) (h1 : (1 : K) ∉ pullback F.X F.π R) :
    0 < idealNorm F.X F.π w ∧ idealNorm F.X F.π w < 1 ∧ ∀ f ∈ F.π R₀, w.v f ≤ idealNorm F.X F.π w := by
  have hc0 : w.IsCentredAt R₀ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsSeminormCentredWithCharNorm.isCentredAt_of_dominates hwc hdom
  obtain ⟨hsub, -, T, hTf, ⟨f0, hf0T, hf0⟩, hT⟩ := hI.at_pt (isOpenSubspace_self F.var) F.idl hR₀X
  have hTπ : T ⊆ F.π R₀ := by
    intro t ht
    rw [hT]
    exact Submodule.subset_span ht
  have hTR : T ⊆ R₀ := fun t ht => hsub (hTπ ht)
  obtain ⟨⟨g, hgT, hg⟩, hle⟩ := hPF.norm F.var hR₀X hc0 hTf ⟨f0, hf0T⟩ hTR hT
  refine ⟨?_, ?_, hle⟩
  · have hpos : 0 < w.v f0 := by
      rcases (w.nonneg f0).lt_or_eq with h | h
      · exact h
      · exfalso
        have hmem : f0 ∈ w.R := by rw [hwR]; trivial
        have := (w.supp f0 hmem).1 h.symm
        apply this
        refine ⟨hmem, hf0, ?_⟩
        rw [hwR]; trivial
    exact lt_of_lt_of_le hpos (hle f0 (hTπ hf0T))
  · rw [hg]
    have hgR : g ∈ R := hdom.1 (hTR hgT)
    refine (((hwc.2 g hgR).1).lt_of_ne ?_)
    intro heq
    have hnu : ¬ ¬ IsUnitIn R g := fun hn => (lt_irrefl (1 : ℝ)) (heq ▸ ((hwc.2 g hgR).2.2 hn))
    have hu : IsUnitIn R g := not_not.1 hnu
    apply h1
    have hgP : g ∈ pullback F.X F.π R := Submodule.subset_span ⟨R₀, hR₀X, hdom, hTπ hgT⟩
    have hsm := Submodule.smul_mem (Submodule.span R {f | ∃ R' ∈ F.X, Dominates R R' ∧ f ∈ F.π R'})
      (⟨g⁻¹, hu.2.2⟩ : R) hgP
    have e : ((⟨g⁻¹, hu.2.2⟩ : R) • g) = (1 : K) := by
      show g⁻¹ * g = 1
      exact inv_mul_cancel₀ hu.2.1
    rw [e] at hsm
    exact hsm

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterOnNormalizedBlowup
