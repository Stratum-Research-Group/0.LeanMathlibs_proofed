import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormalizedClosureNormality
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupQuasiProjective
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

section
variable {Λ : Type u} [CommRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]
  {ξ : Subalgebra Λ L} {ρ : ξ →ₐ[Λ] M}

theorem mem_spec_normalization_imagePoint_of_isNormalAffineChart (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L))
    {A₀ : Subalgebra Λ L} (hA₀ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₀) (hD₀ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A₀)))
    {R : Subalgebra Λ M} (hR : R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A₀))) {R₁ : Subalgebra Λ L} (hR₁s : R₁ ∈ spec A₀)
    (hd₁ : Dominates (preimageSubalgebra ρ R) R₁) {A : Subalgebra Λ L} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hR₁A : R₁ ∈ spec A)
    (hDA : A ≤ ξ → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A))) :
    A ≤ ξ ∧ R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A)) := by
  have hRn : IsNormal R := (hb.pt ⟨_, hD₀, hR⟩).2.1
  have hAR₁ : A ≤ R₁ := RadiusTorsor.le_of_mem_spec hR₁A
  have hR₁Q : R₁ ≤ preimageSubalgebra ρ R := hd₁.1
  have hAξ : A ≤ ξ := hAR₁.trans (hR₁Q.trans comap_le)
  obtain ⟨f, -, g, hgA, -, hgU, heq⟩ := hb.refine hA₀ hA hR₁s hR₁A
  have hCR₁ : away A g ≤ R₁ := Algebra.adjoin_le (by
    rintro x (hx | hx)
    · exact hAR₁ hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hgU.2.2)
  have hDc := hDA hAξ
  have hA₀C : A₀ ≤ away A g := by
    rw [← heq]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hD₀C : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A₀) ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ (away A g)) :=
    RadiusTorsor.normalization_mono (imagePoint_mono hA₀C)
  have hCR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ (away A g)) ≤ R :=
    RadiusTorsor.normalization_le_of_le (imagePoint_le_of_le_comap (hCR₁.trans hR₁Q)) hRn
  have hRC : R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ (away A g))) := hb.mid hR hD₀C hCR
  have hgξ : g ∈ ξ := hAξ hgA
  have hg0 : g ≠ 0 := hgU.2.1
  have hgUξ : IsUnitIn ξ g := ⟨hgξ, hg0, (hR₁Q.trans comap_le) hgU.2.2⟩
  have hg'D : ρ ⟨g, hgξ⟩ ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A) := RadiusTorsor.le_normalization _ (apply_mem_imagePoint hAξ hgA)
  have hg'0 : ρ ⟨g, hgξ⟩ ≠ 0 := fun h => (hker _).1 h hgUξ
  obtain ⟨hAw, hspec⟩ := hb.away_chart hDc hg'D hg'0
  have hCw : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ (away A g)) ≤ away (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A)) (ρ ⟨g, hgξ⟩) := by
    refine RadiusTorsor.normalization_le_of_le ?_ hAw.2.2
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, hn⟩ := (hb.mem_away hgA hg0).1 hy
    refine (hb.mem_away hg'D hg'0).2 ⟨n, ?_⟩
    have he : ρ ⟨g, hgξ⟩ ^ n * ρ y = ρ ⟨g ^ n * y, hAξ hn⟩ := by
      rw [← map_pow, ← map_mul]; rfl
    show ρ ⟨g, hgξ⟩ ^ n * ρ y ∈ _
    rw [he]
    exact RadiusTorsor.le_normalization _ (apply_mem_imagePoint hAξ hn)
  have hwR : away (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A)) (ρ ⟨g, hgξ⟩) ≤ R := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact RadiusTorsor.normalization_le_of_le (imagePoint_le_of_le_comap (hAR₁.trans hR₁Q)) hRn hx
    · rw [Set.mem_singleton_iff.1 hx]
      obtain ⟨hi, hρi⟩ := exists_inv_mem_and_map_inv_of_ne_zero hker hg'0
      obtain ⟨_, h'⟩ := mem_comap.1 (hR₁Q hgU.2.2)
      rw [← hρi]; exact h'
  have hRw : R ∈ spec (away (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A)) (ρ ⟨g, hgξ⟩)) := hb.mid hRC hCw hwR
  rw [hspec] at hRw
  exact ⟨hAξ, hRw.1⟩

theorem imagePoint_normalization_le_normalization_imagePoint (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L))
    (hξ : ∀ x : L, x ∈ ξ ∨ x⁻¹ ∈ ξ) {A : Subalgebra Λ L} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ≤ ξ) :
    imagePoint ξ ρ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A) := by
  have hAξ : A ≤ ξ := (RadiusTorsor.le_normalization A).trans hA
  rintro _ ⟨y, hy, rfl⟩
  rw [ToricExtensionNormalizedBlowup.ValuativeNormalization.mem_normalization_iff_forall_valuation hb]
  intro V hV hAV
  have hval := mem_or_inv_mem_preimageSubalgebra hker hξ hV
  have hAQ : A ≤ preimageSubalgebra ρ V := fun a ha => mem_comap.2 ⟨hAξ ha, hAV (apply_mem_imagePoint hAξ ha)⟩
  have hyQ := (ToricExtensionNormalizedBlowup.ValuativeNormalization.mem_normalization_iff_forall_valuation hb).1 hy (preimageSubalgebra ρ V) hval hAQ
  obtain ⟨_, h2⟩ := mem_comap.1 hyQ
  exact h2

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
