import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PreimageSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

section
variable {Λ : Type u} [CommRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]
  {ξ : Subalgebra Λ L} {ρ : ξ →ₐ[Λ] M}

theorem dominates_trans {A B C : Subalgebra Λ L} (h1 : Dominates C B) (h2 : Dominates B A) : Dominates C A :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem exists_mem_spec_dominates_preimageSubalgebra (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {A₀ : Subalgebra Λ L} (hA₀ξ : A₀ ≤ ξ)
    {R : Subalgebra Λ M} (hR : R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A₀))) :
    ∃ R₁, R₁ ∈ spec A₀ ∧ Dominates (preimageSubalgebra ρ R) R₁ := by
  have hRl : IsLocalSubalgebra R := (hb.spec_iff.1 hR).1
  have hQl := isLocalRing_comap hker hRl
  have hA₀Q : A₀ ≤ preimageSubalgebra ρ R :=
    le_comap_of_imagePoint_le hA₀ξ ((RadiusTorsor.le_normalization _).trans (RadiusTorsor.le_of_mem_spec hR))
  obtain ⟨R₁, ⟨h1, h2⟩, -⟩ := hb.centre hQl hA₀Q
  exact ⟨R₁, h1, h2⟩

end

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem normalizedClosureIsNormalVariety : NormalizedClosureIsNormalVariety.{u} p := by
  intro K _ _ _ F hF W hW O hOW hODVR KH _ _ _ ρ hρ
  have hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  have hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p
  have hnf : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizationIsFiniteChart p
  have hWv : IsNormalVariety W := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var (K := K) hW).1
  have hker := hρ.2
  have hsurj := hρ.1
  obtain ⟨s, hsfin, -, hsch, hWeq⟩ := hWv.1
  have hsW : ∀ A ∈ s, spec A ⊆ W := fun A hA => by rw [hWeq]; exact Set.subset_biUnion_of_mem hA
  have hcov : ∀ R ∈ W, ∃ A ∈ s, R ∈ spec A := fun R hR => by
    have h := hR
    rw [hWeq] at h
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 h
    exact ⟨A, hA, hRA⟩
  refine ⟨⟨(fun A => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint O ρ A)) '' {A | A ∈ s ∧ A ≤ O},
    (hsfin.subset (by intro A h; exact h.1)).image _, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨A, hA, hOA⟩ := hcov O hOW
    exact ⟨_, A, ⟨hA, RadiusTorsor.le_of_mem_spec hOA⟩, rfl⟩
  · rintro _ ⟨A, ⟨hA, hAO⟩, rfl⟩
    exact (Normalization.isNormalAffineChart_normalization_imagePoint hb hv hnf hker hsurj hWv hOW (hsch A hA) (hsW A hA) hAO).1
  · ext S
    constructor
    · rintro ⟨A₀, hA₀, hA₀W, hA₀O, hS⟩
      obtain ⟨R₁, hR₁s, hd₁⟩ := exists_mem_spec_dominates_preimageSubalgebra hb hker hA₀O hS
      obtain ⟨A, hA, hR₁A⟩ := hcov R₁ (hA₀W hR₁s)
      obtain ⟨hAO, hSA⟩ := mem_spec_normalization_imagePoint_of_isNormalVariety hb hv hnf hker hsurj hWv hOW hA₀ hA₀O hS hR₁s hd₁ (hsch A hA) hR₁A
        (hsW A hA) hA₀W
      exact Set.mem_iUnion₂.2 ⟨_, ⟨A, ⟨hA, hAO⟩, rfl⟩, hSA⟩
    · intro h
      obtain ⟨_, ⟨A, ⟨hA, hAO⟩, rfl⟩, hSA⟩ := Set.mem_iUnion₂.1 h
      exact ⟨A, hsch A hA, hsW A hA, hAO, hSA⟩
  · intro S hS S' hS' V hV hdS hdS'
    obtain ⟨A₀, hA₀, hA₀W, hA₀O, hSs⟩ := hS
    obtain ⟨A₀', hA₀', hA₀W', hA₀O', hSs'⟩ := hS'
    obtain ⟨R₁, hR₁s, hd₁⟩ := exists_mem_spec_dominates_preimageSubalgebra hb hker hA₀O hSs
    obtain ⟨R₁', hR₁s', hd₁'⟩ := exists_mem_spec_dominates_preimageSubalgebra hb hker hA₀O' hSs'
    have hval := mem_or_inv_mem_preimageSubalgebra hker hODVR.1 hV
    have he : R₁ = R₁' := hWv.2 R₁ (hA₀W hR₁s) R₁' (hA₀W' hR₁s') (preimageSubalgebra ρ V) hval
      (dominates_trans (dominates_preimageSubalgebra hker hdS) hd₁) (dominates_trans (dominates_preimageSubalgebra hker hdS') hd₁')
    subst he
    obtain ⟨A, hA, hR₁A⟩ := hcov R₁ (hA₀W hR₁s)
    obtain ⟨-, h1⟩ := mem_spec_normalization_imagePoint_of_isNormalVariety hb hv hnf hker hsurj hWv hOW hA₀ hA₀O hSs hR₁s hd₁ (hsch A hA) hR₁A
      (hsW A hA) hA₀W
    obtain ⟨-, h2⟩ := mem_spec_normalization_imagePoint_of_isNormalVariety hb hv hnf hker hsurj hWv hOW hA₀' hA₀O' hSs' hR₁s' hd₁' (hsch A hA) hR₁A
      (hsW A hA) hA₀W'
    have hVl : IsLocalSubalgebra V := (hb.val hV).1
    obtain ⟨T, -, huniq⟩ := hb.centre hVl ((RadiusTorsor.le_of_mem_spec h1).trans hdS.1)
    exact (huniq S ⟨h1, hdS⟩).trans (huniq S' ⟨h2, hdS'⟩).symm

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
