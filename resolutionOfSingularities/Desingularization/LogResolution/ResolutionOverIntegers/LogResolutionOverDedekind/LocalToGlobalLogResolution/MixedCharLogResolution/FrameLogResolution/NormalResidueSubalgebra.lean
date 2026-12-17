import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormalizedClosureQuasiProjective
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

section
variable {Λ : Type u} [CommRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]
  {ξ : Subalgebra Λ L} {ρ : ξ →ₐ[Λ] M}

theorem residueSubalgebra_le_and_nonUnitsIn_subset (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {S : Subalgebra Λ M} {R : Subalgebra Λ L}
    (hd : Dominates (preimageSubalgebra ρ S) R) : residueSubalgebra ξ ρ R ≤ S ∧ nonUnitsIn (residueSubalgebra ξ ρ R) ⊆ nonUnitsIn S := by
  have h1 : residueSubalgebra ξ ρ R ≤ S := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, h'⟩ := mem_comap.1 (hd.1 hx)
    exact h'
  refine ⟨h1, fun y ⟨hy, hnu⟩ => ⟨h1 hy, ?_⟩⟩
  obtain ⟨x, hx, rfl⟩ := hy
  rintro ⟨-, hx0, hxi⟩
  obtain ⟨hi, hρi⟩ := exists_inv_mem_and_map_inv_of_ne_zero hker hx0
  by_cases hR : IsUnitIn R (x : L)
  · have hinvR : (ρ x)⁻¹ ∈ residueSubalgebra ξ ρ R := by
      rw [← hρi]
      exact ⟨⟨(x : L)⁻¹, hi⟩, hR.2.2, rfl⟩
    exact hnu ⟨⟨x, hx, rfl⟩, hx0, hinvR⟩
  · have hQ : (x : L) ∈ nonUnitsIn (preimageSubalgebra ρ S) := hd.2 ⟨hx, hR⟩
    have hinvQ : (x : L)⁻¹ ∈ preimageSubalgebra ρ S := mem_comap.2 ⟨hi, by rw [hρi]; exact hxi⟩
    refine hQ.2 ⟨hQ.1, fun h0 => hx0 ?_, hinvQ⟩
    have hx00 : x = 0 := Subtype.ext h0
    rw [hx00, map_zero]

theorem eq_residueSubalgebra_of_isNormal (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {A : Subalgebra Λ L}
    {S : Subalgebra Λ M} (hS : S ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A))) {R : Subalgebra Λ L} (hAR : A ≤ R)
    (hd : Dominates (preimageSubalgebra ρ S) R) (hn : IsNormal (residueSubalgebra ξ ρ R)) : S = residueSubalgebra ξ ρ R := by
  obtain ⟨h1, h2⟩ := residueSubalgebra_le_and_nonUnitsIn_subset hker hd
  refine le_antisymm (fun x hx => ?_) h1
  obtain ⟨a, ha, b, hb', hbU, rfl⟩ := ((hb.spec_iff).1 hS).2.2 x hx
  have hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (imagePoint ξ ρ A) ≤ residueSubalgebra ξ ρ R := RadiusTorsor.normalization_le_of_le (imagePoint_mono hAR) hn
  have hbUR : IsUnitIn (residueSubalgebra ξ ρ R) b := by
    by_contra h
    exact (h2 ⟨hN hb', h⟩).2 hbU
  rw [div_eq_mul_inv]
  exact Subalgebra.mul_mem _ (hN ha) hbUR.2.2

theorem residueSubalgebra_mem_normalizedClosure (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms Λ) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {W : PointSpace Λ L}
    (hWv : IsNormalVariety W) {R : Subalgebra Λ L} (hRW : R ∈ W) (hRξ : R ≤ ξ) (hl : IsLocalSubalgebra (residueSubalgebra ξ ρ R))
    (hn : IsNormal (residueSubalgebra ξ ρ R)) : residueSubalgebra ξ ρ R ∈ normalizedClosure W ξ ρ := by
  obtain ⟨A, hA, hRA, hAW⟩ := hv.pt hWv hRW
  have hAR : A ≤ R := RadiusTorsor.le_of_mem_spec hRA
  have hAξ : A ≤ ξ := hAR.trans hRξ
  refine ⟨A, hA, hAW, hAξ, (hb.spec_iff).2 ⟨hl, RadiusTorsor.normalization_le_of_le (imagePoint_mono hAR) hn, ?_⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨a, ha, b, hb', hbU, hyab⟩ := ((hb.spec_iff).1 hRA).2.2 (y : L) hy
  have hbξ : b ∈ ξ := hAξ hb'
  have haξ : a ∈ ξ := hAξ ha
  have hUξ : IsUnitIn ξ b := ⟨hbξ, hbU.2.1, hRξ hbU.2.2⟩
  have hρb : ρ ⟨b, hbξ⟩ ≠ 0 := fun h => (hker _).1 h hUξ
  obtain ⟨hi, hρi⟩ := exists_inv_mem_and_map_inv_of_ne_zero hker hρb
  refine ⟨ρ ⟨a, haξ⟩, RadiusTorsor.le_normalization _ (apply_mem_imagePoint hAξ ha), ρ ⟨b, hbξ⟩,
    RadiusTorsor.le_normalization _ (apply_mem_imagePoint hAξ hb'), ⟨⟨⟨b, hbξ⟩, hAR hb', rfl⟩, hρb, ?_⟩, ?_⟩
  · rw [← hρi]
    exact ⟨⟨_, hi⟩, hbU.2.2, rfl⟩
  · refine eq_div_of_mul_eq hρb ?_
    have e : (y * ⟨b, hbξ⟩ : ξ) = ⟨a, haξ⟩ :=
      Subtype.ext (by show (y : L) * b = a; rw [hyab, div_mul_cancel₀ _ hbU.2.1])
    exact (map_mul ρ y ⟨b, hbξ⟩).symm.trans (congrArg ρ e)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
