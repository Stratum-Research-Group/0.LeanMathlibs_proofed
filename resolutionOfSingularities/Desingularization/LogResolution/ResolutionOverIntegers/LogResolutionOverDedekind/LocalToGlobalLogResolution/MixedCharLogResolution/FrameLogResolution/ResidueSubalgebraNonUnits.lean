import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TraceBoundarySnc
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

section
variable {Λ : Type u} [CommRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]
  {ξ : Subalgebra Λ L} {ρ : ξ →ₐ[Λ] M}

theorem apply_mem_nonUnitsIn_residueSubalgebra (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {R : Subalgebra Λ L} (hRξ : R ≤ ξ) (hRl : IsLocalSubalgebra R)
    {r : L} (hr : r ∈ nonUnitsIn R) : ρ ⟨r, hRξ hr.1⟩ ∈ nonUnitsIn (residueSubalgebra ξ ρ R) := by
  have hQ := (dominates_preimageSubalgebra_residueSubalgebra hker hRξ hRl).2 hr
  refine ⟨⟨⟨r, hRξ hr.1⟩, hr.1, rfl⟩, fun hU => ?_⟩
  have hρ0 := hU.2.1
  have hr0 : r ≠ 0 := fun h0 => hρ0 (by
    have : (⟨r, hRξ hr.1⟩ : ξ) = 0 := Subtype.ext h0
    rw [this, map_zero])
  obtain ⟨hi, hρi⟩ := exists_inv_mem_and_map_inv_of_ne_zero hker hρ0
  have hinv : r⁻¹ ∈ preimageSubalgebra ρ (residueSubalgebra ξ ρ R) := mem_comap.2 ⟨hi, by rw [hρi]; exact hU.2.2⟩
  exact hQ.2 ⟨hQ.1, hr0, hinv⟩

theorem nonUnitsIn_residueSubalgebra_eq_spanIn (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {R : Subalgebra Λ L} (hRξ : R ≤ ξ)
    (hRl : IsLocalSubalgebra R) (hSl : IsLocalSubalgebra (residueSubalgebra ξ ρ R)) [IsLocalRing R] {ι : Type*} (g : ι → R)
    (hg : Ideal.span (Set.range g) = maximalIdeal R) :
    nonUnitsIn (residueSubalgebra ξ ρ R) = spanIn (residueSubalgebra ξ ρ R) (Set.range fun k => ρ ⟨(g k : L), hRξ (g k).2⟩) := by
  apply le_antisymm
  · rintro z ⟨hz, hnu⟩
    obtain ⟨⟨r, hrξ⟩, hr, rfl⟩ := hz
    have hrm : (⟨r, hr⟩ : R) ∈ maximalIdeal R := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hU := (hb.isU_iff (⟨r, hr⟩ : R)).2 hu
      apply hnu
      have hρ0 : ρ ⟨r, hrξ⟩ ≠ 0 := fun h0 => (hker _).1 h0 ⟨hrξ, hU.2.1, hRξ hU.2.2⟩
      obtain ⟨hi, hρi⟩ := exists_inv_mem_and_map_inv_of_ne_zero hker hρ0
      refine ⟨⟨⟨r, hrξ⟩, hr, rfl⟩, hρ0, ?_⟩
      have : (ρ ⟨r, hrξ⟩)⁻¹ ∈ residueSubalgebra ξ ρ R := by rw [← hρi]; exact ⟨⟨r⁻¹, hi⟩, hU.2.2, rfl⟩
      exact this
    rw [← hg] at hrm
    refine Submodule.span_induction (p := fun (a : R) _ => ρ ⟨(a : L), hRξ a.2⟩ ∈
      spanIn (residueSubalgebra ξ ρ R) (Set.range fun k => ρ ⟨(g k : L), hRξ (g k).2⟩)) ?_ ?_ ?_ ?_ hrm
    · rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨k, rfl⟩
    · have : (⟨((0 : R) : L), hRξ (0 : R).2⟩ : ξ) = 0 := Subtype.ext rfl
      show ρ _ ∈ _
      rw [this, map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb'
      have : (⟨((a + b : R) : L), hRξ (a + b).2⟩ : ξ) = ⟨(a : L), hRξ a.2⟩ + ⟨(b : L), hRξ b.2⟩ := Subtype.ext rfl
      show ρ _ ∈ _
      rw [this, map_add]; exact Submodule.add_mem _ ha hb'
    · intro c a _ ha
      have : (⟨((c • a : R) : L), hRξ (c • a).2⟩ : ξ) = ⟨(c : L), hRξ c.2⟩ * ⟨(a : L), hRξ a.2⟩ := Subtype.ext rfl
      show ρ _ ∈ _
      rw [this, map_mul]
      exact Submodule.smul_mem _ (⟨ρ ⟨(c : L), hRξ c.2⟩, ⟨⟨c, hRξ c.2⟩, c.2, rfl⟩⟩ : residueSubalgebra ξ ρ R) ha
  · intro z hz
    rw [← hb.nonU_add hSl]
    refine Submodule.span_mono ?_ hz
    rintro _ ⟨k, rfl⟩
    have hk : (g k : L) ∈ nonUnitsIn R := by
      refine ⟨(g k).2, fun hU => ?_⟩
      have hgm : g k ∈ maximalIdeal R := by rw [← hg]; exact Ideal.subset_span ⟨k, rfl⟩
      exact (mem_maximalIdeal _).1 hgm ((hb.isU_iff (g k)).1 hU)
    exact apply_mem_nonUnitsIn_residueSubalgebra hker hRξ hRl hk

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
