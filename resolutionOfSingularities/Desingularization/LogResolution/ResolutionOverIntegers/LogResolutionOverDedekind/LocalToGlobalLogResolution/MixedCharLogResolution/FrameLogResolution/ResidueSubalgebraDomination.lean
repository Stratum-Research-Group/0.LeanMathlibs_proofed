import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryIdealNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

section
variable {Λ : Type u} [CommRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]
  {ξ : Subalgebra Λ L} {ρ : ξ →ₐ[Λ] M}

theorem dominates_preimageSubalgebra_residueSubalgebra (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {R' : Subalgebra Λ L} (hR'ξ : R' ≤ ξ)
    (hR'l : IsLocalSubalgebra R') : Dominates (preimageSubalgebra ρ (residueSubalgebra ξ ρ R')) R' := by
  have hle : R' ≤ preimageSubalgebra ρ (residueSubalgebra ξ ρ R') := fun x hx => mem_comap.2 ⟨hR'ξ hx, ⟨⟨x, hR'ξ hx⟩, hx, rfl⟩⟩
  refine ⟨hle, fun x ⟨hx, hnu⟩ => ⟨hle hx, fun hU => hnu ?_⟩⟩
  obtain ⟨hi, hρi⟩ := mem_comap.1 hU.2.2
  obtain ⟨z, hz, hzρ⟩ := hρi
  have hx0 : x ≠ 0 := hU.2.1
  have hw : (x * (z : L) - 1) ∈ R' :=
    Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hx hz) (Subalgebra.one_mem _)
  have hwξ : (x * (z : L) - 1) ∈ ξ := hR'ξ hw
  have hρw : ρ ⟨x * (z : L) - 1, hwξ⟩ = 0 := by
    have e1 : (⟨x * (z : L) - 1, hwξ⟩ : ξ) = ⟨x, hR'ξ hx⟩ * z - 1 := Subtype.ext rfl
    have e2 : (⟨x, hR'ξ hx⟩ : ξ) * ⟨x⁻¹, hi⟩ = 1 :=
      Subtype.ext (by show x * x⁻¹ = 1; exact mul_inv_cancel₀ hx0)
    rw [e1, map_sub, map_mul, map_one]
    have hz' : ρ z = ρ ⟨x⁻¹, hi⟩ := hzρ
    rw [hz', ← map_mul, e2, map_one, sub_self]
  have hwnu : ¬ IsUnitIn R' (x * (z : L) - 1) := fun h => (hker _).1 hρw ⟨hwξ, h.2.1, hR'ξ h.2.2⟩
  have hxz : IsUnitIn R' (x * (z : L)) := by
    rcases hR'l (-(x * (z : L) - 1)) (Subalgebra.neg_mem _ hw) with h | h
    · exact absurd ⟨hw, fun h0 => h.2.1 (by rw [h0, neg_zero]), by
        have := Subalgebra.neg_mem _ h.2.2; rwa [inv_neg, neg_neg] at this⟩ hwnu
    · have e : (1 : L) - -(x * (z : L) - 1) = x * z := by ring
      rwa [e] at h
  refine ⟨hx, hx0, ?_⟩
  have : x⁻¹ = (z : L) * (x * (z : L))⁻¹ := by
    have hz0 : (z : L) ≠ 0 := fun h0 => hxz.2.1 (by rw [h0, mul_zero])
    field_simp
  rw [this]
  exact Subalgebra.mul_mem _ hz hxz.2.2

theorem le_of_residueSubalgebra_le (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms Λ) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {X : PointSpace Λ L}
    (hX : IsNormalVariety X) {R R' : Subalgebra Λ L} (hRX : R ∈ X) (hR'X : R' ∈ X) (hRξ : R ≤ ξ) (hR'ξ : R' ≤ ξ)
    (hl' : IsLocalSubalgebra (residueSubalgebra ξ ρ R')) (hR'l : IsLocalSubalgebra R') (hle : residueSubalgebra ξ ρ R ≤ residueSubalgebra ξ ρ R') : R ≤ R' := by
  have hVl := isLocalRing_comap hker hl'
  have hRV : R ≤ preimageSubalgebra ρ (residueSubalgebra ξ ρ R') :=
    fun x hx => mem_comap.2 ⟨hRξ hx, hle ⟨⟨x, hRξ hx⟩, hx, rfl⟩⟩
  obtain ⟨R₁, ⟨hR₁s, hd₁⟩, -⟩ := hb.centre hVl hRV
  obtain ⟨hR₁X, hRR₁⟩ := (hv.gen hX hRX).1 hR₁s
  have e := hv.dom_eq hX hR₁X hR'X hVl hd₁ (dominates_preimageSubalgebra_residueSubalgebra hker hR'ξ hR'l)
  rw [← e]
  exact hRR₁

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
