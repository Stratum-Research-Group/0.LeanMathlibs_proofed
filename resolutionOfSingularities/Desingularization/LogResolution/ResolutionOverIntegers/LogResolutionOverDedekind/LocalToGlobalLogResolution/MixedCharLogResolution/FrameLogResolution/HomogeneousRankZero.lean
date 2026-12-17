import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousChartOfNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_piece_zero_of_rank_zero (G : TorusGrading k K 0) (x : K) : x ∈ G.pc 0 := by
  have hsup : (⨆ l : Fin 0 → ℤ, G.pc l) = G.pc 0 := by
    apply le_antisymm
    · exact iSup_le fun l => by rw [Subsingleton.elim l 0]
    · exact le_iSup (fun l : Fin 0 → ℤ => G.pc l) 0
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  rw [hsup] at ha hb
  have hbi : b⁻¹ ∈ G.pc (-0) := G.inv 0 b hb
  have hprod := G.mul 0 (-0) a b⁻¹ ha hbi
  rw [div_eq_mul_inv]
  simpa using hprod

end

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]

theorem isLocalSubalgebra_imagePoint {O : Subalgebra k K} (ρ : O →ₐ[k] KH) {R : Subalgebra k K} (hRO : R ≤ O) (hR : IsLocalSubalgebra R) :
    IsLocalSubalgebra (imagePoint O ρ R) := by
  have key : ∀ x : O, IsUnitIn R (x : K) → IsUnitIn (imagePoint O ρ R) (ρ x) := by
    intro x hx
    obtain ⟨hxR, hx0, hxi⟩ := hx
    have hxiO : (x : K)⁻¹ ∈ O := hRO hxi
    have hmul : ρ x * ρ ⟨_, hxiO⟩ = 1 := by
      rw [← map_mul, ← map_one ρ]; congr 1; apply Subtype.ext; simp [hx0]
    refine ⟨⟨x, hxR, rfl⟩, fun h0 => ?_, ?_⟩
    · rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    · rw [inv_eq_of_mul_eq_one_right hmul]; exact ⟨⟨_, hxiO⟩, hxi, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases hR (x : K) hx with h | h
  · exact Or.inl (key x h)
  · right
    have e : ((1 - x : O) : K) = 1 - (x : K) := by simp
    have h2 := key (1 - x) (by rw [e]; exact h)
    rwa [map_sub, map_one] at h2

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback
