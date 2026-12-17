import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.NormalizationIsoNearRegularPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ConductorBlowupOfNormalization

variable {Y : Scheme.{u}}

theorem stalkSpecializes_injective_of_isDomain (U : Y.affineOpens) {z y : Y} (hy : y ∈ U.1) (h : z ⤳ y)
    [IsDomain (Y.presheaf.stalk y)] : Function.Injective (Y.presheaf.stalkSpecializes h).hom := by
  have hz : z ∈ U.1 := h.mem_open U.1.isOpen hy
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨y, hy⟩ : U.1)
  have hlocY := U.2.isLocalization_stalk ⟨y, hy⟩
  have hPz : ∀ g : Γ(Y, U.1), g ∈ (U.2.primeIdealOf ⟨z, hz⟩).asIdeal →
      g ∈ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal := by
    intro g hg
    by_contra hgy
    have h1 := (mem_basicOpen_iff_not_mem_primeIdealOf U y hy g).2 hgy
    exact (mem_basicOpen_iff_not_mem_primeIdealOf U z hz g).1 (h.mem_open (Y.basicOpen g).isOpen h1) hg
  rw [injective_iff_map_eq_zero]
  intro α hα
  obtain ⟨⟨g, ⟨s, hs⟩⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl α
  dsimp only at hα ⊢
  have h1 : Y.presheaf.stalkSpecializes h (Y.presheaf.germ U.1 y hy g) = 0 := by
    have e : Y.presheaf.germ U.1 y hy g =
        IsLocalization.mk' (Y.presheaf.stalk y) g (⟨s, hs⟩ : (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl) *
          algebraMap Γ(Y, U.1) (Y.presheaf.stalk y) s := (IsLocalization.mk'_spec _ _ _).symm
    rw [e, map_mul, hα, zero_mul]
  have h2 : Y.presheaf.germ U.1 z hz g = 0 := by
    have := congrArg (fun f => f.hom g) (TopCat.Presheaf.germ_stalkSpecializes Y.presheaf hy h)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    rw [← this]
    exact h1
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨z, hz⟩ : U.1)
  have hlocZ := U.2.isLocalization_stalk ⟨z, hz⟩
  obtain ⟨⟨s2, hs2⟩, hs2g⟩ := (IsLocalization.map_eq_zero_iff
    (U.2.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl (Y.presheaf.stalk z) g).1 h2
  have h3 : algebraMap Γ(Y, U.1) (Y.presheaf.stalk y) s2 *
      algebraMap Γ(Y, U.1) (Y.presheaf.stalk y) g = 0 := by
    rw [← map_mul, hs2g, map_zero]
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exfalso
    obtain ⟨⟨s3, hs3⟩, hs3e⟩ := (IsLocalization.map_eq_zero_iff
      (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl (Y.presheaf.stalk y) s2).1 h4
    have h5 : s3 * s2 ∈ (U.2.primeIdealOf ⟨z, hz⟩).asIdeal := by
      rw [hs3e]; exact Ideal.zero_mem _
    rcases Ideal.IsPrime.mem_or_mem inferInstance h5 with h6 | h6
    · exact hs3 (hPz _ h6)
    · exact hs2 h6
  · rw [IsLocalization.mk'_eq_zero_iff]
    exact (IsLocalization.map_eq_zero_iff _ _ g).1 h4

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ConductorBlowupOfNormalization
