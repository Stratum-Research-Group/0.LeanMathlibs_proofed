import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.SectionNonZeroDivisors
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.app_mem_nonZeroDivisors {W B : Scheme.{u}} (ν : W ⟶ B) [IsReduced W] (U : B.Opens)
    (hiso : IsIso (ν ∣_ U)) (hdense : Dense ((ν ⁻¹ᵁ U : W.Opens) : Set W)) {V : B.Opens}
    (hV : IsAffineOpen V) (f : Γ(B, V)) (hf : f ∈ nonZeroDivisors Γ(B, V)) :
    ν.app V f ∈ nonZeroDivisors Γ(W, ν ⁻¹ᵁ V) := by
  have key : ∀ g : Γ(W, ν ⁻¹ᵁ V), ν.app V f * g = 0 → g = 0 := by
    intro g hfg
    by_contra hg
    have hbot : W.basicOpen g ≠ ⊥ := (basicOpen_eq_bot_iff g).not.mpr hg
    have hne : ((W.basicOpen g : W.Opens) : Set W).Nonempty := by
      by_contra h
      exact hbot ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp h)
    obtain ⟨w, hwg, hwU⟩ := hdense.inter_open_nonempty _ (W.basicOpen g).isOpen hne
    have hwV : w ∈ ν ⁻¹ᵁ V := W.basicOpen_le g hwg
    have hwV' : ν w ∈ V := hwV
    have hunit : IsUnit (W.presheaf.germ (ν ⁻¹ᵁ V) w hwV g) :=
      (W.mem_basicOpen g w hwV).mp hwg
    have h0 : W.presheaf.germ (ν ⁻¹ᵁ V) w hwV (ν.app V f) = 0 := by
      have h1 := congrArg (W.presheaf.germ (ν ⁻¹ᵁ V) w hwV) hfg
      rw [map_mul, map_zero] at h1
      exact (hunit.mul_left_eq_zero).mp h1
    have hst : ν.stalkMap w (B.presheaf.germ V (ν w) hwV' f) = 0 := by
      rw [Scheme.Hom.germ_stalkMap_apply]
      exact h0
    have hiso1 : IsIso ((ν ∣_ U).stalkMap ⟨w, hwU⟩) :=
      ((isIso_iff_isIso_stalkMap _).mp hiso).2 _
    have hiso2 : IsIso (ν.stalkMap w) :=
      ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
        (morphismRestrictStalkMap ν U ⟨w, hwU⟩)).mp hiso1
    have hinj := (asIso (ν.stalkMap w)).commRingCatIsoToRingEquiv.injective
    have hgerm : B.presheaf.germ V (ν w) hwV' f = 0 := by
      apply hinj
      change ν.stalkMap w (B.presheaf.germ V (ν w) hwV' f) = ν.stalkMap w 0
      rw [hst, map_zero]
    let _ := TopCat.Presheaf.algebra_section_stalk B.presheaf (⟨ν w, hwV'⟩ : V)
    have hl : IsLocalization.AtPrime (B.presheaf.stalk (ν w))
        (hV.primeIdealOf ⟨ν w, hwV'⟩).asIdeal :=
      hV.isLocalization_stalk ⟨ν w, hwV'⟩
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff
      (hV.primeIdealOf ⟨ν w, hwV'⟩).asIdeal.primeCompl (B.presheaf.stalk (ν w)) f).mp hgerm
    have hs0 : (s : Γ(B, V)) = 0 :=
      (mem_nonZeroDivisors_iff.mp hf).1 _ ((mul_comm _ _).trans hs)
    exact s.2 (hs0 ▸ Ideal.zero_mem _)
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun z hz => key z ((mul_comm _ z).trans hz)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.SectionNonZeroDivisors
