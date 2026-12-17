import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.AffineBlowupChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

theorem fromSpec_appLE_top {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U)
    (e : (⊤ : (Spec Γ(S, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ e = (Scheme.ΓSpecIso Γ(S, U)).inv := by
  rw [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  have hid : ((eqToHom hU.fromSpec_preimage_self).op ≫ (homOfLE e).op) =
      𝟙 (Opposite.op (⊤ : (Spec Γ(S, U)).Opens)) := by
    apply Quiver.Hom.unop_inj
    exact Subsingleton.elim _ _
  rw [hid, CategoryTheory.Functor.map_id, Category.comp_id]

theorem comap_fromSpec_eq_specIdealSheaf {S : Scheme.{u}} (K : S.IdealSheafData) {U : S.Opens} (hU : IsAffineOpen U) :
    K.comap hU.fromSpec = Desingularization.Blowup.specIdealSheaf (K.ideal ⟨U, hU⟩) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  have e : (⊤ : (Spec Γ(S, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by
    rw [hU.fromSpec_preimage_self]
  rw [Desingularization.Blowup.specIdealSheaf_ideal_top,
    Scheme.IdealSheafData.comap_ideal_eq_map_appLE K hU.fromSpec ⟨U, hU⟩ ⟨⊤, isAffineOpen_top _⟩ e,
    fromSpec_appLE_top]
  rfl

theorem exists_isOpenImmersion_affineBlowup {S B : Scheme.{u}} {b : B ⟶ S} {K : S.IdealSheafData} (hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf b K)
    {U : S.Opens} (hU : IsAffineOpen U) :
    ∃ ιY : Desingularization.Blowup.affineBlowup (K.ideal ⟨U, hU⟩) ⟶ B, IsOpenImmersion ιY ∧ Set.range ιY.base = (b ⁻¹ᵁ U : Set B) ∧
      ιY ≫ b = Desingularization.Blowup.AffineBlowup.toSpec (K.ideal ⟨U, hU⟩) ≫ hU.fromSpec := by
  have hbU := hb.pullback_snd_of_isOpenImmersion hU.fromSpec
  rw [comap_fromSpec_eq_specIdealSheaf] at hbU
  obtain ⟨e, he⟩ := Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_iso (Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec (K.ideal ⟨U, hU⟩)) hbU
  refine ⟨e.hom ≫ pullback.fst b hU.fromSpec, inferInstance, ?_, ?_⟩
  · have h1 := Scheme.Hom.opensRange_comp_of_isIso e.hom (pullback.fst b hU.fromSpec)
    rw [Scheme.Hom.opensRange_pullbackFst, hU.opensRange_fromSpec] at h1
    exact congrArg (fun W : B.Opens => (W : Set B)) h1
  · rw [Category.assoc, pullback.condition, ← Category.assoc, he]

theorem appLE_eq_sectionsRingHom_of_eq_comp {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U) {I : Ideal Γ(S, U)}
    (h : Desingularization.Blowup.affineBlowup I ⟶ S) (hh : h = Desingularization.Blowup.AffineBlowup.toSpec I ≫ hU.fromSpec) (V : (Desingularization.Blowup.affineBlowup I).Opens)
    (e' : V ≤ h ⁻¹ᵁ U) (r : Γ(S, U)) :
    h.appLE U V e' r = Desingularization.Blowup.sectionsRingHom (Desingularization.Blowup.AffineBlowup.toSpec I) V r := by
  subst hh
  have e1 : (⊤ : (Spec Γ(S, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by
    rw [hU.fromSpec_preimage_self]
  have hc := Scheme.Hom.appLE_comp_appLE (Desingularization.Blowup.AffineBlowup.toSpec I) hU.fromSpec U ⊤ V e1
    (le_top.trans (Scheme.Hom.preimage_top _).ge)
  rw [fromSpec_appLE_top] at hc
  rw [Desingularization.Blowup.sectionsRingHom_apply]
  have h2 := congrArg (fun φ => φ.hom r) hc
  simp only [CommRingCat.comp_apply] at h2
  exact h2.symm

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts
