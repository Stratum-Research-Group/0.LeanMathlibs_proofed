import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.LocalPrincipality
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

set_option backward.isDefEq.respectTransparency false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_le_of_local {Y : Scheme.{u}} (O : Y.affineOpens) (A1 A2 : Ideal Γ(Y, O.1))
    (H : ∀ y ∈ O.1, ∃ r : Γ(Y, O.1), y ∈ Y.basicOpen r ∧
      A1.map (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom ≤
        A2.map (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom) : A1 ≤ A2 := by
  have : ∀ y : O.1, ∃ r : Γ(Y, O.1), y.1 ∈ Y.basicOpen r ∧
      A1.map (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom ≤
        A2.map (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom := fun y => H y.1 y.2
  choose r hr hle using this
  have hspan : Ideal.span (Set.range r) = ⊤ := by
    rw [← O.2.self_le_iSup_basicOpen_iff]
    exact fun x hxV ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨_, _, rfl⟩, hr ⟨x, hxV⟩⟩
  have inst := O.2.isLocalization_basicOpen
  refine Submodule.le_of_isLocalized_span _ hspan (fun i ↦ Γ(Y, Y.basicOpen i.1))
    (fun i ↦ Algebra.linearMap Γ(Y, O.1) Γ(Y, Y.basicOpen i.1)) ?_
  rintro ⟨_, j, rfl⟩
  simp only [← Submodule.restrictScalars_localized' Γ(Y, Y.basicOpen (r j)),
    Ideal.localized'_eq_map, RingHom.algebraMap_toAlgebra]
  exact fun x hx => hle j hx

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.ideal_eq_span_on_nonvanishingLocus : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealIsPrincipalOnNonvanishingLocus.{u} := by
  intro W I V s hs O hV hO
  apply le_antisymm
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_le_of_local
    intro y hy
    have hy' := hO hy
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus, TopologicalSpace.Opens.mem_iSup] at hy'
    obtain ⟨D, hDV, hDI, hyD⟩ := hy'
    obtain ⟨f, g, hfg, hyf⟩ := exists_basicOpen_le_affine_inter O.2 D.2 y ⟨hy, hyD⟩
    refine ⟨f, hyf, ?_⟩
    have hBD : W.basicOpen f ≤ D.1 := hfg ▸ W.basicOpen_le g
    let B : W.affineOpens := W.affineBasicOpen f
    have hBD' : B ≤ D := hBD
    rw [I.map_ideal_basicOpen O f, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_eq_span_map_of_ideal_eq_span I hBD' hDI, Ideal.map_span,
      Set.image_singleton]
    have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE (Y := W) hBD' hDV s
    have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE (Y := W) (W.basicOpen_le f) hV s
    apply le_of_eq
    erw [e1, e2]
    rfl
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hs O hV

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.LocalPrincipality
