import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.LocalWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.TwistCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.SubschemeRestriction
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.TorsionFreeness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.torsionFree_of_saturated {W : Scheme.{u}} (I : W.IdealSheafData) (τ : Γ(W, ⊤))
    (hsat : ∀ (V : W.affineOpens) (g : Γ(W, V.1)), W.presheaf.map (homOfLE le_top).op τ * g ∈ I.ideal V →
      g ∈ I.ideal V)
    (V : I.subscheme.Opens) (a : Γ(I.subscheme, V))
    (ha : I.subscheme.presheaf.map (homOfLE le_top).op (I.subschemeι.appTop τ) * a = 0) : a = 0 := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.section_eq_of_locally_eq V a 0 fun y hy => ?_
  obtain ⟨_, ⟨W0, hW0, rfl⟩, hyW0, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (I.subschemeι y)) isOpen_univ
  have hA : IsAffineOpen (I.subschemeι ⁻¹ᵁ W0) := hW0.preimage I.subschemeι
  obtain ⟨f, hfV, hyf⟩ := hA.exists_basicOpen_le (V := V) ⟨y, hy⟩ hyW0
  let A0 : W.affineOpens := ⟨W0, hW0⟩
  obtain ⟨g, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_surjective I A0 _ rfl f
  let W1 : W.affineOpens := W.affineBasicOpen g
  have hO : I.subscheme.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction I A0 _ rfl g) = I.subschemeι ⁻¹ᵁ W1.1 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_apply, Scheme.basicOpen_res, ← Scheme.preimage_basicOpen, inf_eq_right.mpr]
    · rfl
    · exact fun x hx => W.basicOpen_le g hx
  have hOV : I.subschemeι ⁻¹ᵁ W1.1 ≤ V := hO ▸ hfV
  refine ⟨I.subschemeι ⁻¹ᵁ W1.1, hOV, hO ▸ hyf, ?_⟩
  rw [map_zero]
  obtain ⟨b, hb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_surjective I W1 _ rfl (I.subscheme.presheaf.map (homOfLE hOV).op a)
  rw [← hb, ← RingHom.mem_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_ker]
  apply hsat
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_ker I W1 _ rfl, RingHom.mem_ker, map_mul, hb]
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction I W1 _ rfl (W.presheaf.map (homOfLE le_top).op τ) =
      I.subscheme.presheaf.map (homOfLE hOV).op
        (I.subscheme.presheaf.map (homOfLE le_top).op (I.subschemeι.appTop τ)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.presheaf_map_map]
    change (I.subschemeι.appLE W1.1 _ _) ((W.presheaf.map (homOfLE le_top).op) τ) = _
    rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
    rfl
  rw [e, ← map_mul, ha, map_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.TorsionFreeness
