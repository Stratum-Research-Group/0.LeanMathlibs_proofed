import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.ChartRingPowers
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.IdentityChartPullback
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.fromSpec_appLE_top_eq {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (e) :
    hU.fromSpec.appLE U ⊤ e = (Scheme.ΓSpecIso Γ(X, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  have : (eqToHom hU.fromSpec_preimage_self).op ≫ (homOfLE e).op = 𝟙 (Opposite.op ⊤) :=
    Subsingleton.elim _ _
  rw [this, CategoryTheory.Functor.map_id, Category.comp_id]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.comap_fromSpec_eq_specIdealSheaf {X : Scheme.{u}} (I : X.IdealSheafData) {U : X.Opens} (hU : IsAffineOpen U) :
    I.comap hU.fromSpec = _root_.Desingularization.Blowup.specIdealSheaf (I.ideal ⟨U, hU⟩) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I hU.fromSpec ⟨U, hU⟩ _ hU.fromSpec_preimage_self.ge,
    _root_.Desingularization.Blowup.specIdealSheaf_ideal_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.fromSpec_appLE_top_eq hU]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.id_appLE_bijective {X : Scheme.{u}} (V : X.Opens) (e) :
    Function.Bijective ((𝟙 X : X ⟶ X).appLE V V e).hom := by
  have h : (𝟙 X : X ⟶ X).appLE V V e = 𝟙 _ := by
    rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
    erw [Category.id_comp]
    have h2 : (homOfLE e).op = 𝟙 (Opposite.op V) := Subsingleton.elim _ _
    rw [h2]
    exact X.presheaf.map_id _
  rw [h]
  exact Function.bijective_id

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.chartPullback_id_bijective {R : Type u} [CommRing R] (IA : Ideal R) (a : ↥IA)
    (hV : _root_.Desingularization.Blowup.affineBlowupChart IA a ''ᵁ ⊤ ≤ (𝟙 (_root_.Desingularization.Blowup.affineBlowup IA)) ⁻¹ᵁ (_root_.Desingularization.Blowup.affineBlowupChart IA a ''ᵁ ⊤)) :
    Function.Bijective (_root_.Desingularization.Blowup.chartSectionsRingHom IA (𝟙 _) a _ hV) := by
  rw [_root_.Desingularization.Blowup.chartSectionsRingHom, CommRingCat.hom_comp]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.id_appLE_bijective _ hV).comp (_root_.Desingularization.Blowup.chartSectionsIso IA a).commRingCatIsoToRingEquiv.bijective

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.IdentityChartPullback
