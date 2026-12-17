import Desingularization.FunctorialResolution.BlowupTowerSchemes.FractionFieldAffineCover.FractionFieldAffineCover
import Desingularization.FunctorialResolution.IntegralClosurePowers.AffineBlowupEmbedding
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplementExtra
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution.BlowupTowerSchemes

noncomputable def quotientImmersion {S : Scheme.{u}} (U : S.affineOpens) (J : Ideal Γ(S, U)) :
    Spec (CommRingCat.of (Γ(S, U) ⧸ J)) ⟶ S :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ U.2.fromSpec

theorem quotientImmersion_preimage {S : Scheme.{u}} (U : S.affineOpens) (J : Ideal Γ(S, U)) :
    quotientImmersion U J ⁻¹ᵁ (U : S.Opens) = ⊤ := by
  simp [quotientImmersion, Scheme.Hom.comp_preimage, U.2.fromSpec_preimage_self]

private lemma appLE_spec_map_comp_fromSpec {S : Scheme.{u}} {V : S.Opens} (hV : IsAffineOpen V)
    {R : CommRingCat.{u}} (φ : Γ(S, V) ⟶ R)
    (e : (⊤ : (Spec R).Opens) ≤ (Spec.map φ ≫ hV.fromSpec) ⁻¹ᵁ V) (y : Γ(S, V)) :
    (Spec.map φ ≫ hV.fromSpec).appLE V ⊤ e y = (Scheme.ΓSpecIso R).inv (φ y) := by
  have h1 : (⊤ : (Spec Γ(S, V)).Opens) ≤ hV.fromSpec ⁻¹ᵁ V := hV.fromSpec_preimage_self.ge
  have k1 : hV.fromSpec.appLE V ⊤ h1 = (Scheme.ΓSpecIso Γ(S, V)).inv := by
    rw [Scheme.Hom.appLE, hV.fromSpec_app_self, Category.assoc, ← Functor.map_comp,
      show (eqToHom hV.fromSpec_preimage_self).op ≫ (homOfLE h1).op = 𝟙 _ from
        Quiver.Hom.unop_inj (Subsingleton.elim _ _), CategoryTheory.Functor.map_id,
      Category.comp_id]
  have k2 : (Spec.map φ).appLE ⊤ ⊤ le_rfl = (Spec.map φ).appTop := Scheme.Hom.appLE_eq_app _
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map φ) hV.fromSpec V ⊤ ⊤ h1 le_rfl, k1, k2,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]

theorem quotientImmersion_appLE {S : Scheme.{u}} (U : S.affineOpens) (J : Ideal Γ(S, U))
    (e : (⊤ : (Spec (CommRingCat.of (Γ(S, U) ⧸ J))).Opens) ≤ quotientImmersion U J ⁻¹ᵁ (U : S.Opens)) (y : Γ(S, U)) :
    (quotientImmersion U J).appLE U ⊤ e y = (Scheme.ΓSpecIso (CommRingCat.of (Γ(S, U) ⧸ J))).inv (Ideal.Quotient.mk J y) := by
  exact appLE_spec_map_comp_fromSpec U.2 _ e y

theorem quotientImmersion_app_eq_zero_iff {S : Scheme.{u}} (U : S.affineOpens) (J : Ideal Γ(S, U)) (y : Γ(S, U)) :
    (quotientImmersion U J).app U y = 0 ↔ y ∈ J := by
  have h := quotientImmersion_preimage U J
  have e : (⊤ : (Spec (CommRingCat.of (Γ(S, U) ⧸ J))).Opens) ≤
      quotientImmersion U J ⁻¹ᵁ (U : S.Opens) := h.ge
  have key : (quotientImmersion U J).app U y = 0 ↔ (quotientImmersion U J).appLE U ⊤ e y = 0 := by
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
    constructor
    · intro h0
      rw [h0, map_zero]
    · intro h0
      have h1 := congrArg ((Spec (CommRingCat.of (Γ(S, U) ⧸ J))).presheaf.map (homOfLE h.le).op) h0
      rwa [← CommRingCat.comp_apply, ← Functor.map_comp,
        show (homOfLE e).op ≫ (homOfLE h.le).op = 𝟙 _ from
          Quiver.Hom.unop_inj (Subsingleton.elim _ _), CategoryTheory.Functor.map_id,
        CommRingCat.id_apply, map_zero] at h1
  rw [key, quotientImmersion_appLE,
    map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).1,
    Ideal.Quotient.eq_zero_iff_mem]

theorem exists_idealSheaf_of_compatible {S : Scheme.{u}} [QuasiSeparatedSpace S] {ι : Type u} [Finite ι] (U : ι → S.affineOpens)
    (hU : ⨆ i, (U i : S.Opens) = ⊤) (J : ∀ i, Ideal Γ(S, U i))
    (hc : ∀ i j (f : Γ(S, U i)) (g : Γ(S, U j)), S.basicOpen f = S.basicOpen g →
      ∀ hle : S.basicOpen f ≤ (U j : S.Opens),
        (J i).map (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom =
          (J j).map (S.presheaf.map (homOfLE hle).op).hom) :
    ∃ I : S.IdealSheafData, ∀ i, I.ideal (U i) = J i := by
  refine ⟨⨅ k, (quotientImmersion (U k) (J k)).ker, fun i => ?_⟩
  rw [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  simp only [Scheme.Hom.ker_apply]
  apply le_antisymm
  · refine (iInf_le _ i).trans fun y hy => ?_
    exact (quotientImmersion_app_eq_zero_iff (U i) (J i) y).mp hy
  · refine le_iInf fun k y hy => ?_
    rw [RingHom.mem_ker]
    refine (Spec (CommRingCat.of (Γ(S, U k) ⧸ J k))).IsSheaf.section_ext fun x hx => ?_
    have hxk : x ∈ quotientImmersion (U k) (J k) ⁻¹ᵁ (U k : S.Opens) := by
      rw [quotientImmersion_preimage]
      trivial
    obtain ⟨f, g, hfg, hs⟩ := exists_basicOpen_le_affine_inter (U i).2 (U k).2 _ ⟨hx, hxk⟩
    have hle : S.basicOpen f ≤ (U k : S.Opens) := hfg ▸ S.basicOpen_le g
    have hW : quotientImmersion (U k) (J k) ⁻¹ᵁ S.basicOpen f ≤
        quotientImmersion (U k) (J k) ⁻¹ᵁ (U i : S.Opens) :=
      (quotientImmersion (U k) (J k)).preimage_mono (S.basicOpen_le f)
    refine ⟨_, hW, hs, ?_⟩
    rw [map_zero, ← CommRingCat.comp_apply, ← Scheme.Hom.appLE,
      ← Scheme.Hom.map_appLE (quotientImmersion (U k) (J k)) le_rfl
        (homOfLE (S.basicOpen_le f)).op, CommRingCat.comp_apply]
    have hy' : S.presheaf.map (homOfLE (S.basicOpen_le f)).op y ∈
        (J k).map (S.presheaf.map (homOfLE hle).op).hom := by
      rw [← hc i k f g hfg hle]
      exact Ideal.mem_map_of_mem _ hy
    refine (Ideal.map_le_iff_le_comap.mpr ?_ : _ ≤ RingHom.ker _) hy'
    intro z hz
    rw [Ideal.mem_comap, RingHom.mem_ker, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
      Scheme.Hom.appLE, CommRingCat.comp_apply,
      (quotientImmersion_app_eq_zero_iff (U k) (J k) z).mpr hz, map_zero]

end Desingularization.FunctorialResolution.BlowupTowerSchemes
