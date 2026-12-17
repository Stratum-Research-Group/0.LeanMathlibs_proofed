import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralOverIdeal
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

set_option backward.isDefEq.respectTransparency.types false in
private lemma isIso_stalkMap_of_mem_preimage {W B : Scheme.{u}} (ν : W ⟶ B) (U : B.Opens)
    (hiso : IsIso (ν ∣_ U)) (y : W) (hy : y ∈ ν ⁻¹ᵁ U) : IsIso (ν.stalkMap y) := by
  have : IsOpenImmersion ((ν ⁻¹ᵁ U).ι ≫ ν) := by
    rw [← morphismRestrict_ι]; infer_instance
  have key : ∀ x : (ν ⁻¹ᵁ U).toScheme, IsIso (((ν ⁻¹ᵁ U).ι ≫ ν).stalkMap x) :=
    fun x => inferInstance
  have keyι : ∀ x : (ν ⁻¹ᵁ U).toScheme, IsIso ((ν ⁻¹ᵁ U).ι.stalkMap x) :=
    fun x => inferInstance
  let x : (ν ⁻¹ᵁ U).toScheme := ⟨y, hy⟩
  have h2 : IsIso (ν.stalkMap ((ν ⁻¹ᵁ U).ι x) ≫ (ν ⁻¹ᵁ U).ι.stalkMap x) := by
    rw [← Scheme.Hom.stalkMap_comp]; exact key x
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (keyι x) h2

private lemma germ_mem_nonZeroDivisors_of_isAffineOpen {B : Scheme.{u}} {V : B.Opens}
    (hV : IsAffineOpen V) (x : B) (hx : x ∈ V) {f : Γ(B, V)} (hf : f ∈ nonZeroDivisors Γ(B, V)) :
    B.presheaf.germ V x hx f ∈ nonZeroDivisors (B.presheaf.stalk x) := by
  let := B.presheaf.algebra_section_stalk ⟨x, hx⟩
  have := hV.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.nonZeroDivisors_le_comap (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _ hf

theorem app_mem_nonZeroDivisors_of_birational {W B : Scheme.{u}} (ν : W ⟶ B) [IsReduced W] (U : B.Opens)
    (hiso : IsIso (ν ∣_ U)) (hdense : Dense ((ν ⁻¹ᵁ U : W.Opens) : Set W)) {V : B.Opens}
    (hV : IsAffineOpen V) (f : Γ(B, V)) (hf : f ∈ nonZeroDivisors Γ(B, V)) :
    ν.app V f ∈ nonZeroDivisors Γ(W, ν ⁻¹ᵁ V) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro g hg
  apply eq_zero_of_basicOpen_eq_bot
  by_contra hne
  have hne' : (W.basicOpen g : Set W).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    exact hne (SetLike.coe_injective h)
  obtain ⟨y, hyg, hyU⟩ := hdense.inter_open_nonempty _ (W.basicOpen g).isOpen hne'
  have hyV : y ∈ ν ⁻¹ᵁ V := W.basicOpen_le g hyg
  have hI := isIso_stalkMap_of_mem_preimage ν U hiso y hyU
  have hunit : IsUnit (W.presheaf.germ (ν ⁻¹ᵁ V) y hyV g) := (W.mem_basicOpen g y hyV).mp hyg
  have hmul : W.presheaf.germ (ν ⁻¹ᵁ V) y hyV g *
      W.presheaf.germ (ν ⁻¹ᵁ V) y hyV (ν.app V f) = 0 := by
    rw [← map_mul, hg, map_zero]
  have hyV' : ν y ∈ V := hyV
  have hmul' : W.presheaf.germ (ν ⁻¹ᵁ V) y hyV g *
      ν.stalkMap y (B.presheaf.germ V (ν y) hyV' f) = 0 := by
    rw [show ν.stalkMap y (B.presheaf.germ V (ν y) hyV' f) =
      W.presheaf.germ (ν ⁻¹ᵁ V) y hyV (ν.app V f) from
      Scheme.Hom.germ_stalkMap_apply ν V y hyV' f]
    exact hmul
  have hnzd := germ_mem_nonZeroDivisors_of_isAffineOpen hV (ν y) hyV' hf
  let e := (asIso (ν.stalkMap y)).commRingCatIsoToRingEquiv
  have he : ∀ a, e a = ν.stalkMap y a := fun _ => rfl
  have h0 : e.symm (W.presheaf.germ (ν ⁻¹ᵁ V) y hyV g) = 0 := by
    rw [mem_nonZeroDivisors_iff_right] at hnzd
    apply hnzd
    apply e.injective
    rw [map_mul, map_zero, he, he, ← he, e.apply_symm_apply]
    exact hmul'
  have hg0 : W.presheaf.germ (ν ⁻¹ᵁ V) y hyV g = 0 := by
    rw [← e.apply_symm_apply (W.presheaf.germ (ν ⁻¹ᵁ V) y hyV g), h0, map_zero]
  rw [hg0] at hunit
  exact not_isUnit_zero hunit

end Desingularization.FunctorialResolution.IntegralClosurePowers
