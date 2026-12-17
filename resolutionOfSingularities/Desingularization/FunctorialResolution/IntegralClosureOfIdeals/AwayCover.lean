import Desingularization.FunctorialResolution.IntegralClosureOfIdeals.EssentiallySmoothStalks
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open AlgebraicGeometry CategoryTheory

namespace Desingularization.FunctorialResolution.IntegralClosureOfIdeals

theorem isEssentiallySmooth_specMap_appLE {O O' : CommRingCat.{u}} (φ : O ⟶ O') (hφ : IsEssentiallySmooth φ.hom)
    (e : (⊤ : (Spec O').Opens) ≤ Spec.map φ ⁻¹ᵁ (⊤ : (Spec O).Opens)) :
    IsEssentiallySmooth (Scheme.Hom.appLE (Spec.map φ) ⊤ ⊤ e).hom := by
  have key : Scheme.Hom.appLE (Spec.map φ) ⊤ ⊤ e =
      (Scheme.ΓSpecIso O).hom ≫ φ ≫ (Scheme.ΓSpecIso O').inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, ← Scheme.ΓSpecIso_naturality]
    congr 1
  rw [key]
  convert hφ.comp_equiv (Scheme.ΓSpecIso O).commRingCatIsoToRingEquiv
    (Scheme.ΓSpecIso O').symm.commRingCatIsoToRingEquiv using 1
  rfl

theorem ideal_eq_of_away_cover {A : Type u} [CommRing A] (I J : Ideal A) (F : Set A) (hF : Ideal.span F = ⊤)
    (H : ∀ f ∈ F, ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : IsLocalization.Away f B),
      Ideal.map (algebraMap A B) I = Ideal.map (algebraMap A B) J) : I = J := by
  have key : ∀ I J : Ideal A, (∀ f ∈ F, ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B)
      (_ : IsLocalization.Away f B), Ideal.map (algebraMap A B) I = Ideal.map (algebraMap A B) J) →
      I ≤ J := by
    intro I J H x hx
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem J F hF x ?_
    rintro ⟨f, hf⟩
    obtain ⟨B, _, _, _, hIJ⟩ := H f hf
    have hx' : algebraMap A B x ∈ Ideal.map (algebraMap A B) J := by
      rw [← hIJ]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, ha⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) B).1 hx'
    rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers f) B] at ha
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := ha
    refine ⟨k + m, ?_⟩
    have e : f ^ (k + m) * x = f ^ k * (a : A) := by
      rw [pow_add, mul_assoc, mul_comm (f ^ m) x]
      exact hk
    rw [smul_eq_mul, e]
    exact J.mul_mem_left _ a.2
  refine le_antisymm (key I J H) (key J I ?_)
  intro f hf
  obtain ⟨B, i1, i2, i3, h⟩ := H f hf
  exact ⟨B, i1, i2, i3, h.symm⟩

end Desingularization.FunctorialResolution.IntegralClosureOfIdeals
