import Desingularization.FunctorialResolution.LocalBlowupTower.SpecStalkPullback
import Desingularization.FunctorialResolution.TowerAppend.DenseExtensionality
import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralClosureIdeal
import Desingularization.FunctorialResolution.AffineChartStalk
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Functorial Desingularization.SingleBlowup.BlowupResolutions

universe u

namespace Desingularization.FunctorialResolution.LocalBlowupTower

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients

theorem isNormalizedBlowup_comp_iso {S S' W : Scheme.{u}} {π : W ⟶ S} {I : S.IdealSheafData} (h : IsNormalizedBlowup π I) (e : S ≅ S') :
    IsNormalizedBlowup (π ≫ e.hom) (I.comap e.inv) := by
  obtain ⟨B, b, ν, ⟨hb1, hb2⟩, hνb, hfin, hnorm, U, hU, hiso, hdense⟩ := h
  refine ⟨B, b ≫ e.hom, ν, ⟨?_, ?_⟩, by rw [← Category.assoc, hνb], hfin, hnorm, U, hU, hiso, hdense⟩
  · rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, e.hom_inv_id, Category.comp_id]
    exact hb1
  · intro V g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨k, hk, huniq⟩ := hb2 V (g ≫ e.inv) hg
    refine ⟨k, ?_, fun k' hk' => huniq k' ?_⟩
    · show k ≫ b ≫ e.hom = g
      rw [← Category.assoc, ← Iso.eq_comp_inv]
      exact hk
    · show k' ≫ b = g ≫ e.inv
      rw [Iso.eq_comp_inv, Category.assoc]
      exact hk'

theorem ofIdeal_top_pow {X : Scheme.{u}} [IsAffine X] (I : Ideal Γ(X, ⊤)) (n : ℕ) :
    Scheme.IdealSheafData.ofIdealTop (I ^ n) = (Scheme.IdealSheafData.ofIdealTop I) ^ n := by
  ext U : 2
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.IdealSheafData.ofIdealTop_ideal,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_pow]

theorem isoSpec_inv_app_top' (Y : Scheme.{u}) [IsAffine Y] :
    Y.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).inv := by
  have h2 : Y.isoSpec.inv.appTop ≫ Y.isoSpec.hom.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
    simp
  have h : Y.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).hom := Scheme.toSpecΓ_appTop Y
  rw [h] at h2
  exact (Iso.comp_hom_eq_id _).mp h2

theorem comap_spec_isoSpec {Y : Scheme.{u}} [IsAffine Y] {T : CommRingCat.{u}} (φ : Γ(Y, ⊤) ⟶ T)
    (I : Ideal Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop I).comap (Spec.map φ ≫ Y.isoSpec.inv) = specIdealSheafOfIdeal (I.map φ.hom) := by
  rw [Scheme.IdealSheafData.comap_ofIdealTop, specIdealSheafOfIdeal, Ideal.map_map]
  congr 2
  rw [Scheme.Hom.comp_appTop, isoSpec_inv_app_top', ← Scheme.ΓSpecIso_inv_naturality]
  rfl

theorem spec_ideal_mono {A : Type u} [CommRing A] {I J : Ideal A} (h : I ≤ J) : specIdealSheafOfIdeal I ≤ specIdealSheafOfIdeal J := by
  intro U
  rw [specIdealSheafOfIdeal, specIdealSheafOfIdeal, Scheme.IdealSheafData.ofIdealTop_ideal,
    Scheme.IdealSheafData.ofIdealTop_ideal]
  exact Ideal.map_mono (Ideal.map_mono h)

theorem spec_ideal_pow {A : Type u} [CommRing A] (I : Ideal A) (n : ℕ) : specIdealSheafOfIdeal (I ^ n) = specIdealSheafOfIdeal I ^ n := by
  rw [specIdealSheafOfIdeal, specIdealSheafOfIdeal, Ideal.map_pow, ofIdeal_top_pow]

theorem mem_span_subalgebra_iff {A : Type u} [CommRing A] (T : Subalgebra A (FractionRing A)) (G : Set (FractionRing A))
    (hG : G ⊆ T) (x : T) :
    (x : FractionRing A) ∈ Submodule.span T G ↔ x ∈ Ideal.span (((↑) : T → FractionRing A) ⁻¹' G) := by
  set f : T →ₗ[T] FractionRing A := Algebra.linearMap T (FractionRing A) with hf
  have hinj : Function.Injective f := Subtype.val_injective
  have hG' : G = f '' (f ⁻¹' G) := by
    rw [Set.image_preimage_eq_of_subset]
    intro y hy
    exact ⟨⟨y, hG hy⟩, rfl⟩
  have hx : (x : FractionRing A) = f x := rfl
  rw [hx]
  conv_lhs => rw [hG', ← Submodule.map_span]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rwa [← hinj hxy]
  · intro hmem
    exact ⟨x, hmem, rfl⟩

theorem principal_of_chart {Y : Scheme.{u}} {T : CommRingCat.{u}} (φ : Γ(Y, ⊤) ⟶ T) (Q : PrimeSpectrum T)
    {R' : CommRingCat.{u}} (g : Γ(Y, ⊤) ⟶ R') (ψ : Localization.AtPrime Q.asIdeal ≃+* R')
    (hψ : ∀ a, ψ (algebraMap T _ (φ.hom a)) = g.hom a) (I : Ideal Γ(Y, ⊤))
    {t : T} (ht : t ∈ nonZeroDivisors T) (hI : I.map φ.hom = Ideal.span {t}) :
    ∃ t' ∈ nonZeroDivisors R', I.map g.hom = Ideal.span {t'} := by
  have hg : g.hom = (ψ : Localization.AtPrime Q.asIdeal →+* R').comp
      ((algebraMap T (Localization.AtPrime Q.asIdeal)).comp φ.hom) :=
    RingHom.ext fun a => (hψ a).symm
  refine ⟨ψ (algebraMap T _ t), ?_, ?_⟩
  · rw [← MulEquivClass.map_nonZeroDivisors ψ]
    exact ⟨_, IsLocalization.map_nonZeroDivisors_le Q.asIdeal.primeCompl _ ⟨t, ht, rfl⟩, rfl⟩
  · rw [hg, ← Ideal.map_map, ← Ideal.map_map, hI, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton]
    rfl

theorem mem_integralClosure_of_mem {A : Type u} [CommRing A] {I : Ideal A} {x : A} (hx : x ∈ I) : x ∈ integralClosureSet I := by
  have hm : Polynomial.monomial 1 x ∈ reesAlgebra I := by
    rw [reesAlgebra.monomial_mem, pow_one]
    exact hx
  exact isIntegral_algebraMap (R := reesAlgebra I) (A := Polynomial A) (x := ⟨_, hm⟩)

end Desingularization.FunctorialResolution.LocalBlowupTower
