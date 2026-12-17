import Desingularization.FunctorialResolution.IntegralClosureOfIdeals.EssentiallySmooth
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open AlgebraicGeometry CategoryTheory TensorProduct

namespace Desingularization.FunctorialResolution.IntegralClosureOfIdeals

theorem IsEssentiallySmooth.comp_equiv {R R' T T' : Type u} [CommRing R] [CommRing R'] [CommRing T] [CommRing T']
    {f : R →+* T} (hf : IsEssentiallySmooth f) (e₁ : R' ≃+* R) (e₂ : T ≃+* T') :
    IsEssentiallySmooth ((e₂ : T →+* T').comp (f.comp (e₁ : R' →+* R))) := by
  obtain ⟨C, _, g, h, M, hg, hM, rfl⟩ := hf
  refine ⟨C, inferInstance, g.comp (e₁ : R' →+* R), (e₂ : T →+* T').comp h, M,
    (RingHom.Smooth.of_bijective e₁.bijective).comp hg, ?_, ?_⟩
  · let : Algebra C T := h.toAlgebra
    let : Algebra C T' := ((e₂ : T →+* T').comp h).toAlgebra
    exact IsLocalization.isLocalization_of_algEquiv M
      (AlgEquiv.ofRingEquiv (f := e₂) (fun _ => rfl))
  · rfl

theorem isEssentiallySmooth_of_atPrime {R₀ T₀ O O' : Type u} [CommRing R₀] [CommRing T₀] [CommRing O] [CommRing O']
    [Algebra R₀ T₀] [Algebra.Smooth R₀ T₀] [Algebra R₀ O] [Algebra T₀ O'] (p : Ideal R₀) [p.IsPrime]
    (q : Ideal T₀) [q.IsPrime] [IsLocalization.AtPrime O p] [IsLocalization.AtPrime O' q] (st : O →+* O')
    (hst : st.comp (algebraMap R₀ O) = (algebraMap T₀ O').comp (algebraMap R₀ T₀)) : IsEssentiallySmooth st := by
  classical
  let N₁ : Submonoid T₀ := Algebra.algebraMapSubmonoid T₀ p.primeCompl
  let C := Localization N₁
  have hu : ∀ y : p.primeCompl, IsUnit ((algebraMap T₀ C).comp (algebraMap R₀ T₀) y) := fun y =>
    IsLocalization.map_units C (⟨algebraMap R₀ T₀ y, y, y.2, rfl⟩ : N₁)
  let g : O →+* C := IsLocalization.lift (M := p.primeCompl) hu
  have hg_comp : g.comp (algebraMap R₀ O) = (algebraMap T₀ C).comp (algebraMap R₀ T₀) :=
    IsLocalization.lift_comp hu
  let : Algebra O C := g.toAlgebra
  have : IsScalarTower R₀ O C := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R₀ T₀ C]; exact hg_comp.symm)
  have : Algebra.IsPushout R₀ T₀ O C := Algebra.isPushout_of_isLocalization p.primeCompl O T₀ C
  have hg : g.Smooth :=
    RingHom.Smooth.isStableUnderBaseChange R₀ T₀ O C (RingHom.smooth_algebraMap.mpr inferInstance)
  have hv : ∀ y : N₁, IsUnit (algebraMap T₀ O' y) := by
    rintro ⟨_, r, hr, rfl⟩
    have h1 : IsUnit (st (algebraMap R₀ O r)) := (IsLocalization.map_units O ⟨r, hr⟩).map st
    have h2 := congrArg (fun F : R₀ →+* O' => F r) hst
    simp only [RingHom.coe_comp, Function.comp_apply] at h2
    simpa [h2] using h1
  let h : C →+* O' := IsLocalization.lift (M := N₁) hv
  have hh_comp : h.comp (algebraMap T₀ C) = algebraMap T₀ O' := IsLocalization.lift_comp hv
  let : Algebra C O' := h.toAlgebra
  have : IsScalarTower T₀ C O' := IsScalarTower.of_algebraMap_eq' hh_comp.symm
  have hle : N₁ ≤ q.primeCompl := fun y hy =>
    (IsLocalization.AtPrime.isUnit_to_map_iff O' q y).mp (hv ⟨y, hy⟩)
  have hloc : IsLocalization (q.primeCompl.map (algebraMap T₀ C)) O' :=
    IsLocalization.isLocalization_of_submonoid_le C O' N₁ q.primeCompl hle
  refine ⟨C, inferInstance, g, h, q.primeCompl.map (algebraMap T₀ C), hg, hloc, ?_⟩
  apply IsLocalization.ringHom_ext p.primeCompl
  rw [RingHom.comp_assoc, hg_comp, ← RingHom.comp_assoc, hh_comp, hst]

theorem isEssentiallySmooth_stalkMap {X Y : Scheme.{u}} (φ : X ⟶ Y) [Smooth φ] (x : X) : IsEssentiallySmooth (φ.stalkMap x).hom := by
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := φ x) (show φ x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := φ ⁻¹ᵁ U) hxU
  have hVU' : V ≤ φ ⁻¹ᵁ U := hVU
  have hsm : (φ.appLE U V hVU').hom.Smooth :=
    HasRingHomProperty.appLE @Smooth φ ‹Smooth φ› ⟨U, hU⟩ ⟨V, hV⟩ hVU'
  let := Y.presheaf.algebra_section_stalk ⟨φ x, hxU⟩
  have := hU.isLocalization_stalk ⟨φ x, hxU⟩
  let := X.presheaf.algebra_section_stalk ⟨x, hxV⟩
  have := hV.isLocalization_stalk ⟨x, hxV⟩
  let : Algebra Γ(Y, U) Γ(X, V) := (φ.appLE U V hVU').hom.toAlgebra
  have : Algebra.Smooth Γ(Y, U) Γ(X, V) := hsm
  refine isEssentiallySmooth_of_atPrime (hU.primeIdealOf ⟨φ x, hxU⟩).asIdeal
    (hV.primeIdealOf ⟨x, hxV⟩).asIdeal _ ?_
  ext a
  simp only [RingHom.algebraMap_toAlgebra, RingHom.coe_comp, Function.comp_apply,
    Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.hom_comp,
    X.presheaf.germ_res_apply]

end Desingularization.FunctorialResolution.IntegralClosureOfIdeals
