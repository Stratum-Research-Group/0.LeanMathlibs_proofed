import Desingularization.FunctorialResolution.GoodSetups.BaseGoodness
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
import Desingularization.HironakaResolution.Schemes.IdealSheafData
namespace Desingularization.FunctorialResolution.PrincipalityOffCenter.GermsAndStalks
open AlgebraicGeometry CategoryTheory

universe u

section

private theorem germ_appLE_eq_germ_app {N X : Scheme.{u}} (π : N ⟶ X) (W : N.Opens) (e : W ≤ π ⁻¹ᵁ ⊤) (n : N) (hn : n ∈ W)
    (r : Γ(X, ⊤)) :
    N.presheaf.germ W n hn (π.appLE ⊤ W e r) = N.presheaf.germ (π ⁻¹ᵁ ⊤) n (e hn) (π.app ⊤ r) := by
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]

private theorem exists_stalk_ringEquiv_localization {N : Scheme.{u}} {V' : N.Opens} (hV' : IsAffineOpen V') {T : Type u} [CommRing T]
    (Φ : Γ(N, V') ≃+* T) (𝔓 : Ideal T) [𝔓.IsPrime] (hn : hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩ ∈ V') :
    ∃ e : N.presheaf.stalk (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩) ≃+* Localization.AtPrime 𝔓,
      ∀ s, e (N.presheaf.germ V' _ hn s) = algebraMap T _ (Φ s) := by
  letI : Algebra Γ(N, V') (N.presheaf.stalk (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩)) :=
    TopCat.Presheaf.algebra_section_stalk N.presheaf ⟨_, hn⟩
  haveI : IsLocalization.AtPrime (N.presheaf.stalk (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩)) (𝔓.comap Φ) :=
    hV'.isLocalization_stalk' _ hn
  have hmapQ : (𝔓.comap Φ).primeCompl.map (Φ : Γ(N, V') ≃+* T).toMonoidHom = 𝔓.primeCompl := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      refine ⟨Φ.symm y, ?_, by simp⟩
      show Φ.symm y ∉ 𝔓.comap Φ
      rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]
      exact hy
  refine ⟨(IsLocalization.algEquiv (𝔓.comap Φ).primeCompl _
    (Localization.AtPrime (𝔓.comap Φ))).toRingEquiv.trans (IsLocalization.ringEquivOfRingEquiv _ _ Φ hmapQ),
    fun s => ?_⟩
  show IsLocalization.ringEquivOfRingEquiv _ _ Φ hmapQ
    (IsLocalization.algEquiv (𝔓.comap Φ).primeCompl _ (Localization.AtPrime (𝔓.comap Φ))
      (algebraMap Γ(N, V') _ s)) = _
  rw [AlgEquiv.commutes, IsLocalization.ringEquivOfRingEquiv_eq]

private theorem germ_ne_zero_of_mem_nonZeroDivisors {Y : Scheme.{u}} (U : Y.affineOpens) (y : Y) (hy : y ∈ U.1) (a : Γ(Y, U.1))
    (ha : a ∈ nonZeroDivisors Γ(Y, U.1)) (_hY : Nontrivial (Y.presheaf.stalk y)) :
    Y.presheaf.germ U.1 y hy a ≠ 0 := by
  intro h0
  letI : Algebra Γ(Y, U.1) (Y.presheaf.stalk y) := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hy⟩
  haveI := U.2.isLocalization_stalk ⟨y, hy⟩
  have h1 : algebraMap Γ(Y, U.1) (Y.presheaf.stalk y) a = algebraMap Γ(Y, U.1) (Y.presheaf.stalk y) 0 := by
    rw [map_zero]
    exact h0
  obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl) h1
  rw [mul_zero] at hc
  have hc0 : (c : Γ(Y, U.1)) = 0 := (mem_nonZeroDivisors_iff.1 ha).2 _ hc
  exact c.2 (hc0 ▸ Ideal.zero_mem _)

theorem _root_.Desingularization.FunctorialResolution.PrincipalityOffCenter.exists_principal_generator_of_stalk_iso {N Y X : Scheme.{u}} [IsAffine X] (ν : N ⟶ Y) (p : Y ⟶ X) {V' : N.Opens}
    (hV' : IsAffineOpen V') {T : Type u} [CommRing T] [Algebra Γ(X, ⊤) T] (Φ : Γ(N, V') ≃+* T)
    (hΦ : ∀ r, Φ (((ν ≫ p).appLE ⊤ V' (le_top.trans_eq (Scheme.Hom.preimage_top (ν ≫ p)).symm)).hom r) =
      algebraMap Γ(X, ⊤) T r)
    (𝔓 : Ideal T) [𝔓.IsPrime] (J : X.IdealSheafData)
    (hstk : IsIso (ν.stalkMap (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩)))
    (hdom : IsDomain (Y.presheaf.stalk (ν (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩))))
    (U : Y.affineOpens) (fy : Γ(Y, U.1)) (hyU : ν (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩) ∈ U.1)
    (hfy : fy ∈ nonZeroDivisors Γ(Y, U.1)) (hI : (J.comap p).ideal U = Ideal.span {fy}) :
    ∃ g ∈ nonZeroDivisors (Localization.AtPrime 𝔓),
      (J.ideal ⟨⊤, isAffineOpen_top X⟩).map (algebraMap Γ(X, ⊤) (Localization.AtPrime 𝔓)) = Ideal.span {g} := by
  have hn : hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩ ∈ V' := by
    have h1 : hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩ ∈ Set.range hV'.fromSpec := Set.mem_range_self _
    rwa [hV'.range_fromSpec] at h1
  obtain ⟨e, he⟩ := exists_stalk_ringEquiv_localization hV' Φ 𝔓 hn
  let E : Y.presheaf.stalk (ν (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩)) ≃+* Localization.AtPrime 𝔓 :=
    (asIso (ν.stalkMap (hV'.fromSpec ⟨𝔓.comap Φ, inferInstance⟩))).commRingCatIsoToRingEquiv.trans e
  have hE : ∀ x, E x = e (ν.stalkMap _ x) := fun x => rfl
  have e1 : U.1 ≤ p ⁻¹ᵁ ⊤ := le_top.trans_eq (Scheme.Hom.preimage_top p).symm
  have hmap : (J.ideal ⟨⊤, isAffineOpen_top X⟩).map (p.appLE ⊤ U.1 e1).hom = Ideal.span {fy} := by
    rw [← hI, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE J p ⟨⊤, isAffineOpen_top X⟩ U e1]
  have hψ : (E : _ →+* Localization.AtPrime 𝔓).comp
      ((Y.presheaf.germ U.1 _ hyU).hom.comp (p.appLE ⊤ U.1 e1).hom) =
        algebraMap Γ(X, ⊤) (Localization.AtPrime 𝔓) := by
    ext r
    show E (Y.presheaf.germ U.1 _ hyU (p.appLE ⊤ U.1 e1 r)) = _
    have key : ν.app U.1 (p.appLE ⊤ U.1 e1 r) = (ν ≫ p).appLE ⊤ (ν ⁻¹ᵁ U.1)
        (le_top.trans_eq (Scheme.Hom.preimage_top (ν ≫ p)).symm) r := by
      rw [Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    rw [hE, Scheme.Hom.germ_stalkMap_apply, key, IsScalarTower.algebraMap_apply Γ(X, ⊤) T (Localization.AtPrime 𝔓),
      ← hΦ, ← he]
    erw [germ_appLE_eq_germ_app, germ_appLE_eq_germ_app]
  refine ⟨E (Y.presheaf.germ U.1 _ hyU fy), ?_, ?_⟩
  · haveI : IsDomain (Localization.AtPrime 𝔓) :=
      Function.Injective.isDomain E.symm E.symm.injective
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff E E.injective).2 (germ_ne_zero_of_mem_nonZeroDivisors U _ hyU fy hfy inferInstance))
  · have h1 := congrArg (fun K => (K.map (Y.presheaf.germ U.1 _ hyU).hom).map (E : _ →+* Localization.AtPrime 𝔓)) hmap
    simp only [Ideal.map_map, hψ, Ideal.map_span, Set.image_singleton] at h1
    exact h1

end

end Desingularization.FunctorialResolution.PrincipalityOffCenter.GermsAndStalks
