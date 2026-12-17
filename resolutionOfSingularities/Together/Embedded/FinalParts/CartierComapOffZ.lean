import Mathlib
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Together.Embedded.ELeaves

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Together.Embedded

open Desingularization

theorem isEffectiveCartier_comap_of_isIso_off {M M₃ : Scheme.{u}} (Z : TopologicalSpace.Closeds M)
    (π : M₃ ⟶ M) [IsIso (π ∣_ complOpens Z)] (hreg : IsRegular M)
    (hcart : IsEffectiveCartier ((Scheme.IdealSheafData.vanishingIdeal Z).comap π))
    (K : M.IdealSheafData) (hK : IsEffectiveCartier K) : IsEffectiveCartier (K.comap π) := by
  intro w
  obtain ⟨UK, k, hwK, hk, hKk⟩ := hK (π.base w)
  obtain ⟨UZ, σ, hwZ, hσ, hZσ⟩ := hcart w
  obtain ⟨t, htle, hwt⟩ := UZ.2.exists_basicOpen_le (V := UZ.1 ⊓ π ⁻¹ᵁ UK.1) ⟨w, ⟨hwZ, hwK⟩⟩ hwZ
  let W : M₃.affineOpens := ⟨M₃.basicOpen t, UZ.2.basicOpen t⟩
  have hWK : W.1 ≤ π ⁻¹ᵁ UK.1 := fun y hy => (htle hy).2
  let g : Γ(M₃, W.1) := (π.appLE UK.1 W.1 hWK).hom k
  have hKW : (K.comap π).ideal W = Ideal.span {g} := by
    rw [Scheme.IdealSheafData.comap_ideal_eq_span_image K π UK W hWK {k} hKk, Set.image_singleton]
  refine ⟨W, g, hwt, ?_, hKW⟩

  let res := M₃.presheaf.map (homOfLE (M₃.basicOpen_le t)).op
  let σ' : Γ(M₃, W.1) := res.hom σ
  have hZW : ((Scheme.IdealSheafData.vanishingIdeal Z).comap π).ideal W = Ideal.span {σ'} := by
    change ((Scheme.IdealSheafData.vanishingIdeal Z).comap π).ideal (M₃.affineBasicOpen t) = _
    rw [← Scheme.IdealSheafData.map_ideal_basicOpen, hZσ, Ideal.map_span, Set.image_singleton]
  have hlocW := UZ.2.isLocalization_basicOpen t
  have hσ' : σ' ∈ nonZeroDivisors Γ(M₃, W.1) :=
    IsLocalization.map_nonZeroDivisors_le (M := Submonoid.powers t) (S := Γ(M₃, M₃.basicOpen t))
      ⟨σ, hσ, rfl⟩
  suffices hright : ∀ b : Γ(M₃, W.1), b * g = 0 → b = 0 from
    mem_nonZeroDivisors_iff.mpr ⟨fun b hb => hright b (by rw [mul_comm]; exact hb), hright⟩
  intro b hb

  have hstalk : ∀ (w' : M₃) (hw' : w' ∈ W.1), w' ∈ M₃.basicOpen σ' →
      M₃.presheaf.germ W.1 w' hw' b = 0 := by
    intro w' hw'W hw'
    have hnot : π.base w' ∉ (Z : Set M) := by
      intro hz
      have hsupp : w' ∈ (((Scheme.IdealSheafData.vanishingIdeal Z).comap π).support : Set M₃) := by
        rw [Scheme.IdealSheafData.support_comap]
        show π.base w' ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set M)
        rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
        exact hz
      change w' ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).comap π).support at hsupp
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem hw'W, Scheme.mem_zeroLocus_iff] at hsupp
      exact hsupp σ' (by rw [hZW]; exact Ideal.mem_span_singleton_self _) hw'
    have hiso : IsIso (π.stalkMap w') := by
      have h1 : IsIso ((π ∣_ complOpens Z).stalkMap ⟨w', hnot⟩) :=
        (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion (π ∣_ complOpens Z))).2 _
      exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
        (morphismRestrictStalkMap π (complOpens Z) ⟨w', hnot⟩)).mp h1
    have : IsRegularLocalRing (M.presheaf.stalk (π.base w')) := hreg _
    have : IsRegularLocalRing (M₃.presheaf.stalk w') :=
      IsRegularLocalRing.of_ringEquiv (asIso (π.stalkMap w')).commRingCatIsoToRingEquiv
    have hxK : π.base w' ∈ UK.1 := hWK hw'W
    have hgk : M₃.presheaf.germ W.1 w' hw'W g =
        (π.stalkMap w').hom (M.presheaf.germ UK.1 (π.base w') hxK k) := by
      rw [Scheme.Hom.germ_stalkMap_apply]
      change M₃.presheaf.germ W.1 w' hw'W
        ((π.app UK.1 ≫ M₃.presheaf.map (homOfLE hWK).op).hom k) = _
      rw [CommRingCat.comp_apply, M₃.presheaf.germ_res_apply]
    have hk0 : M.presheaf.germ UK.1 (π.base w') hxK k ≠ 0 := by
      intro h0
      let := M.presheaf.algebra_section_stalk (⟨π.base w', hWK hw'W⟩ : UK.1)
      have hloc := UK.2.isLocalization_stalk ⟨π.base w', hWK hw'W⟩
      obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff
        (UK.2.primeIdealOf ⟨π.base w', hWK hw'W⟩).asIdeal.primeCompl (M.presheaf.stalk (π.base w')) k).mp h0
      have hs0 : (s : Γ(M, UK.1)) = 0 := (mem_nonZeroDivisors_iff.mp hk).2 _ hs
      exact s.2 (hs0 ▸ Ideal.zero_mem _)
    have hg0 : M₃.presheaf.germ W.1 w' hw'W g ≠ 0 := by
      rw [hgk]
      intro h0
      apply hk0
      have hinj : Function.Injective (π.stalkMap w').hom :=
        (ConcreteCategory.bijective_of_isIso (π.stalkMap w')).1
      exact hinj (h0.trans (map_zero _).symm)
    have hprod : M₃.presheaf.germ W.1 w' hw'W b * M₃.presheaf.germ W.1 w' hw'W g = 0 := by
      rw [← map_mul, hb, map_zero]
    exact (mul_eq_zero.mp hprod).resolve_right hg0

  have hres0 : (M₃.presheaf.map (homOfLE (M₃.basicOpen_le σ')).op).hom b = 0 := by
    refine TopCat.Presheaf.section_ext M₃.sheaf (M₃.basicOpen σ') _ _ (fun w' hw' => ?_)
    change M₃.presheaf.germ (M₃.basicOpen σ') w' hw'
      ((M₃.presheaf.map (homOfLE (M₃.basicOpen_le σ')).op).hom b) = M₃.presheaf.germ (M₃.basicOpen σ') w' hw' 0
    rw [M₃.presheaf.germ_res_apply, map_zero]
    exact hstalk w' (M₃.basicOpen_le σ' hw') hw'
  have hlocσ := W.2.isLocalization_basicOpen σ'
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers σ')
    Γ(M₃, M₃.basicOpen σ') b).mp hres0
  exact (mem_nonZeroDivisors_iff.mp (pow_mem hσ' n)).1 b hn

end Together.Embedded
