import LargeCharacteristic.Excellent.LocalOnSpec

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic

namespace Excellent

theorem isOpen_regularLocus_of_isExcellentScheme {X : Scheme.{u}} (hX : IsExcellentScheme X) :
    IsOpen {x : X | IsRegularLocalRing (X.presheaf.stalk x)} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨V, hxV, hV⟩ := hX x
  have hVa : IsAffineOpen (V : X.Opens) := V.2
  have hJ : IsOpen {z : PrimeSpectrum Γ(X, V) |
      IsRegularLocalRing (Localization.AtPrime z.asIdeal)} := hV.2.2.1 Γ(X, V)
  have hloc : ∀ y : (V : X.Opens), IsRegularLocalRing (X.presheaf.stalk (y : X)) ↔
      IsRegularLocalRing (Localization.AtPrime (hVa.primeIdealOf y).asIdeal) := by
    intro y
    let _ := X.presheaf.algebra_section_stalk y
    have := hVa.isLocalization_stalk y
    let e := IsLocalization.algEquiv (hVa.primeIdealOf y).asIdeal.primeCompl
      (X.presheaf.stalk (y : X)) (Localization.AtPrime (hVa.primeIdealOf y).asIdeal)
    exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e.toRingEquiv,
      fun _ => IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv⟩
  refine ⟨Subtype.val '' (hVa.primeIdealOf ⁻¹'
    {z | IsRegularLocalRing (Localization.AtPrime z.asIdeal)}), ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hloc y).2 hy
  · exact (V : X.Opens).isOpen.isOpenMap_subtype_val _
      (hVa.isoSpec.hom.continuous.isOpen_preimage _ hJ)
  · exact ⟨⟨x, hxV⟩, (hloc _).1 hx, rfl⟩

end Excellent

end LargeCharacteristic

end
