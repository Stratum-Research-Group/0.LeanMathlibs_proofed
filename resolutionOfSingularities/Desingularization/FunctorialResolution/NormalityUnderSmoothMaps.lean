import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.SmoothOverNormal.NormalityOfSmoothAlgebras
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution

open AlgebraicGeometry CategoryTheory

theorem isNormal_localization_prime_sections {X : Scheme.{u}} (hX : Desingularization.FunctorialResolution.Ingredients.IsNormalScheme X) {V : X.Opens}
    (hV : IsAffineOpen V) (m : Ideal Γ(X, V)) [m.IsPrime] :
    IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m) := by
  have key : ∀ (S : Type u) [CommRing S] [Algebra Γ(X, V) S] [IsLocalization.AtPrime S m],
      IsDomain S → IsIntegrallyClosed S →
      IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m) := by
    intro S _ _ _ hd hi
    let e : Localization.AtPrime m ≃ₐ[Γ(X, V)] S :=
      IsLocalization.algEquiv m.primeCompl (Localization.AtPrime m) S
    exact ⟨MulEquiv.isDomain S e.toRingEquiv.toMulEquiv,
      IsIntegrallyClosed.of_equiv e.toRingEquiv.symm⟩
  let y : PrimeSpectrum Γ(X, V) := ⟨m, inferInstance⟩
  have hy : hV.fromSpec y ∈ V := by
    rw [← SetLike.mem_coe, ← hV.range_fromSpec]; exact ⟨y, rfl⟩
  obtain ⟨hd, hi⟩ := hX (hV.fromSpec y)
  have hl := hV.isLocalization_stalk' y hy
  exact @key _ _ (_) hl hd hi

theorem isNormalScheme_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (hY : Desingularization.FunctorialResolution.Ingredients.IsNormalScheme Y) :
    Desingularization.FunctorialResolution.Ingredients.IsNormalScheme X := by
  intro x
  obtain ⟨V, hV, hfxV, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (Scheme.isBasis_affineOpens Y)) (show f.base x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨U, hU, hxU, hUV⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (Scheme.isBasis_affineOpens X)) (show x ∈ f ⁻¹ᵁ V from hfxV)
  have hsm : (f.appLE V U hUV).hom.Smooth :=
    HasRingHomProperty.appLE @Smooth f inferInstance ⟨V, hV⟩ ⟨U, hU⟩ hUV
  let _ : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  have _ : Algebra.Smooth Γ(Y, V) Γ(X, U) := hsm
  have key := SmoothOverNormal.isNormal_localization_of_smooth (A := Γ(Y, V)) (B := Γ(X, U))
    (fun p _ => isNormal_localization_prime_sections hY hV p) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  obtain ⟨hdom, hic⟩ := key
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  let e : Localization.AtPrime (hU.primeIdealOf ⟨x, hxU⟩).asIdeal ≃ₐ[Γ(X, U)] X.presheaf.stalk x :=
    IsLocalization.algEquiv (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl _ _
  exact ⟨MulEquiv.isDomain _ e.symm.toMulEquiv, IsIntegrallyClosed.of_equiv e.toRingEquiv⟩

theorem normal_smooth_ascent : Desingularization.FunctorialResolution.Ingredients.NormalSmoothAscent.{u} := by
  intro X Y g _ _ hY
  exact isNormalScheme_of_smooth g hY

end Desingularization.FunctorialResolution
