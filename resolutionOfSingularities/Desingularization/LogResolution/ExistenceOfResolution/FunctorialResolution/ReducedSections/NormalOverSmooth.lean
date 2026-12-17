import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.NormalLocalizations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.NormalOverSmooth

open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.normal_sections_prime {X : Scheme.{u}} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X) {V : X.Opens}
    (hV : IsAffineOpen V) :
    ∀ (m : Ideal Γ(X, V)) [m.IsPrime],
      IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m) := by
  intro m hm
  let y : PrimeSpectrum Γ(X, V) := ⟨m, hm⟩
  have hy : hV.fromSpec y ∈ (V : Set X) := hV.range_fromSpec ▸ Set.mem_range_self y
  let : Algebra Γ(X, V) (X.presheaf.stalk (hV.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hV.fromSpec y, hy⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk (hV.fromSpec y)) m :=
    hV.isLocalization_stalk' y hy
  let e : Localization.AtPrime m ≃ₐ[Γ(X, V)] X.presheaf.stalk (hV.fromSpec y) :=
    IsLocalization.algEquiv m.primeCompl _ _
  obtain ⟨h1, h2⟩ := hX (hV.fromSpec y)
  exact ⟨e.toRingEquiv.toMulEquiv.isDomain_iff.mpr h1,
    IsIntegrallyClosed.of_equiv e.symm.toRingEquiv⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.normal_of_smooth_general {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (hY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme Y) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X := by
  intro x
  obtain ⟨U, hU, V, hV, hx, e, -⟩ := Smooth.exists_isStandardSmooth f x
  have hs : (f.appLE U V e).hom.Smooth := f.smooth_appLE hU hV e
  let : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
  have : Algebra.Smooth Γ(Y, U) Γ(X, V) := hs
  set p := (hV.primeIdealOf ⟨x, hx⟩).asIdeal with hp
  obtain ⟨h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.normal_localization_of_smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.normal_sections_prime hY hU) p
  let _ : Algebra Γ(X, V) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : V)
  have : IsLocalization.AtPrime (X.presheaf.stalk x) p := hV.isLocalization_stalk ⟨x, hx⟩
  let e' : Localization.AtPrime p ≃ₐ[Γ(X, V)] X.presheaf.stalk x :=
    IsLocalization.algEquiv p.primeCompl _ _
  exact ⟨e'.toRingEquiv.toMulEquiv.isDomain_iff.mp h1, IsIntegrallyClosed.of_equiv e'.toRingEquiv⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.normal_of_smooth_over_normal : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalOfSmooth.{u} := by
  intro X Y f _ _ hY
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.normal_of_smooth_general f hY

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.NormalOverSmooth
