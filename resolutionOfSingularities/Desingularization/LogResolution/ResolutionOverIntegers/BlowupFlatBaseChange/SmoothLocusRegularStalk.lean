import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.SmoothIsRegular
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular
universe u

theorem nonempty_ringEquiv_stalk_fromSpec_localization {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(S, U)) :
    Nonempty (S.presheaf.stalk (hU.fromSpec p) ≃+* Localization.AtPrime p.asIdeal) := by
  have hp : hU.fromSpec p ∈ U := by
    have h1 : hU.fromSpec p ∈ Set.range hU.fromSpec := Set.mem_range_self (f := hU.fromSpec) p
    rw [hU.range_fromSpec] at h1
    exact h1
  let _ : Algebra Γ(S, U) (S.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨hU.fromSpec p, hp⟩
  have _ : IsLocalization.AtPrime (S.presheaf.stalk (hU.fromSpec p)) p.asIdeal :=
    hU.isLocalization_stalk' p hp
  exact ⟨(IsLocalization.algEquiv p.asIdeal.primeCompl (S.presheaf.stalk (hU.fromSpec p))
    (Localization.AtPrime p.asIdeal)).toRingEquiv⟩

theorem isRegularLocalRing_stalk_of_mem_smoothLocus {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] (x : X)
    (hx : x ∈ f.smoothLocus) (hy : IsRegularLocalRing (Y.presheaf.stalk (f x))) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨U, hU, V, hV, hVU, hxV, H⟩ := exists_smooth_of_formallySmooth_stalk f x hx
  algebraize [(f.appLE U V hVU).hom]
  have : Algebra.Smooth Γ(Y, U) Γ(X, V) := H
  let q := hV.primeIdealOf ⟨x, hxV⟩
  let p := hU.primeIdealOf ⟨f x, hVU hxV⟩
  have hqp : q.asIdeal.comap (algebraMap Γ(Y, U) Γ(X, V)) = p.asIdeal :=
    congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV).1)
  have hxq : hV.fromSpec q = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
  have hyp : hU.fromSpec p = f x := hU.fromSpec_primeIdealOf ⟨f x, hVU hxV⟩
  obtain ⟨eX⟩ := nonempty_ringEquiv_stalk_fromSpec_localization hV q
  obtain ⟨eY⟩ := nonempty_ringEquiv_stalk_fromSpec_localization hU p
  rw [← hyp] at hy
  have hp : IsRegularLocalRing (Localization.AtPrime p.asIdeal) := IsRegularLocalRing.of_ringEquiv eY
  have : Algebra.IsSmoothAt Γ(Y, U) q.asIdeal := by
    show q ∈ Algebra.smoothLocus Γ(Y, U) Γ(X, V)
    rw [Algebra.smoothLocus_eq_univ]; trivial
  have hq := isRegularLocalRing_localization_of_isSmoothAt (R := Γ(Y, U)) q.asIdeal (isRegularLocalRing_localization_of_eq hqp.symm hp)
  rw [← hxq]
  exact IsRegularLocalRing.of_ringEquiv eX.symm

end Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular
