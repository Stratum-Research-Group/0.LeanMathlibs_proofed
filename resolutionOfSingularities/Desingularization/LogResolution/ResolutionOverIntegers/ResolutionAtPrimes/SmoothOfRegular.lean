import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.QuasiProjectiveModification
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.FormallySmoothOfRegular
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FormalSmoothnessOfRegular

theorem formallySmooth_of_isRegularLocalRing_of_isField (R A : Type*) [CommRing R] (hF : IsField R) [CharZero R]
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A] (q : Ideal A) [q.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime q)) :
    Algebra.FormallySmooth R (Localization.AtPrime q) := by
  let := hF.toField
  exact formallySmooth_of_isRegularLocalRing R A q hreg

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FormalSmoothnessOfRegular

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.SmoothnessOfRegular

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FormalSmoothnessOfRegular

theorem smoothOfRegularOverCharZeroField : SmoothOfRegularOverCharZeroField.{u} := by
  intro K _ _ Y f _ y hy
  rw [Scheme.Hom.mem_smoothLocus]
  let U : (Spec (CommRingCat.of K)).Opens := ⊤
  have hU : IsAffineOpen U := isAffineOpen_top _
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have hVU : V ≤ f ⁻¹ᵁ U := by simp [U]
  have := f.finitePresentation_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  rw [formallySmooth_stalkMap_iff U hU V hV hVU hyV]
  let e : Γ(Spec (CommRingCat.of K), U) ≃+* K :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
  have hF : IsField Γ(Spec (CommRingCat.of K), U) :=
    MulEquiv.isField (Field.toIsField K) e.toMulEquiv
  have : CharZero Γ(Spec (CommRingCat.of K), U) :=
    charZero_of_injective_ringHom (f := (e.symm : K →+* _)) e.symm.injective
  let _ : Algebra Γ(Y, V) (Y.presheaf.stalk ((⟨y, hyV⟩ : V) : Y)) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨y, hyV⟩ : V)
  have hloc := hV.isLocalization_stalk ⟨y, hyV⟩
  have hy' : IsRegularLocalRing (Y.presheaf.stalk ((⟨y, hyV⟩ : V) : Y)) := hy
  let eS := IsLocalization.algEquiv (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl
    (Localization.AtPrime (hV.primeIdealOf ⟨y, hyV⟩).asIdeal)
    (Y.presheaf.stalk ((⟨y, hyV⟩ : V) : Y))
  have hreg : IsRegularLocalRing (Localization.AtPrime (hV.primeIdealOf ⟨y, hyV⟩).asIdeal) :=
    IsRegularLocalRing.of_ringEquiv eS.symm.toRingEquiv
  exact formallySmooth_of_isRegularLocalRing_of_isField _ _ hF _ hreg

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.SmoothnessOfRegular
