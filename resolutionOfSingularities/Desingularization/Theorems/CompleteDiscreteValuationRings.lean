import Mathlib
import Desingularization.Statements
import Desingularization.Theorems.QuasiExcellentBases

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization

def DVRResidueCharZeroQuasiExcellentTheorem : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
    CharZero (IsLocalRing.ResidueField O) → IsQuasiExcellentRing O

theorem hasFFiniteResidueFieldAt_spec_dvr_charZero (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O]
    (hk : ∀ (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p],
      (frobenius (IsLocalRing.ResidueField O) p).Finite)
    (x : Spec (CommRingCat.of O)) : HasFFiniteResidueFieldAt _ x := by
  intro q _ _
  have : x.asIdeal.IsPrime := x.isPrime
  let eS : (Spec (CommRingCat.of O)).residueField x ≃+* x.asIdeal.ResidueField :=
    (Scheme.Spec.residueFieldIso (CommRingCat.of O) x).commRingCatIsoToRingEquiv
  have hq : (q : O) ∈ x.asIdeal := by
    rw [← Ideal.algebraMap_residueField_eq_zero, map_natCast, ← map_natCast eS.toRingHom,
      CharP.cast_eq_zero, map_zero]
  have hne : x.asIdeal ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hq
    exact (Fact.out : q.Prime).ne_zero (by exact_mod_cast hq)
  have hmax : x.asIdeal.IsMaximal := IsPrime.to_maximal_ideal hne
  have hP : x.asIdeal = IsLocalRing.maximalIdeal O := IsLocalRing.eq_maximalIdeal hmax
  let e1 : O ⧸ x.asIdeal ≃+* x.asIdeal.ResidueField :=
    (Ideal.quotEquivOfEq (Ideal.ker_algebraMap_residueField x.asIdeal).symm).trans
      (RingHom.quotientKerEquivOfSurjective x.asIdeal.algebraMap_residueField_surjective)
  let e : IsLocalRing.ResidueField O ≃+* (Spec (CommRingCat.of O)).residueField x :=
    ((Ideal.quotEquivOfEq hP.symm).trans e1).trans eS.symm
  have : CharP (IsLocalRing.ResidueField O) q := e.toRingHom.charP e.injective q
  exact frobenius_finite_of_ringEquiv e (hk q)

theorem isQuasiExcellentRing_completeDVR_charZero (hO : CompleteDVRQuasiExcellentTheorem.{u})
    (hZ : DVRResidueCharZeroQuasiExcellentTheorem.{u}) (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O] (hc : IsAdicComplete (IsLocalRing.maximalIdeal O) O)
    (hk : ∀ (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p],
      (frobenius (IsLocalRing.ResidueField O) p).Finite) : IsQuasiExcellentRing O := by
  rcases CharP.char_is_prime_or_zero (IsLocalRing.ResidueField O) (ringChar (IsLocalRing.ResidueField O))
    with hp | hp
  · have : Fact (ringChar (IsLocalRing.ResidueField O)).Prime := ⟨hp⟩
    exact hO _ O hc (hk _) O
  · have : CharP (IsLocalRing.ResidueField O) 0 := ringChar.of_eq hp
    exact hZ O (CharP.charP_to_charZero _)

theorem logResolutionCompleteDVRCharZero_of (hS : StrictLogResolutionTheorem.{u})
    (hQ : FiniteTypeQuasiExcellentTheorem.{u}) (hG : ResidueFieldFiniteGenerationTheorem.{u})
    (hF : FFiniteFiniteGenerationTheorem.{u}) (hO : CompleteDVRQuasiExcellentTheorem.{u})
    (hZ : DVRResidueCharZeroQuasiExcellentTheorem.{u}) : LogResolutionCompleteDVRCharZero.{u} :=
  fun O _ _ _ _ hc hk => logResolutionOver_of hS hQ hG hF O
    (isQuasiExcellentRing_completeDVR_charZero hO hZ O hc hk) (hasFFiniteResidueFieldAt_spec_dvr_charZero O hk)

theorem resolutionCompleteDVRCharZero_of (hS : StrictLogResolutionTheorem.{u})
    (hQ : FiniteTypeQuasiExcellentTheorem.{u}) (hG : ResidueFieldFiniteGenerationTheorem.{u})
    (hF : FFiniteFiniteGenerationTheorem.{u}) (hC : SingularLocusClosedTheorem.{u})
    (hO : CompleteDVRQuasiExcellentTheorem.{u}) (hZ : DVRResidueCharZeroQuasiExcellentTheorem.{u}) :
    ResolutionCompleteDVRCharZero.{u} :=
  fun O _ _ _ _ hc hk => resolutionOver_of hS hQ hG hF hC O
    (isQuasiExcellentRing_completeDVR_charZero hO hZ O hc hk) (hasFFiniteResidueFieldAt_spec_dvr_charZero O hk)

theorem frobenius_finite_residueField_padicInt (p : ℕ) [Fact p.Prime] (q : ℕ) [Fact q.Prime]
    [CharP (IsLocalRing.ResidueField ℤ_[p]) q] : (frobenius (IsLocalRing.ResidueField ℤ_[p]) q).Finite := by
  let e := PadicInt.residueField (p := p)
  have : CharP (IsLocalRing.ResidueField ℤ_[p]) p := (e : _ →+* ZMod p).charP e.injective p
  obtain rfl := CharP.eq (IsLocalRing.ResidueField ℤ_[p]) ‹CharP _ p› ‹CharP _ q›
  exact frobenius_finite_of_ringEquiv e.symm (RingHom.Finite.of_surjective _ (bijective_frobenius (ZMod p) p).2)

theorem isQuasiExcellentRing_padicInt (hO : CompleteDVRQuasiExcellentTheorem.{0}) (p : ℕ) [Fact p.Prime] :
    IsQuasiExcellentRing ℤ_[p] := by
  let e := PadicInt.residueField (p := p)
  have : CharP (IsLocalRing.ResidueField ℤ_[p]) p := (e : _ →+* ZMod p).charP e.injective p
  exact hO p ℤ_[p] inferInstance (frobenius_finite_residueField_padicInt p p) ℤ_[p]

theorem logResolutionPadicIntegers_of (hS : StrictLogResolutionTheorem.{0})
    (hQ : FiniteTypeQuasiExcellentTheorem.{0}) (hG : ResidueFieldFiniteGenerationTheorem.{0})
    (hF : FFiniteFiniteGenerationTheorem.{0}) (hO : CompleteDVRQuasiExcellentTheorem.{0}) :
    LogResolutionPadicIntegers :=
  fun p _ => logResolutionOver_of hS hQ hG hF ℤ_[p] (isQuasiExcellentRing_padicInt hO p)
    (hasFFiniteResidueFieldAt_spec_dvr_charZero ℤ_[p] (fun q _ _ => frobenius_finite_residueField_padicInt p q))

theorem resolutionPadicIntegers_of (hS : StrictLogResolutionTheorem.{0})
    (hQ : FiniteTypeQuasiExcellentTheorem.{0}) (hG : ResidueFieldFiniteGenerationTheorem.{0})
    (hF : FFiniteFiniteGenerationTheorem.{0}) (hC : SingularLocusClosedTheorem.{0})
    (hO : CompleteDVRQuasiExcellentTheorem.{0}) : ResolutionPadicIntegers :=
  fun p _ => resolutionOver_of hS hQ hG hF hC ℤ_[p] (isQuasiExcellentRing_padicInt hO p)
    (hasFFiniteResidueFieldAt_spec_dvr_charZero ℤ_[p] (fun q _ _ => frobenius_finite_residueField_padicInt p q))

theorem logResolutionPadicIntegers_of_completeDVRCharZero (h : LogResolutionCompleteDVRCharZero.{0}) :
    LogResolutionPadicIntegers :=
  fun p _ => h ℤ_[p] inferInstance (fun q _ _ => frobenius_finite_residueField_padicInt p q)

theorem resolutionPadicIntegers_of_completeDVRCharZero (h : ResolutionCompleteDVRCharZero.{0}) :
    ResolutionPadicIntegers :=
  fun p _ => h ℤ_[p] inferInstance (fun q _ _ => frobenius_finite_residueField_padicInt p q)

end Desingularization
