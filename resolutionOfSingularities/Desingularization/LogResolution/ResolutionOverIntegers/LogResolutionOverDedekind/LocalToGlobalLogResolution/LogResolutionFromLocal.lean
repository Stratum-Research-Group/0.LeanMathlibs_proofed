import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalLogResolutionWithDivisorsDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionRegularity
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace LocalLogResolutionByCharacteristic

theorem localLogResolution_stalk_of_ringChar_ne_zero (hP : LocalLogResolutionOfRegularFormalFibersPosResidueChar.{u}) (X : Scheme.{u}) [IsNoetherian X] (hX : CohenStructureAndGRings.IsLocallyQuasiExcellent X)
    (hF : CohenStructureAndGRings.HasFrobeniusFiniteResidueFields X) (x : X) (hx : ringChar (X.residueField x) ≠ 0) :
    LocalLogResolution.{u} (X.presheaf.stalk x) := by
  have hp : (ringChar (X.residueField x)).Prime :=
    (CharP.char_is_prime_or_zero (X.residueField x) (ringChar (X.residueField x))).resolve_right hx
  have : Fact (ringChar (X.residueField x)).Prime := ⟨hp⟩
  have hc : CharP (ResidueField (X.presheaf.stalk x)) (ringChar (X.residueField x)) :=
    ringChar.charP (X.residueField x)
  exact hP (ringChar (X.residueField x)) (X.presheaf.stalk x) (CohenStructureAndGRings.stalkToCompletionIsRegular X hX x)
    (@hF x (ringChar (X.residueField x)) ⟨hp⟩ (ringChar.charP (X.residueField x)))

theorem nonempty_algebraRat_of_charZero_residueField (A : Type u) [CommRing A] [IsLocalRing A] [CharZero (ResidueField A)] :
    Nonempty (Algebra ℚ A) := by
  refine (EqualCharZero.nonempty_algebraRat_iff A).2 fun I hI => ?_
  have hle : I ≤ maximalIdeal A := le_maximalIdeal hI
  refine charZero_of_inj_zero fun n hn => ?_
  have h1 : ((n : ℕ) : ResidueField A) = 0 := by
    have := congrArg (Ideal.Quotient.factor hle) hn
    rw [map_natCast, map_zero] at this
    exact this
  exact (Nat.cast_eq_zero (R := ResidueField A)).1 h1

theorem localLogResolution_stalk_of_ringChar_eq_zero (hq : IsQuasiExcellentRingStalkOfIsQuasiExcellent.{u}) (hl : LocalLogResolutionOfRationalAlgebra.{u}) (X : Scheme.{u}) (hX : CohenStructureAndGRings.IsLocallyQuasiExcellent X) (x : X)
    (hx : ringChar (X.residueField x) = 0) : LocalLogResolution.{u} (X.presheaf.stalk x) := by
  have : CharP (ResidueField (X.presheaf.stalk x)) 0 := ringChar.eq_iff.1 hx
  have : CharZero (ResidueField (X.presheaf.stalk x)) := CharP.charP_to_charZero _
  obtain ⟨alg⟩ := nonempty_algebraRat_of_charZero_residueField (X.presheaf.stalk x)
  let := alg
  exact hl (X.presheaf.stalk x) (hq X hX x)

end LocalLogResolutionByCharacteristic

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
