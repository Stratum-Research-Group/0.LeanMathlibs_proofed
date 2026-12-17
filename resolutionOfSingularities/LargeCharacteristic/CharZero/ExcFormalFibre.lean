import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.FormalFibre
import LargeCharacteristic.CharZero.FormalFibreCompletion

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.CharZero

variable (k : Type*) [Field k] [CharZero k] {O : Type u} [CommRing O] [IsLocalRing O] [IsDomain O]
  [Algebra k O]

include k in

theorem excFormalFibreCharZero_isReduced (hO : IsExcellentRing O) (P : Ideal O) [P.IsPrime] :
    IsReduced (AdicCompletion (maximalIdeal O) O ⧸
      P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))) := by
  exact Excellent.excFormalFibre_isReduced hO P

include k in

theorem excFormalFibreCharZero_associatedPrimes (hO : IsExcellentRing O) (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O))
    (hy : y ∈ associatedPrimes (AdicCompletion (maximalIdeal O) O)
      (AdicCompletion (maximalIdeal O) O ⧸
        P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)))) :
    y ∈ (P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).minimalPrimes ∧
      y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P ∧
      ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y) = ringKrullDim (O ⧸ P) := by
  exact Excellent.excFormalFibre_associatedPrimes hO P y hy

include k in

theorem excFormalFibreCharZero_fs (hO : IsExcellentRing O) (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    (Excellent.excFormalFibreMap P y hy).Flat ∧
    IsRegularLocalRing
      (AdicCompletion (maximalIdeal (Localization.AtPrime y)) (Localization.AtPrime y) ⧸
        (maximalIdeal (Localization.AtPrime P)).map (Excellent.excFormalFibreMap P y hy)) := by
  have : IsNoetherianRing O := hO.1
  exact ⟨formalFibreZero_flat P y hy, formalFibreZero_closedFibre_isRegularLocalRing hO.2.1 P y hy⟩

end LargeCharacteristic.CharZero

end
