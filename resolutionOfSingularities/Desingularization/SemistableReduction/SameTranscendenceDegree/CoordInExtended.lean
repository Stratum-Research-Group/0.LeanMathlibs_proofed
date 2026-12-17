import Desingularization.SemistableReduction.SameTranscendenceDegree.ExtendedSubalgebra
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
namespace TaylorExpansion
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {l : IntermediateField k Ω} {S : MonomialChart w l} {θ : Ω} {G : (MvPolynomial S.CoordinateIndex k)[X]} {i : S.CoordinateIndex}
  {w₀ θ₀ U' : Ω}

def uPrimeElem (S : MonomialChart w l) (i : S.CoordinateIndex) (θ w₀ θ₀ U' : Ω) : extendedSubalgebra S i θ w₀ θ₀ U' := ⟨U', uPrime_mem_extendedSubalgebra⟩

def θElem (S : MonomialChart w l) (i : S.CoordinateIndex) (θ w₀ θ₀ U' : Ω) : extendedSubalgebra S i θ w₀ θ₀ U' := ⟨θ, root_mem_extendedSubalgebra⟩

def θZeroElem (S : MonomialChart w l) (i : S.CoordinateIndex) (θ w₀ θ₀ U' : Ω) : extendedSubalgebra S i θ w₀ θ₀ U' := ⟨θ₀, updatedRoot_mem_extendedSubalgebra⟩

def wZeroElem (S : MonomialChart w l) (i : S.CoordinateIndex) (θ w₀ θ₀ U' : Ω) : extendedSubalgebra S i θ w₀ θ₀ U' := ⟨w₀, replacementCoord_mem_extendedSubalgebra⟩

noncomputable def updatedCoordinateElem (S : MonomialChart w l) (i : S.CoordinateIndex) (θ w₀ θ₀ U' : Ω) (j : S.CoordinateIndex) : extendedSubalgebra S i θ w₀ θ₀ U' :=
  ⟨updateCoord S i w₀ j, updateCoord_mem_extendedSubalgebra j⟩

noncomputable def mapToExtended (S : MonomialChart w l) (i : S.CoordinateIndex) (θ w₀ θ₀ U' : Ω) :
    PowerSeries (pointSubalgebra S i w₀ θ₀) →ₐ[k] PowerSeries (extendedSubalgebra S i θ w₀ θ₀ U') :=
  PowerSeries.mapAlgHom (Subalgebra.inclusion pointSubalgebra_le_extendedSubalgebra)

theorem mapToExtended_evalPoint (F : PowerSeries (pointSubalgebra S i w₀ θ₀)) (H : (MvPolynomial S.CoordinateIndex k)[X]) :
    mapToExtended S i θ w₀ θ₀ U' (evalPoint (coordSeries S i w₀ θ₀) F H) =
      evalPoint (fun j => mapToExtended S i θ w₀ θ₀ U' (coordSeries S i w₀ θ₀ j)) (mapToExtended S i θ w₀ θ₀ U' F) H :=
  map_evalPoint_algHom (mapToExtended S i θ w₀ θ₀ U') _ F H

namespace TaylorHypotheses
variable (h : TaylorHypotheses S θ G i w₀ θ₀ U')
include h

noncomputable def coordInExtended (j : S.CoordinateIndex) : extendedSubalgebra S i θ w₀ θ₀ U' := ⟨S.coordinates j, h.localRing_le_extendedSubalgebra (S.coordinates_mem j)⟩

theorem coe_evalPoint_coordInExtended (x : extendedSubalgebra S i θ w₀ θ₀ U') (H : (MvPolynomial S.CoordinateIndex k)[X]) :
    ((evalPoint h.coordInExtended x H : extendedSubalgebra S i θ w₀ θ₀ U') : Ω) = evalPoint S.coordinates (x : Ω) H :=
  map_evalPoint ((extendedSubalgebra S i θ w₀ θ₀ U').val : extendedSubalgebra S i θ w₀ θ₀ U' →+* Ω) (fun c => (extendedSubalgebra S i θ w₀ θ₀ U').val.commutes c)
    h.coordInExtended x H

theorem approxByTruncation_coordInExtended (N : ℕ) (j : S.CoordinateIndex) :
    ApproxByTruncation N (uPrimeElem S i θ w₀ θ₀ U') (h.coordInExtended j) (mapToExtended S i θ w₀ θ₀ U' (coordSeries S i w₀ θ₀ j)) := by
  by_cases hj : j = i
  · subst hj
    have := approxByTruncation_polynomial N (uPrimeElem S j θ w₀ θ₀ U') (Polynomial.C (wZeroElem S j θ w₀ θ₀ U') +
      Polynomial.C (⟨boundaryScaleAt S j w₀, boundaryScaleAt_mem_extendedSubalgebra⟩ : extendedSubalgebra S j θ w₀ θ₀ U') * Polynomial.X)
    convert this using 1
    · apply Subtype.ext
      simp [coordInExtended, uPrimeElem, wZeroElem, h.ti]
    · rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_X]
      simp only [coordSeries, mapToExtended]
      rw [if_pos trivial]
      simp only [map_add, map_mul, PowerSeries.mapAlgHom_apply, PowerSeries.map_C, PowerSeries.map_X]
      congr 2
      apply Subtype.ext
      simp [pointCoords, wZeroElem, updateCoord_self]
  · have := approxByTruncation_polynomial N (uPrimeElem S i θ w₀ θ₀ U') (Polynomial.C (h.coordInExtended j))
    convert this using 1
    · simp
    · rw [Polynomial.coe_C]
      simp only [coordSeries, mapToExtended, if_neg hj, add_zero, PowerSeries.mapAlgHom_apply, PowerSeries.map_C]
      congr 1
      apply Subtype.ext
      simp [pointCoords, coordInExtended, updateCoord_of_ne S w₀ hj]

end TaylorHypotheses

end TaylorExpansion
end Desingularization.SemistableReduction.GoodCharts
