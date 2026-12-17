import Desingularization.SemistableReduction.StableCharts.AdjoinTupleInduction
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ChartCast
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L L' : IntermediateField k Ω}

def castCoordinate (h : L = L') (A : FormalFlow L) : FormalFlow L' := h ▸ A

def castChart (h : L = L') (C : MonomialChart (normValuation Ω) L) : MonomialChart (normValuation Ω) L' := h ▸ C

theorem radiusBound_castCoordinate (h : L = L') (A : FormalFlow L) : (castCoordinate h A).cap = A.cap := by
  subst h
  rfl

theorem radius_castCoordinate (h : L = L') (A : FormalFlow L) : (castCoordinate h A).radius = A.radius := by
  subst h
  rfl

theorem localSubalgebra_castCoordinate (h : L = L') (A : FormalFlow L) : (castCoordinate h A).Sg = A.Sg := by
  subst h
  rfl

theorem coeff_castCoordinate (h : L = L') (A : FormalFlow L) (f : L) (f' : L') (hf : (f : Ω) = f') (e : ℕ) :
    (castCoordinate h A).coeff e f' = A.coeff e f := by
  subst h
  obtain rfl : f = f' := Subtype.ext hf
  rfl

theorem castCoordinate_toPowerSeries_eq_C (h : L = L') (A : FormalFlow L) (f : L) (f' : L') (hf : (f : Ω) = f')
    (hA : A.τ f = PowerSeries.C f) : (castCoordinate h A).τ f' = PowerSeries.C f' := by
  subst h
  obtain rfl : f = f' := Subtype.ext hf
  exact hA

theorem localRing_castChart (h : L = L') (C : MonomialChart (normValuation Ω) L) : (castChart h C).R = C.R := by
  subst h
  rfl

theorem hasMonomialDenominatorsOver_castChart_iff (h : L = L') (C : MonomialChart (normValuation Ω) L) (B : Subalgebra k Ω) :
    (castChart h C).HasMonomialDenominatorsOver B ↔ C.HasMonomialDenominatorsOver B := by
  subst h
  rfl

theorem isAdaptedMonomial_castChart_iff (h : L = L') (C : MonomialChart (normValuation Ω) L) (ψ : Ω) :
    (castChart h C).IsAdaptedMonomial ψ ↔ C.IsAdaptedMonomial ψ := by
  subst h
  rfl

theorem stableAt_castChart_iff (h : L = L') (C : MonomialChart (normValuation Ω) L) {N : ℕ} (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω) :
    StableAt (castChart h C) a g ↔ StableAt C a g := by
  subst h
  rfl

theorem scaledCoeffsInChart_cast_iff (h : L = L') (A : FormalFlow L) (C : MonomialChart (normValuation Ω) L) (z : Ω) :
    ScaledCoeffsInChart (castCoordinate h A) (castChart h C) z ↔ ScaledCoeffsInChart A C z := by
  subst h
  rfl

theorem hasUnitScaledCoeff_cast_iff (h : L = L') (A : FormalFlow L) (C : MonomialChart (normValuation Ω) L) (z : Ω) :
    HasUnitScaledCoeff (castCoordinate h A) (castChart h C) z ↔ HasUnitScaledCoeff A C z := by
  subst h
  rfl

end ChartCast
end Desingularization.SemistableReduction.FormalFlows
