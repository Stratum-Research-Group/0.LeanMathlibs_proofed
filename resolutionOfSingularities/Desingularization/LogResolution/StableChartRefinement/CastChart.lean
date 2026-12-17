import Desingularization.LogResolution.StableChartRefinement.AdjoinTupleRecursion
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartCast
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {L L' : IntermediateField k Ω}

def castExpansion (h : L = L') (A : FormalFlow L) : FormalFlow L' := h ▸ A

def castChart (h : L = L') (C : ValuationChart (normValuation Ω) L) : ValuationChart (normValuation Ω) L' := h ▸ C

theorem castFlow_cap (h : L = L') (A : FormalFlow L) : (castExpansion h A).cap = A.cap := by
  subst h
  rfl

theorem castFlow_radius (h : L = L') (A : FormalFlow L) : (castExpansion h A).radius = A.radius := by
  subst h
  rfl

theorem castFlow_localSubalgebra (h : L = L') (A : FormalFlow L) : (castExpansion h A).Sg = A.Sg := by
  subst h
  rfl

theorem castFlow_coeff (h : L = L') (A : FormalFlow L) (f : L) (f' : L') (hf : (f : Ω) = f') (e : ℕ) :
    (castExpansion h A).coeff e f' = A.coeff e f := by
  subst h
  have hff : f = f' := Subtype.ext hf
  subst hff
  rfl

theorem castFlow_expansion_eq_C (h : L = L') (A : FormalFlow L) (f : L) (f' : L') (hf : (f : Ω) = f')
    (hA : A.τ f = PowerSeries.C f) : (castExpansion h A).τ f' = PowerSeries.C f' := by
  subst h
  have hff : f = f' := Subtype.ext hf
  subst hff
  exact hA

theorem castChart_centerRing (h : L = L') (C : ValuationChart (normValuation Ω) L) : (castChart h C).R = C.R := by
  subst h
  rfl

theorem castChart_denOver_iff (h : L = L') (C : ValuationChart (normValuation Ω) L) (B : Subalgebra k Ω) :
    (castChart h C).HasMonomialDenominators B ↔ C.HasMonomialDenominators B := by
  subst h
  rfl

theorem isAdaptedMonomial_castChart_iff (h : L = L') (C : ValuationChart (normValuation Ω) L) (ψ : Ω) :
    (castChart h C).IsAdaptedMonomial ψ ↔ C.IsAdaptedMonomial ψ := by
  subst h
  rfl

theorem castChart_stableAt_iff (h : L = L') (C : ValuationChart (normValuation Ω) L) {N : ℕ} (a : Fin N → Ω)
    (g : Ω ≃ₐ[k] Ω) :
    IsStableAt κg (castChart h C) a g ↔ IsStableAt κg C a g := by
  subst h
  rfl

theorem ringAlpha_castFlow_castChart_iff (h : L = L') (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω) :
    ScaledCoeffsIntegral (castExpansion h A) (castChart h C) z ↔ ScaledCoeffsIntegral A C z := by
  subst h
  rfl

theorem ringBeta_castFlow_castChart_iff (h : L = L') (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω) :
    ExistsScaledCoeffUnit (castExpansion h A) (castChart h C) z ↔ ExistsScaledCoeffUnit A C z := by
  subst h
  rfl

end ChartCast
end Desingularization.LogResolution.PushedBall
