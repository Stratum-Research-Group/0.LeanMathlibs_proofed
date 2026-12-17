import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialUniformizationOfParams
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace CastChart
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L L' : IntermediateField k Ω}

def castExpansionMap (h : L = L') (A : FormalFlow L) : FormalFlow L' := h ▸ A

def castChart (h : L = L') (C : ValuationChart (normValuation Ω) L) : ValuationChart (normValuation Ω) L' := h ▸ C

theorem castExpansionMap_radiusBound (h : L = L') (A : FormalFlow L) : (castExpansionMap h A).cap = A.cap := by
  subst h
  rfl

theorem castExpansionMap_radius (h : L = L') (A : FormalFlow L) : (castExpansionMap h A).radius = A.radius := by
  subst h
  rfl

theorem castExpansionMap_axisRing (h : L = L') (A : FormalFlow L) : (castExpansionMap h A).Sg = A.Sg := by
  subst h
  rfl

theorem castExpansionMap_coeff (h : L = L') (A : FormalFlow L) (f : L) (f' : L') (hf : (f : Ω) = f') (e : ℕ) :
    (castExpansionMap h A).coeff e f' = A.coeff e f := by
  subst h
  have hff : f = f' := Subtype.ext hf
  subst hff
  rfl

theorem castExpansionMap_toPowerSeries_eq_C (h : L = L') (A : FormalFlow L) (f : L) (f' : L') (hf : (f : Ω) = f')
    (hA : A.τ f = PowerSeries.C f) : (castExpansionMap h A).τ f' = PowerSeries.C f' := by
  subst h
  have hff : f = f' := Subtype.ext hf
  subst hff
  exact hA

theorem castChart_ring (h : L = L') (C : ValuationChart (normValuation Ω) L) : (castChart h C).R = C.R := by
  subst h
  rfl

theorem castChart_hasMonomialDenominatorsOver_iff (h : L = L') (C : ValuationChart (normValuation Ω) L) (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) :
    (castChart h C).HasMonomialDenominatorsOver B ↔ C.HasMonomialDenominatorsOver B := by
  subst h
  rfl

theorem castChart_isAdaptedMonomial_iff (h : L = L') (C : ValuationChart (normValuation Ω) L) (ψ : Ω) : (castChart h C).IsAdaptedMonomial ψ ↔ C.IsAdaptedMonomial ψ := by
  subst h
  rfl

theorem isStableUnder_castChart_iff (h : L = L') (C : ValuationChart (normValuation Ω) L) {N : ℕ} (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω) :
    IsStableUnder (castChart h C) a g ↔ IsStableUnder C a g := by
  subst h
  rfl

theorem flowCoeffsIntegral_castExpansionMap_iff (h : L = L') (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω) :
    FlowCoeffsIntegral (castExpansionMap h A) (castChart h C) z ↔ FlowCoeffsIntegral A C z := by
  subst h
  rfl

theorem hasUnitFlowCoeff_castExpansionMap_iff (h : L = L') (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω) :
    HasUnitFlowCoeff (castExpansionMap h A) (castChart h C) z ↔ HasUnitFlowCoeff A C z := by
  subst h
  rfl

end CastChart
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
