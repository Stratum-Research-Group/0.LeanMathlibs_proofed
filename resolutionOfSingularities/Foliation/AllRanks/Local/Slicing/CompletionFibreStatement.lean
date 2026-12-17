import Foliation.AllRanks.Local.Slicing.CompletionDerivationExtensionMap

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

instance isLocalRing_Rtt {E : Type u} [Field E] [Algebra k E] {D : UniformizationData k Ω E} (C : RationalChart D) :
    IsLocalRing (chartLocalizationAtCentre C) :=
  isLocalRing_localizationAt C.R C.epsKernel (isPrime_ttI C)

def ClosedFibreOfCompletionRegular : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ →
    ∀ (cmp : P.chart.R →+* ChartCompletion P.chart), IsCompletionMap P.chart cmp → ∀ (epsh : ChartCompletion P.chart →+* Ω) (heps : P.IsContinuousPointExtension cmp epsh),
      letI := (chartLocalizationToLocalizedCompletion cmp epsh heps.1).toAlgebra
      IsRegularLocalRing (localizedCompletion P.chart epsh ⧸ (maximalIdeal (chartLocalizationAtCentre P.chart)).map (algebraMap (chartLocalizationAtCentre P.chart) (localizedCompletion P.chart epsh)))

end Foliation.AllRanks.Local.Slicing
