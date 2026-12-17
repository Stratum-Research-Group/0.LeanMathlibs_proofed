import Foliation.AllRanks.Local.Slicing.CompletionFibreStatement
import Foliation.AllRanks.Local.Slicing.DualDerivationsIndEtale
import Foliation.AllRanks.Local.Slicing.SliceSaturation

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

theorem closedFibreOfCompletionRegular (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    ClosedFibreOfCompletionRegular k Ω := by
  intro n ρ E _ _ D P hP cmp hc epsh heps
  have h1 := hP.2.2.1
  have h1R := hP.2.2.2.1
  obtain ⟨hreg, -⟩ := h1.2.2.2.2.2.2.2.1
  have : IsRegularLocalRing (scaledBoundaryNormalization P.chart P.boundaryScale) := hreg
  have := scaledBoundaryNormalization_essFiniteType P hP
  have hind : IsLocalIndEtaleOver (scaledBoundaryNormalization P.chart P.boundaryScale) P.chart.R := h1R.2.2.1
  have hle : scaledBoundaryNormalization P.chart P.boundaryScale ≤ P.chart.R := hind.1
  have hq : (primeBelow hle P.chart.epsKernel).IsPrime := Ideal.comap_isPrime _ _
  have hind' : IsLocalIndEtaleOver (localizationAt (scaledBoundaryNormalization P.chart P.boundaryScale) (primeBelow hle P.chart.epsKernel)) (chartLocalizationAtCentre P.chart) :=
    isLocalIndEtaleOver_localizationAt_primeBelow hle hind P.chart.epsKernel (isPrime_ttI P.chart)
  have : IsRegularLocalRing (localizationAt (scaledBoundaryNormalization P.chart P.boundaryScale) (primeBelow hle P.chart.epsKernel)) :=
    isRegularLocalRing_localizationAt _ _ hq
  have : Algebra.EssFiniteType k (localizationAt (scaledBoundaryNormalization P.chart P.boundaryScale) (primeBelow hle P.chart.epsKernel)) :=
    essFiniteType_localizationAt _ _ hq
  have := hP.1.satisfiesConditionsWithoutDensity.isAlgebraic
  have hfr : ∀ x ∈ D.K, ∃ a ∈ localizationAt (scaledBoundaryNormalization P.chart P.boundaryScale) (primeBelow hle P.chart.epsKernel),
      ∃ b ∈ localizationAt (scaledBoundaryNormalization P.chart P.boundaryScale) (primeBelow hle P.chart.epsKernel), b ≠ 0 ∧ x = a / b := fun x hx => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_div_scaledBoundaryNormalization_of_mem_K P hP x hx
    exact ⟨a, le_localizationAt _ _ hq ha, b, le_localizationAt _ _ hq hb, hb0, rfl⟩
  obtain ⟨m, y, θ, -, hspanT, hθT, hθy⟩ := exists_dual_derivations_of_indEtale D.K hind' hfr
  have hex : ∀ i, ∃ Dd, IsCompletionExtension P cmp epsh (θ i) Dd := fun i => by
    obtain ⟨s, hs, hR⟩ := exists_denominator_derivation_Rtt P hP (hθT i)
    exact exists_isCompletionExtension hP hc heps.1 hs hR
  choose Dd hDd using hex
  let _ := (chartLocalizationToLocalizedCompletion cmp epsh heps.1).toAlgebra
  have : IsLocalHom (algebraMap (chartLocalizationAtCentre P.chart) (localizedCompletion P.chart epsh)) := isLocalHom_chartLocalizationToLocalizedCompletion cmp epsh heps.1
  refine isRegularLocalRing_fibre_of_dual_derivations (k := k) m (fun j => (⟨(y j : E), hind'.1 (y j).2⟩ : chartLocalizationAtCentre P.chart)) hspanT Dd
    (fun i j => ?_)
  show Dd i (chartLocalizationToLocalizedCompletion cmp epsh heps.1 _) = _
  rw [isCompletionExtension_apply_phiB heps.1 (hDd i) (hθT i)]
  have e : (⟨θ i (y j : E), hθT i _ (hind'.1 (y j).2)⟩ : chartLocalizationAtCentre P.chart) = if i = j then 1 else 0 := by
    apply Subtype.ext
    show θ i (y j : E) = ((if i = j then 1 else 0 : chartLocalizationAtCentre P.chart) : E)
    rw [hθy i j]
    split_ifs <;> rfl
  rw [e]
  split_ifs
  · exact map_one _
  · exact map_zero _

end Foliation.AllRanks.Local.Slicing
