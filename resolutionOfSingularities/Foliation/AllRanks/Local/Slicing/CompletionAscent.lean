import Foliation.AllRanks.Local.Slicing.CompletionTangentExtension
import Foliation.AllRanks.Local.Slicing.EnlargementGGTransferAtLocalization

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

section Eq

variable (P : SliceChoices D) {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {cmp : P.chart.R →+* ChartCompletion P.chart} (hc : IsCompletionMap P.chart cmp)
  {epsh : ChartCompletion P.chart →+* Ω} (heps : ∀ z, epsh (cmp z) = P.chart.toAmbient z) {sb : Fin D.numBoundary → chartLocalizationAtCentre P.chart}
  (hsb : ∀ i, (sb i : E) = P.chart.boundaryParam i)

include hP hc heps hsb in
theorem localizedCompletedLogDerivations_le_span_image_extendToLocalizedCompletion : localizedCompletedLogDerivations P cmp epsh ≤
    Submodule.span (localizedCompletion P.chart epsh) (extendToLocalizedCompletion P cmp epsh '' (logFoliationOn D.K D.F (chartLocalizationAtCentre P.chart) sb : Set (Derivation k (chartLocalizationAtCentre P.chart) (chartLocalizationAtCentre P.chart)))) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨θ, hθ, θh, hθh, rfl⟩
  have hθR : ∀ z ∈ P.chart.R, θ z ∈ P.chart.R := hθ.2.1
  have hθO : ∀ z ∈ chartLocalizationAtCentre P.chart, θ z ∈ chartLocalizationAtCentre P.chart :=
    derivation_mapsTo_localizationAt (isPrime_ttI P.chart) θ (fun z hz => chart_le_Rtt P.chart (hθR z hz))
  let V : Derivation k (chartLocalizationAtCentre P.chart) (chartLocalizationAtCentre P.chart) := derivationRestrict (chartLocalizationAtCentre P.chart) θ hθO
  have hV : V ∈ logFoliationOn D.K D.F (chartLocalizationAtCentre P.chart) sb := by
    refine ⟨fun i => ?_, θ, hθ.1, fun s => rfl⟩
    obtain ⟨w, hw, he⟩ := hθ.2.2 (.inr i)
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨w, chart_le_Rtt P.chart hw⟩, Subtype.ext ?_⟩
    show w * (sb i : E) = θ (sb i)
    rw [hsb i]
    have : chartBoundary P.chart (.inr i) = ((P.chart.boundaryParam i : P.chart.R) : E) := rfl
    rw [this] at he
    rw [he, mul_comm]
  have hext : extendToLocalizedCompletion P cmp epsh V = localizedDerivation (RingHom.ker epsh) θh :=
    extendToLocalizedCompletion_eq hP hc heps (fun z => rfl) (isCompletionExtension_localizedDerivation_of_mapsTo hP hc heps hθR hθh)
  exact Submodule.subset_span ⟨V, hV, hext⟩

include hP hc heps hsb in
theorem span_image_extendToLocalizedCompletion_le_localizedCompletedLogDerivations :
    Submodule.span (localizedCompletion P.chart epsh) (extendToLocalizedCompletion P cmp epsh '' (logFoliationOn D.K D.F (chartLocalizationAtCentre P.chart) sb : Set (Derivation k (chartLocalizationAtCentre P.chart) (chartLocalizationAtCentre P.chart))))
      ≤ localizedCompletedLogDerivations P cmp epsh := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨V, hV, rfl⟩
  obtain ⟨θ, hθF, hθV, hθ, hθσ⟩ := exists_derivation_lift_of_mem_logFoliationOn P hsb hV
  obtain ⟨s, hs, hLam⟩ := exists_denominator_isLogDerivation_Rtt P hP hθ hθσ
  have hR : ∀ z ∈ P.chart.R, (s : E) * θ z ∈ P.chart.R := fun z hz => by
    have := hLam.1 z hz; rwa [Derivation.smul_apply, smul_eq_mul] at this
  have hsR : ∀ z ∈ P.chart.R, ((s : E) • θ) z ∈ P.chart.R := hLam.1
  obtain ⟨W, hW⟩ := exists_isCompletionDerivationExtension_of_mapsTo_chartRing P hP hc hsR
  have hu := isUnit_toLocalizedCompletion_of_not_mem_ttI heps hs
  have hD : IsCompletionExtension P cmp epsh θ ((↑hu.unit⁻¹ : localizedCompletion P.chart epsh) • localizedDerivation (RingHom.ker epsh) W) := by
    refine ⟨s, hs, hR, W, hW, fun f => ?_⟩
    rw [Derivation.smul_apply, smul_eq_mul, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
    exact localizedDerivation_algebraMap _ W f
  rw [extendToLocalizedCompletion_eq hP hc heps hθV hD]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(s : E) • θ, ⟨Submodule.smul_mem _ _ hθF, hLam⟩, W, hW, rfl⟩)

end Eq

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem completedLogDerivationsFreeStronglyGood_of_closedFibreOfCompletionRegular (hFib : ClosedFibreOfCompletionRegular k Ω) : CompletedLogDerivationsFreeStronglyGood k Ω := by
  intro n ρ E _ _ D P hP hGG cmp hc epsh heps
  obtain ⟨sb, hsb, hloc, hfree, hfin, hSG⟩ := hGG
  have heps1 := heps.1
  letI := (chartLocalizationToLocalizedCompletion cmp epsh heps1).toAlgebra
  haveI : IsScalarTower k (chartLocalizationAtCentre P.chart) (localizedCompletion P.chart epsh) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [RingHom.algebraMap_toAlgebra]
    have hk := hP.1.isOfRationalType.1.isHenselizationAtOrigin.1
    have e : algebraMap k (chartLocalizationAtCentre P.chart) c = ⟨((algebraMap k P.chart.R c : P.chart.R) : E), chart_le_Rtt P.chart (algebraMap k P.chart.R c).2⟩ :=
      rfl
    rw [e, chartLocalizationToLocalizedCompletion_algebraMap, chartToLocalizedCompletion_apply, isCompletionMap_map_algebraMap hc hk, ← IsScalarTower.algebraMap_apply]
  haveI : IsRegularLocalRing (chartLocalizationAtCentre P.chart) := isRegularLocalRing_Rtt P.chart hP.1.isOfRationalType.1.isHenselizationAtOrigin
  haveI : IsLocalHom (algebraMap (chartLocalizationAtCentre P.chart) (localizedCompletion P.chart epsh)) := isLocalHom_chartLocalizationToLocalizedCompletion cmp epsh heps1
  haveI : Module.Flat (chartLocalizationAtCentre P.chart) (localizedCompletion P.chart epsh) := flat_chartLocalizationToLocalizedCompletion cmp epsh hP.1.isOfRationalType.1.isHenselizationAtOrigin hc heps1
  have hF := hFib n ρ E D P hP cmp hc epsh heps
  haveI := hfree
  haveI := hfin
  have hIsExt := isDerivationExtension_logFoliationOn_extendToLocalizedCompletion P hP hc heps1 hsb
  have hinv := lie_mem_logFoliationOn_Rtt P hP hsb
  have hH := extensionMapsIntoMaximalIdeal_logFoliationOn_extendToLocalizedCompletion P hP hc heps1 hsb
  let Z := Module.finBasis (chartLocalizationAtCentre P.chart) (logFoliationOn D.K D.F (chartLocalizationAtCentre P.chart) sb)
  obtain ⟨hli, hspan, -⟩ := GoodLocus.extendedDerivations_free_involutive k (chartLocalizationAtCentre P.chart) (localizedCompletion P.chart epsh) _ _ Z (extendToLocalizedCompletion P cmp epsh) hIsExt hinv
  have hSGiff := GoodLocus.isStronglyGood_extendedDerivations_iff_of_flat_regularFibre k (chartLocalizationAtCentre P.chart) (localizedCompletion P.chart epsh) hF _ hfree hfin hinv (extendToLocalizedCompletion P cmp epsh) hIsExt hH
  have heq : localizedCompletedLogDerivations P cmp epsh = GoodLocus.extendedDerivations (logFoliationOn D.K D.F (chartLocalizationAtCentre P.chart) sb) (extendToLocalizedCompletion P cmp epsh) :=
    le_antisymm (localizedCompletedLogDerivations_le_span_image_extendToLocalizedCompletion P hP hc heps1 hsb) (span_image_extendToLocalizedCompletion_le_localizedCompletedLogDerivations P hP hc heps1 hsb)
  rw [heq]
  let bb := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)
  exact ⟨Module.Free.of_basis bb, Module.Finite.of_basis bb, hSGiff.mpr hSG⟩

end Foliation.AllRanks.Local.Slicing
