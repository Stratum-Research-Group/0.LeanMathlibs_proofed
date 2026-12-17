import Foliation.AllRanks.Local.Slicing.CompletionContinuity

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

section TT

variable (P : SliceChoices D) {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {cmp : P.chart.R →+* ChartCompletion P.chart} (hc : IsCompletionMap P.chart cmp)
  {epsh : ChartCompletion P.chart →+* Ω} (heps : ∀ z, epsh (cmp z) = P.chart.toAmbient z) {sb : Fin D.numBoundary → chartLocalizationAtCentre P.chart}
  (hsb : ∀ i, (sb i : E) = P.chart.boundaryParam i)

include hsb in

theorem exists_derivation_lift_of_mem_logFoliationOn {V : Derivation k (chartLocalizationAtCentre P.chart) (chartLocalizationAtCentre P.chart)} (hV : V ∈ logFoliationOn D.K D.F (chartLocalizationAtCentre P.chart) sb) :
    ∃ θ ∈ extendedFoliation D.K D.F, (∀ z : chartLocalizationAtCentre P.chart, θ z = (V z : E)) ∧ (∀ z ∈ chartLocalizationAtCentre P.chart, θ z ∈ chartLocalizationAtCentre P.chart) ∧
      ∀ i, ∃ w ∈ chartLocalizationAtCentre P.chart, θ (P.chart.sigmaE i) = P.chart.sigmaE i * w := by
  obtain ⟨hlog, θ, hθ, hθV⟩ := hV
  refine ⟨θ, hθ, hθV, fun z hz => ?_, fun i => ?_⟩
  · rw [hθV ⟨z, hz⟩]; exact (V ⟨z, hz⟩).2
  · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (hlog i)
    refine ⟨w, w.2, ?_⟩
    have e : P.chart.sigmaE i = (sb i : E) := (hsb i).symm
    rw [e, hθV (sb i), ← hw, Subalgebra.coe_mul, mul_comm]

include hP hc heps in
theorem isCompletionExtension_extendToLocalizedCompletion {V : Derivation k (chartLocalizationAtCentre P.chart) (chartLocalizationAtCentre P.chart)} {θ : Derivation k E E} (hθV : ∀ z : chartLocalizationAtCentre P.chart, θ z = (V z : E))
    (hθ : ∀ z ∈ chartLocalizationAtCentre P.chart, θ z ∈ chartLocalizationAtCentre P.chart) : IsCompletionExtension P cmp epsh θ (extendToLocalizedCompletion P cmp epsh V) := by
  obtain ⟨s, hs, hR⟩ := exists_denominator_derivation_Rtt P hP hθ
  obtain ⟨Dd, hD⟩ := exists_isCompletionExtension hP hc heps hs hR
  rw [extendToLocalizedCompletion_eq hP hc heps hθV hD]
  exact hD

include hP hc heps hsb in
theorem isDerivationExtension_logFoliationOn_extendToLocalizedCompletion : letI := (chartLocalizationToLocalizedCompletion cmp epsh heps).toAlgebra
    GoodLocus.IsDerivationExtension (logFoliationOn D.K D.F (chartLocalizationAtCentre P.chart) sb) (extendToLocalizedCompletion P cmp epsh) := by
  letI := (chartLocalizationToLocalizedCompletion cmp epsh heps).toAlgebra
  have spec : ∀ V ∈ logFoliationOn D.K D.F (chartLocalizationAtCentre P.chart) sb, ∃ θ : Derivation k E E, (∀ z : chartLocalizationAtCentre P.chart, θ z = (V z : E)) ∧
      (∀ z ∈ chartLocalizationAtCentre P.chart, θ z ∈ chartLocalizationAtCentre P.chart) ∧ IsCompletionExtension P cmp epsh θ (extendToLocalizedCompletion P cmp epsh V) := by
    intro V hV
    obtain ⟨θ, -, hθV, hθ, -⟩ := exists_derivation_lift_of_mem_logFoliationOn P hsb hV
    exact ⟨θ, hθV, hθ, isCompletionExtension_extendToLocalizedCompletion P hP hc heps hθV hθ⟩
  refine ⟨fun X hX Y hY => ?_, fun a X hX => ?_, fun X hX f => ?_, fun X hX Y hY => ?_⟩
  · obtain ⟨θ, hθV, -, hX'⟩ := spec X hX
    obtain ⟨η, hηV, -, hY'⟩ := spec Y hY
    exact extendToLocalizedCompletion_eq hP hc heps (fun z => by rw [Derivation.add_apply, hθV, hηV]; rfl) (isCompletionExtension_add hc heps hX' hY')
  · obtain ⟨θ, hθV, -, hX'⟩ := spec X hX
    exact extendToLocalizedCompletion_eq hP hc heps (fun z => by rw [Derivation.smul_apply, smul_eq_mul, hθV]; rfl)
      (isCompletionExtension_smul hc heps hX' a)
  · obtain ⟨θ, hθV, hθ, hX'⟩ := spec X hX
    have := isCompletionExtension_apply_phiB heps hX' hθ f
    show extendToLocalizedCompletion P cmp epsh X (chartLocalizationToLocalizedCompletion cmp epsh heps f) = chartLocalizationToLocalizedCompletion cmp epsh heps (X f)
    rw [this]
    congr 1
    exact Subtype.ext (hθV f)
  · obtain ⟨θ, hθV, hθ, hX'⟩ := spec X hX
    obtain ⟨η, hηV, hη, hY'⟩ := spec Y hY
    refine extendToLocalizedCompletion_eq hP hc heps (fun z => ?_) (isCompletionExtension_lie hX' hY')
    rw [Derivation.commutator_apply, Derivation.commutator_apply, hηV z, hθV z]
    have e1 : θ ((Y z : chartLocalizationAtCentre P.chart) : E) = ((X (Y z) : chartLocalizationAtCentre P.chart) : E) := hθV (Y z)
    have e2 : η ((X z : chartLocalizationAtCentre P.chart) : E) = ((Y (X z) : chartLocalizationAtCentre P.chart) : E) := hηV (X z)
    rw [e1, e2, Subalgebra.coe_sub]

include hP hc heps hsb in
theorem extensionMapsIntoMaximalIdeal_logFoliationOn_extendToLocalizedCompletion : letI := (chartLocalizationToLocalizedCompletion cmp epsh heps).toAlgebra
    GoodLocus.ExtensionMapsIntoMaximalIdeal (logFoliationOn D.K D.F (chartLocalizationAtCentre P.chart) sb) (extendToLocalizedCompletion P cmp epsh) := by
  letI := (chartLocalizationToLocalizedCompletion cmp epsh heps).toAlgebra
  intro X hX hXm g
  obtain ⟨θ, -, hθV, hθ, -⟩ := exists_derivation_lift_of_mem_logFoliationOn P hsb hX
  have hm : ∀ z : chartLocalizationAtCentre P.chart, (⟨θ z, hθ z z.2⟩ : chartLocalizationAtCentre P.chart) ∈ maximalIdeal (chartLocalizationAtCentre P.chart) := fun z => by
    have e : (⟨θ z, hθ z z.2⟩ : chartLocalizationAtCentre P.chart) = X z := Subtype.ext (hθV z)
    rw [e]; exact hXm z
  exact isCompletionExtension_apply_mem_maximalIdeal_map P hP hc heps hθ hm (isCompletionExtension_extendToLocalizedCompletion P hP hc heps hθV hθ) g

include hP hsb in
theorem lie_mem_logFoliationOn_Rtt : ∀ X ∈ logFoliationOn D.K D.F (chartLocalizationAtCentre P.chart) sb, ∀ Y ∈ logFoliationOn D.K D.F (chartLocalizationAtCentre P.chart) sb,
    ⁅X, Y⁆ ∈ logFoliationOn D.K D.F (chartLocalizationAtCentre P.chart) sb := by
  intro X hX Y hY
  obtain ⟨θ, hθF, hθV, hθ, hθσ⟩ := exists_derivation_lift_of_mem_logFoliationOn P hsb hX
  obtain ⟨η, hηF, hηV, hη, hησ⟩ := exists_derivation_lift_of_mem_logFoliationOn P hsb hY
  refine ⟨fun i => ?_, ⁅θ, η⁆, lie_mem_extendedFoliation hP.1.satisfiesConditionsWithoutDensity.F_lie_closed hθF hηF, fun s => ?_⟩
  · obtain ⟨w, hw, hw'⟩ := hθσ i
    obtain ⟨w', hw2, hw2'⟩ := hησ i
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨θ w' - η w, (chartLocalizationAtCentre P.chart).sub_mem (hθ _ hw2) (hη _ hw)⟩, Subtype.ext ?_⟩
    have hs : ((sb i : chartLocalizationAtCentre P.chart) : E) = P.chart.sigmaE i := hsb i
    have e1 : ((X (Y (sb i)) : chartLocalizationAtCentre P.chart) : E) = θ (η (P.chart.sigmaE i)) := by rw [← hs, hηV (sb i), hθV (Y (sb i))]
    have e2 : ((Y (X (sb i)) : chartLocalizationAtCentre P.chart) : E) = η (θ (P.chart.sigmaE i)) := by rw [← hs, hθV (sb i), hηV (X (sb i))]
    rw [Subalgebra.coe_mul, Derivation.commutator_apply, Subalgebra.coe_sub, e1, e2, hs, hw2', hw',
      Derivation.leibniz, Derivation.leibniz, hw', hw2', smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  · rw [Derivation.commutator_apply, Derivation.commutator_apply, hηV s, hθV (Y s), hθV s, hηV (X s),
      Subalgebra.coe_sub]

end TT

end Foliation.AllRanks.Local.Slicing
