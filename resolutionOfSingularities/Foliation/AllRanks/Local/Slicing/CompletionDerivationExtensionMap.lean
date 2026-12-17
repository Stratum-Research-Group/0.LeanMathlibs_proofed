import Foliation.AllRanks.Local.Slicing.CompletionDerivationExtensionLie

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

section Comp

variable {P : SliceChoices D} {cmp : P.chart.R →+* ChartCompletion P.chart} {epsh : ChartCompletion P.chart →+* Ω} (heps : ∀ z, epsh (cmp z) = P.chart.toAmbient z)

include heps in
theorem isCompletionExtension_apply_phiB_of_mem_chartRing {θ : Derivation k E E} {Dd : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)}
    (h : IsCompletionExtension P cmp epsh θ Dd) (hθ : ∀ z ∈ chartLocalizationAtCentre P.chart, θ z ∈ chartLocalizationAtCentre P.chart) (z : P.chart.R) :
    Dd (chartLocalizationToLocalizedCompletion cmp epsh heps ⟨z, chart_le_Rtt P.chart z.2⟩) = chartLocalizationToLocalizedCompletion cmp epsh heps ⟨θ z, hθ _ (chart_le_Rtt P.chart z.2)⟩ := by
  obtain ⟨s, hs, hR, W, hW, he⟩ := h
  have hu := isUnit_toLocalizedCompletion_of_not_mem_ttI heps hs
  have e1 : chartLocalizationToLocalizedCompletion cmp epsh heps ⟨z, chart_le_Rtt P.chart z.2⟩ = toLocalizedCompletion P epsh (cmp z) := chartLocalizationToLocalizedCompletion_algebraMap cmp epsh heps z
  have hA : ((s : E) • θ) z ∈ P.chart.R := by rw [Derivation.smul_apply, smul_eq_mul]; exact hR z z.2
  have e2 : toLocalizedCompletion P epsh (cmp s) * chartLocalizationToLocalizedCompletion cmp epsh heps ⟨θ z, hθ _ (chart_le_Rtt P.chart z.2)⟩ =
      toLocalizedCompletion P epsh (cmp ⟨((s : E) • θ) z, hA⟩) := by
    have hx : (⟨(s : E), chart_le_Rtt P.chart s.2⟩ : chartLocalizationAtCentre P.chart) * ⟨θ z, hθ _ (chart_le_Rtt P.chart z.2)⟩ =
        ⟨(((s : E) • θ) z), chart_le_Rtt P.chart hA⟩ := Subtype.ext (by
          show (s : E) * θ z = ((s : E) • θ) z
          rw [Derivation.smul_apply, smul_eq_mul])
    have := congrArg (chartLocalizationToLocalizedCompletion cmp epsh heps) hx
    rw [map_mul, chartLocalizationToLocalizedCompletion_algebraMap] at this
    have h3 : chartLocalizationToLocalizedCompletion cmp epsh heps ⟨((s : E) • θ) z, chart_le_Rtt P.chart hA⟩ = chartToLocalizedCompletion cmp epsh ⟨_, hA⟩ :=
      chartLocalizationToLocalizedCompletion_algebraMap cmp epsh heps ⟨_, hA⟩
    exact this.trans h3
  rw [e1]
  apply (hu.mul_right_inj).mp
  rw [he, e2, hW z hA]

include heps in
theorem isCompletionExtension_apply_phiB {θ : Derivation k E E} {Dd : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)}
    (h : IsCompletionExtension P cmp epsh θ Dd) (hθ : ∀ z ∈ chartLocalizationAtCentre P.chart, θ z ∈ chartLocalizationAtCentre P.chart) (z : chartLocalizationAtCentre P.chart) :
    Dd (chartLocalizationToLocalizedCompletion cmp epsh heps z) = chartLocalizationToLocalizedCompletion cmp epsh heps ⟨θ z, hθ z z.2⟩ := by
  obtain ⟨a, b, hb, hab⟩ := (mem_Rtt_iff_div P.chart z).1 z.2
  have hb0 : ((b : P.chart.R) : E) ≠ 0 := coe_ne_zero_of_not_mem_prime P.chart.R P.chart.epsKernel (isPrime_ttI P.chart) hb
  set φ := chartLocalizationToLocalizedCompletion cmp epsh heps
  let bb : chartLocalizationAtCentre P.chart := ⟨b, chart_le_Rtt P.chart b.2⟩
  let aa : chartLocalizationAtCentre P.chart := ⟨a, chart_le_Rtt P.chart a.2⟩
  have hzb : z * bb = aa := Subtype.ext (by
    rw [Subalgebra.coe_mul, hab]; show (a : E) / b * b = a; field_simp)
  have hbu : IsUnit (φ bb) := by
    rw [show φ bb = toLocalizedCompletion P epsh (cmp b) from chartLocalizationToLocalizedCompletion_algebraMap cmp epsh heps b]; exact isUnit_toLocalizedCompletion_of_not_mem_ttI heps hb
  have hA := isCompletionExtension_apply_phiB_of_mem_chartRing heps h hθ a
  have hB := isCompletionExtension_apply_phiB_of_mem_chartRing heps h hθ b

  have hE : θ z * b + z * θ b = θ a := by
    have := congrArg θ (congrArg Subtype.val hzb)
    rw [Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at this
    rw [← this]; ring
  have hE' : (⟨θ z, hθ z z.2⟩ : chartLocalizationAtCentre P.chart) * bb + z * ⟨θ b, hθ _ (chart_le_Rtt P.chart b.2)⟩ =
      ⟨θ a, hθ _ (chart_le_Rtt P.chart a.2)⟩ := Subtype.ext (by
        rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul]; exact hE)
  have hφE := congrArg φ hE'
  rw [map_add, map_mul, map_mul] at hφE
  have hD := congrArg Dd (congrArg φ hzb)
  rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
  change Dd (φ aa) = _ at hA
  change Dd (φ bb) = _ at hB
  rw [hA, hB] at hD
  apply (hbu.mul_left_inj).mp
  linear_combination hD - hφE

end Comp

section Ext

variable (P : SliceChoices D) (cmp : P.chart.R →+* ChartCompletion P.chart) (epsh : ChartCompletion P.chart →+* Ω)

open Classical in

noncomputable def extendToLocalizedCompletion (δ : Derivation k (chartLocalizationAtCentre P.chart) (chartLocalizationAtCentre P.chart)) : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh) :=
  if h : ∃ Dd : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh), ∃ θ : Derivation k E E,
      (∀ z : chartLocalizationAtCentre P.chart, θ z = (δ z : E)) ∧ IsCompletionExtension P cmp epsh θ Dd then h.choose else 0

variable {P cmp epsh} {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hc : IsCompletionMap P.chart cmp) (heps : ∀ z, epsh (cmp z) = P.chart.toAmbient z)

include hP hc heps in
theorem extendToLocalizedCompletion_eq {δ : Derivation k (chartLocalizationAtCentre P.chart) (chartLocalizationAtCentre P.chart)} {θ : Derivation k E E} (hθ : ∀ z : chartLocalizationAtCentre P.chart, θ z = (δ z : E))
    {Dd : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)} (h : IsCompletionExtension P cmp epsh θ Dd) : extendToLocalizedCompletion P cmp epsh δ = Dd := by
  have hex : ∃ Dd : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh), ∃ θ : Derivation k E E,
      (∀ z : chartLocalizationAtCentre P.chart, θ z = (δ z : E)) ∧ IsCompletionExtension P cmp epsh θ Dd := ⟨Dd, θ, hθ, h⟩
  rw [extendToLocalizedCompletion, dif_pos hex]
  obtain ⟨θ', hθ', h'⟩ := hex.choose_spec
  exact isCompletionExtension_unique hP hc heps (fun z hz => by
    rw [hθ' ⟨z, chart_le_Rtt P.chart hz⟩, hθ ⟨z, chart_le_Rtt P.chart hz⟩]) h' h

end Ext

end Foliation.AllRanks.Local.Slicing
