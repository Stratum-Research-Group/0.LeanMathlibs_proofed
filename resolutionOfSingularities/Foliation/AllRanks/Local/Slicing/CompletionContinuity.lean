import Foliation.AllRanks.Local.Slicing.CompletionFibreStatement

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

section Krull

variable {κ : Type u} [Field κ] {V : Type} [Fintype V]

theorem mem_of_forall_sub_mem_maximalIdeal_pow_mvPowerSeries (J : Ideal (MvPowerSeries V κ)) (x : MvPowerSeries V κ)
    (h : ∀ N : ℕ, ∃ w ∈ J, x - w ∈ maximalIdeal (MvPowerSeries V κ) ^ N) : x ∈ J := by
  haveI : IsRegularLocalRing (MvPowerSeries V κ) := (CodimOne.PowerSeries.mvPowerSeriesIsRegularLocal κ V).1
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := MvPowerSeries V κ)
    (M := MvPowerSeries V κ ⧸ J) (maximalIdeal (MvPowerSeries V κ)) (maximalIdeal.isMaximal _).ne_top
  have hx : (Ideal.Quotient.mk J x : MvPowerSeries V κ ⧸ J) ∈
      (⨅ i : ℕ, (maximalIdeal (MvPowerSeries V κ)) ^ i • ⊤ : Submodule (MvPowerSeries V κ) (MvPowerSeries V κ ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro N
    obtain ⟨w, hw, hxw⟩ := h N
    have e : Ideal.Quotient.mk J x = (x - w) • Ideal.Quotient.mk J 1 := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_one, Ideal.Quotient.eq]
      simp [hw]
    rw [e]
    exact Submodule.smul_mem_smul hxw Submodule.mem_top
  rw [hK, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hx
  exact hx

end Krull

section CondH

variable (P : SliceChoices D) {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {cmp : P.chart.R →+* ChartCompletion P.chart} (hc : IsCompletionMap P.chart cmp)
  {epsh : ChartCompletion P.chart →+* Ω} (heps : ∀ z, epsh (cmp z) = P.chart.toAmbient z)

include hP hc heps in
theorem isCompletionExtension_apply_mem_maximalIdeal_map {θ : Derivation k E E} (hθ : ∀ z ∈ chartLocalizationAtCentre P.chart, θ z ∈ chartLocalizationAtCentre P.chart)
    (hm : ∀ z : chartLocalizationAtCentre P.chart, (⟨θ z, hθ z z.2⟩ : chartLocalizationAtCentre P.chart) ∈ maximalIdeal (chartLocalizationAtCentre P.chart))
    {Dd : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)} (h : IsCompletionExtension P cmp epsh θ Dd) :
    ∀ g : localizedCompletion P.chart epsh, Dd g ∈ (maximalIdeal (chartLocalizationAtCentre P.chart)).map (chartLocalizationToLocalizedCompletion cmp epsh heps) := by
  obtain ⟨s, hs, hR, W, hW, he⟩ := h
  letI := algebraChartLocalization P.chart
  haveI hL : IsLocalization.AtPrime (chartLocalizationAtCentre P.chart) P.chart.epsKernel := isLocalization_Rtt P.chart
  haveI : IsLocalization.AtPrime (localizedCompletion P.chart epsh) (RingHom.ker epsh) := isLocalization_powerSeriesLocalization (k := k) (RingHom.ker epsh)
  set T := (maximalIdeal (chartLocalizationAtCentre P.chart)).map (chartLocalizationToLocalizedCompletion cmp epsh heps) with hT
  set J := Ideal.map cmp P.chart.epsKernel with hJ
  have hH : IsHenselizationAtOrigin P.chart.κ P.chart.R P.chart.vars := hP.1.isOfRationalType.1.isHenselizationAtOrigin

  have ha : ∀ z : P.chart.R, W (cmp z) ∈ J := by
    intro z
    have hA : ((s : E) • θ) z ∈ P.chart.R := by rw [Derivation.smul_apply, smul_eq_mul]; exact hR z z.2
    rw [hW z hA]
    apply Ideal.mem_map_of_mem
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (chartLocalizationAtCentre P.chart) P.chart.epsKernel]
    have e : algebraMap P.chart.R (chartLocalizationAtCentre P.chart) ⟨((s : E) • θ) z, hA⟩ =
        ⟨(s : E), chart_le_Rtt P.chart s.2⟩ * ⟨θ z, hθ z (chart_le_Rtt P.chart z.2)⟩ := Subtype.ext (by
      show ((s : E) • θ) z = (s : E) * θ z
      rw [Derivation.smul_apply, smul_eq_mul])
    rw [e]
    exact Ideal.mul_mem_left _ _ (hm ⟨z, chart_le_Rtt P.chart z.2⟩)

  have hb : ∀ f, W f ∈ J := by
    intro f
    apply mem_of_forall_sub_mem_maximalIdeal_pow_mvPowerSeries
    intro N
    refine ⟨W (cmp (truncationEval P.chart hH.1 (N + 1) f)), ha _, ?_⟩
    have happ := truncationEval_sub_mem_pow hH.1 hc (N + 1) f
    rw [← CodimOne.Local.varsIdeal_eq_maximalIdeal]
    have hcont := CodimOne.PowerSeries.derivationMapsPowSuccToPow k (ChartCompletion P.chart) W (CodimOne.Local.varsIdeal (ChartVars P.chart) P.chart.κ) N _
      (neg_mem happ)
    rw [neg_sub, map_sub] at hcont
    exact hcont

  have hc' : ∀ x ∈ J, toLocalizedCompletion P epsh x ∈ T := by
    intro x hx
    have hle : J ≤ T.comap (toLocalizedCompletion P epsh) := by
      rw [hJ, Ideal.map_le_iff_le_comap]
      intro a ha'
      rw [Ideal.mem_comap, Ideal.mem_comap]
      have e : toLocalizedCompletion P epsh (cmp a) = chartLocalizationToLocalizedCompletion cmp epsh heps (algebraMap P.chart.R (chartLocalizationAtCentre P.chart) a) :=
        (chartLocalizationToLocalizedCompletion_algebraMap cmp epsh heps a).symm
      rw [e]
      exact Ideal.mem_map_of_mem _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff (chartLocalizationAtCentre P.chart) P.chart.epsKernel a).2 ha')
    exact hle hx
  have hu := isUnit_toLocalizedCompletion_of_not_mem_ttI heps hs
  have hd : ∀ f, Dd (toLocalizedCompletion P epsh f) ∈ T := by
    intro f
    have : Dd (toLocalizedCompletion P epsh f) = ↑hu.unit⁻¹ * toLocalizedCompletion P epsh (W f) := by
      rw [← he f, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
    rw [this]
    exact T.mul_mem_left _ (hc' _ (hb f))

  intro g
  obtain ⟨⟨f, t⟩, hg⟩ := IsLocalization.mk'_surjective (RingHom.ker epsh).primeCompl g
  simp only at hg
  subst hg
  have ht := IsLocalization.map_units (localizedCompletion P.chart epsh) t
  have e : IsLocalization.mk' (localizedCompletion P.chart epsh) f t * toLocalizedCompletion P epsh t = toLocalizedCompletion P epsh f := IsLocalization.mk'_spec _ _ _
  have h1 := congrArg Dd e
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have h2 : Dd (IsLocalization.mk' (localizedCompletion P.chart epsh) f t) * toLocalizedCompletion P epsh t ∈ T := by
    have : Dd (IsLocalization.mk' (localizedCompletion P.chart epsh) f t) * toLocalizedCompletion P epsh t =
        Dd (toLocalizedCompletion P epsh f) - IsLocalization.mk' (localizedCompletion P.chart epsh) f t * Dd (toLocalizedCompletion P epsh t) := by
      rw [← h1]; ring
    rw [this]
    exact T.sub_mem (hd f) (T.mul_mem_left _ (hd t))
  have : Dd (IsLocalization.mk' (localizedCompletion P.chart epsh) f t) =
      Dd (IsLocalization.mk' (localizedCompletion P.chart epsh) f t) * toLocalizedCompletion P epsh t * ↑ht.unit⁻¹ := by
    rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
  rw [this]
  exact T.mul_mem_right _ h2

end CondH

end Foliation.AllRanks.Local.Slicing
