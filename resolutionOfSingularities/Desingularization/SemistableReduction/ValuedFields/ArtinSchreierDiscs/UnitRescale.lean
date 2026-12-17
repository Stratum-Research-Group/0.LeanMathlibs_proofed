import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.RescaleCoefficients
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma rescale_isIntegral_subst {G : Fin j → series j P} (hG : ∀ m, IntegralityCondition (G m) ∧ constantCoeff (G m) = 0)
    {F : series j P} (hF : IntegralityCondition F) : IntegralityCondition (subst G F) := by
  rw [← comp_eq_subst (fun m => (hG m).2)]
  have hA : IsAdmissible 0 G := rescale_admissible_zero le_rfl hG
  intro I
  exact (norm_coeff_le_supNorm (hasBoundedCoeffs_comp hA le_rfl zero_le_one (rescale_isIntegral_bounded hF)) I).trans
    ((supNorm_comp_le hA le_rfl zero_le_one (rescale_isIntegral_bounded hF)).trans (rescale_supNorm_le hF))

lemma rescale_contracts {S₀ : P} {x : Fin j → P} (hx : IsInDomain x) (i : Fin j) (hxi : x i = S₀) {g : PowerSeries P}
    (hg : IntegralityCondition g) : embedding i (rescale S₀ g) = recenter x (embedding i g) ∧ valuation S₀ g = evalAt x (embedding i g) := by
  have h1 := comp_recenter_embed x i g
  rw [hxi] at h1
  have h2 : valuation S₀ g = evalAt x (embedding i g) := by
    rw [← rescale_constantCoeff_comp_recenter hx (rescale_isIntegral_bounded (embed_isIntegral i hg)), h1, embed_constantCoeff]; rfl
  refine ⟨?_, h2⟩
  rw [rescale, embed_sub, embed_C, recenter, h1, h2]

lemma rescale_mem_domain_const {S₀ : P} (h : ‖S₀‖ < 1) : IsInDomain (fun _ : Fin j => S₀) := fun _ => h

lemma rescale_recenter_C (s c : P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter s (PowerSeries.C c) = PowerSeries.C c := by
  apply embed_injective (0 : Fin 1)
  rw [← comp_recenter_embed (fun _ : Fin 1 => s) 0, embed_C, comp_C]

lemma embed_powerSeries_subst (i : Fin j) {a : PowerSeries P} (ha : PowerSeries.constantCoeff a = 0)
    (h : PowerSeries P) : embedding i (PowerSeries.subst a h) = PowerSeries.subst (embedding i a) h := by
  rw [PowerSeries.subst_def, embed_subst i (fun _ => ha)]; rfl

theorem unitRescale_isIntegral {S₀ : P} (h : ‖S₀‖ < 1) {g : PowerSeries P} (hg : IntegralityCondition g) :
    IntegralityCondition (rescale S₀ g) ∧ PowerSeries.constantCoeff (rescale S₀ g) = 0 ∧ ‖valuation S₀ g‖ ≤ 1 ∧
      (PowerSeries.constantCoeff g = 0 → ‖valuation S₀ g‖ < 1) := by
  have hx := rescale_mem_domain_const (j := 1) h
  obtain ⟨k1, k2⟩ := rescale_contracts hx 0 rfl hg
  obtain ⟨r1, r2, r3, r4⟩ := recenter_isIntegral hx (embed_isIntegral 0 hg)
  refine ⟨isIntegral_of_embed 0 (k1 ▸ r1), ?_, k2 ▸ r3, fun h0 => k2 ▸ r4 (by rw [embed_constantCoeff, h0])⟩
  rw [← embed_constantCoeff (0 : Fin 1), k1, r2]

theorem unitRescale_zero (g : PowerSeries P) : rescale 0 g = g - PowerSeries.C (PowerSeries.constantCoeff g) ∧
    valuation 0 g = PowerSeries.constantCoeff g := by
  have hr : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter (0 : P) g = g := by
    apply embed_injective (0 : Fin 1)
    have := comp_recenter_embed (fun _ : Fin 1 => (0 : P)) 0 g
    have e : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter (fun _ : Fin 1 => (0 : P)) = fun m => X m := by funext m; simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter]
    rw [e, comp_X_eq_self] at this; exact this.symm
  have hv : valuation 0 g = PowerSeries.constantCoeff g := by rw [valuation, hr]
  exact ⟨by rw [rescale, hr, hv], hv⟩

theorem unitRescale_X {S₀ : P} (h : ‖S₀‖ < 1) : rescale S₀ PowerSeries.X = PowerSeries.X ∧ valuation S₀ PowerSeries.X = S₀ := by
  have hx := rescale_mem_domain_const (j := 1) h
  have hX1 : IntegralityCondition (X 0 : series 1 P) := fun I => by classical rw [coeff_X]; split_ifs <;> simp
  have hX : IntegralityCondition (PowerSeries.X : PowerSeries P) :=
    isIntegral_of_embed (0 : Fin 1) (by rw [embed_X]; exact hX1)
  obtain ⟨k1, k2⟩ := rescale_contracts hx 0 rfl hX
  obtain ⟨r1, r2⟩ := recenter_X hx 0
  refine ⟨embed_injective (0 : Fin 1) ?_, ?_⟩
  · rw [k1, embed_X, r1]
  · rw [k2, embed_X, r2]

theorem unitRescale_ringHom {S₀ : P} (h : ‖S₀‖ < 1) {f g : PowerSeries P} (hf : IntegralityCondition f) (hg : IntegralityCondition g) (c : P) (n : ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ (f * g) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ g ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ (f + g) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ f + Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ g ∧
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ (f - g) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ f - Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ g ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ (f ^ n) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ f ^ n ∧
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ (PowerSeries.C c) = PowerSeries.C c := by
  have hx := rescale_mem_domain_const (j := 1) h
  have T : ∀ q : PowerSeries P, embedding 0 (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ q) = comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter fun _ : Fin 1 => S₀) (embedding 0 q) :=
    fun q => (comp_recenter_embed (fun _ : Fin 1 => S₀) 0 q).symm
  obtain ⟨a1, a2, a3, a4, -⟩ := recenter_ringHom hx (embed_isIntegral 0 hf) (embed_isIntegral 0 hg) c n
  refine ⟨embed_injective (0 : Fin 1) ?_, embed_injective (0 : Fin 1) ?_, embed_injective (0 : Fin 1) ?_,
    embed_injective (0 : Fin 1) ?_, rescale_recenter_C S₀ c⟩
  · rw [T, embed_mul, a1, embed_mul, T, T]
  · rw [T, embed_add, a2, embed_add, T, T]
  · rw [T, embed_sub, a3, embed_sub, T, T]
  · rw [T, embed_pow, a4, embed_pow, T]

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
