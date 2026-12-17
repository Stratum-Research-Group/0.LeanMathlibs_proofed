import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.UnitRescale
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem unitRescale_subst {S₀ : P} (h : ‖S₀‖ < 1) {e g : PowerSeries P} (he : IntegralityCondition e)
    (he0 : PowerSeries.constantCoeff e = 0) (hg : IntegralityCondition g) :
    rescale S₀ (PowerSeries.subst e g) = PowerSeries.subst (rescale S₀ e) (rescale (valuation S₀ e) g) ∧
      valuation S₀ (PowerSeries.subst e g) = valuation (valuation S₀ e) g := by
  have hx := rescale_mem_domain_const (j := 1) h
  set G : Fin 1 → series 1 P := fun _ => embedding 0 e with hG
  have hGi : ∀ m, IntegralityCondition (G m) ∧ constantCoeff (G m) = 0 := fun _ =>
    ⟨embed_isIntegral 0 he, by rw [hG, embed_constantCoeff, he0]⟩
  have hE : embedding 0 (PowerSeries.subst e g) = subst G (embedding 0 g) := by
    rw [embed_powerSeries_subst 0 he0, subst_embed 0 (fun m => (hGi m).2)]
  have hsi : IntegralityCondition (PowerSeries.subst e g) :=
    isIntegral_of_embed 0 (hE ▸ rescale_isIntegral_subst hGi (embed_isIntegral 0 hg))
  obtain ⟨k1, k2⟩ := rescale_contracts hx 0 rfl hsi
  obtain ⟨e1, e2⟩ := rescale_contracts hx 0 rfl he
  obtain ⟨-, hr0, -, hv⟩ := unitRescale_isIntegral h he
  obtain ⟨g1, g2⟩ := rescale_contracts (rescale_mem_domain_const (j := 1) (hv he0)) 0 rfl hg
  obtain ⟨s1, s2⟩ := recenter_subst hx hGi (embed_isIntegral 0 hg)
  constructor
  · apply embed_injective (0 : Fin 1)
    have hb := subst_embed (0 : Fin 1) (b := fun _ : Fin 1 => (embedding 0 (rescale S₀ e) : series 1 P))
      (fun _ => by rw [embed_constantCoeff, hr0]) (rescale (valuation S₀ e) g)
    rw [k1, hE, s1, embed_powerSeries_subst 0 hr0, ← hb, g1, e1, e2]
  · rw [k2, hE, s2, g2, e2]

lemma rescale_series_zero (F : series 0 P) : F = C (constantCoeff F) := by
  ext I
  have : I = 0 := Finsupp.ext fun a => a.elim0
  subst this; simp

theorem unitRescale_curve {S₀ : P} (h : ‖S₀‖ < 1) {u : Fin j → PowerSeries P}
    (hu : ∀ m, IntegralityCondition (u m) ∧ PowerSeries.constantCoeff (u m) = 0) {F : series j P} (hF : IntegralityCondition F) :
    rescale S₀ (subst u F) = subst (fun m => rescale S₀ (u m)) (recenter (fun m => valuation S₀ (u m)) F) ∧
      valuation S₀ (subst u F) = evalAt (fun m => valuation S₀ (u m)) F := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [rescale_series_zero F]
    set c := constantCoeff F
    have h1 : subst u (C c : series 0 P) = PowerSeries.C c := subst_C c
    have hv : valuation S₀ (PowerSeries.C c) = c := by
      rw [valuation, rescale_recenter_C]; simp
    have hrc : recenter (fun m => valuation S₀ (u m)) (C c : series 0 P) = 0 := by
      rw [recenter, comp_C, eval_C, sub_self]
    have h0 : (0 : series 0 P) = C 0 := (map_zero _).symm
    rw [h1, hrc, eval_C, hv, h0, subst_C]
    refine ⟨?_, rfl⟩
    rw [rescale, rescale_recenter_C, hv, sub_self, map_zero]
  · set i : Fin j := ⟨0, hj⟩
    have hx := rescale_mem_domain_const (j := j) h
    set G : Fin j → series j P := fun m => embedding i (u m) with hG
    have hGi : ∀ m, IntegralityCondition (G m) ∧ constantCoeff (G m) = 0 := fun m =>
      ⟨embed_isIntegral i (hu m).1, by rw [hG, embed_constantCoeff, (hu m).2]⟩
    have hE : embedding i (subst u F) = subst G F := embed_subst i (fun m => (hu m).2) F
    have hsi : IntegralityCondition (subst u F) := isIntegral_of_embed i (hE ▸ rescale_isIntegral_subst hGi hF)
    obtain ⟨k1, k2⟩ := rescale_contracts hx i rfl hsi
    obtain ⟨s1, s2⟩ := recenter_subst hx hGi hF
    have hum : ∀ m, embedding i (rescale S₀ (u m)) = recenter (fun _ => S₀) (G m) ∧
        valuation S₀ (u m) = evalAt (fun _ => S₀) (G m) := fun m => rescale_contracts hx i rfl (hu m).1
    have hr0 : ∀ m, PowerSeries.constantCoeff (rescale S₀ (u m)) = 0 :=
      fun m => (unitRescale_isIntegral h (hu m).1).2.1
    constructor
    · apply embed_injective i
      rw [k1, hE, s1, embed_subst i hr0]
      congr 1
      · funext m; exact (hum m).1.symm
      · congr 1; funext m; exact (hum m).2.symm
    · rw [k2, hE, s2]; congr 1; funext m; exact (hum m).2.symm

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
