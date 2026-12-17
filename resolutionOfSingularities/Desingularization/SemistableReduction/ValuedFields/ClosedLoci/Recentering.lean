import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleSubstitution
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientMap
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DefiningPolynomial
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TranslationInvariance

open Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma pderiv_add_C (c : Fin j) (f : series j P) (x : P) : pairing c (f + C x) = pairing c f := by
  ext K
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, map_add, coeff_C, if_neg, add_zero]
  intro h
  have := congrArg (fun I : Fin j →₀ ℕ => I c) h
  simp at this

lemma pderiv_recenter (b : Fin j → P) (c n : Fin j) : pairing c (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter b n) = pairing c (X n : series j P) := by
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter, add_comm, pderiv_add_C]

lemma jacobian_recenter (b : Fin j → P) : jacobian (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter b) = 1 := by
  rw [← jacobian_X (j := j) (P := P)]
  unfold jacobian; congr 1; exact Matrix.ext fun a c => pderiv_recenter b c a

lemma jacobian_add_C (f : Fin j → series j P) (x : Fin j → P) : jacobian (fun m => f m + C (x m)) = jacobian f := by
  unfold jacobian; congr 1; exact Matrix.ext fun a c => pderiv_add_C c (f a) (x a)

lemma comp_recenter_apply {ρ : ℝ} {v : Fin j → series j P} (hv : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ v) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (b : Fin j → P) (n : Fin j) : comparison v (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter b n) = C (b n) + v n := by
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter, comp_add hv hρ0 hρ1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X n), comp_C, comp_X]

theorem point_injective {w δ δ' : Fin j → series j P} (hwI : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m)) (hw0 : ∀ m, constantCoeff (w m) = 0)
    (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian w)) (hδ : IsAutomorphism δ) (hδ' : IsAutomorphism δ') (hwδ : ∀ m, comparison δ (w m) = w m)
    (hwδ' : ∀ m, comparison δ' (w m) = w m) {a : Fin j → P} (ha : IsInDomain a)
    (he : ∀ m, evalAt a (δ m) = evalAt a (δ' m)) : δ = δ' := by
  obtain ⟨ρ1, h10, h11, hA1⟩ := isAdmissible_of_isAutomorphism hδ
  obtain ⟨ρ2, h20, h21, hA2⟩ := isAdmissible_of_isAutomorphism hδ'
  obtain ⟨ρ3, h30, h31, hr3⟩ := exists_radius ha
  set ρ := max ρ1 (max ρ2 ρ3) with hρdef
  have hρ0 : 0 ≤ ρ := le_max_of_le_left h10
  have hρ1 : ρ < 1 := max_lt h11 (max_lt h21 h31)
  have hAδ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ δ := isAdmissible_mono hA1 (le_max_left _ _)
  have hAδ' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ δ' := isAdmissible_mono hA2 ((le_max_left _ _).trans (le_max_right _ _))
  have har : ∀ m, ‖a m‖ ≤ ρ := fun m => (hr3 m).trans ((le_max_right _ _).trans (le_max_right _ _))
  set b : Fin j → P := fun m => evalAt a (δ m) with hb
  have hbr : ∀ m, ‖b m‖ ≤ ρ := norm_evalAt_le hAδ hρ0 hρ1.le har
  have hbD : IsInDomain b := fun m => (hbr m).trans_lt hρ1
  have hTa : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) := isAdmissible_recenter hρ1.le har
  have hTb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter b) := isAdmissible_recenter hρ1.le hbr
  have hAw : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ w := fun m => ⟨hwI m, by rw [hw0, norm_zero]; exact hρ0⟩
  have hc : ∀ f, IsBounded f → constantCoeff (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) f) = evalAt a f := fun f hf => by
    rw [QuotientAdmissibility.constantCoeff_comp hTa hρ0 hρ1 hf]; congr 1; funext m; simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter]
  have hint : ∀ f, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) f) := fun f hf =>
    mem_filtration_zero_iff.1 (mem_filtration_comp hTa hρ0 hρ1.le zero_le_one (mem_filtration_zero_iff.2 hf))
  set u : Fin j → series j P := fun m => comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (δ m) - C (b m) with hu
  set u' : Fin j → series j P := fun m => comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (δ' m) - C (b m) with hu'
  have hu0 : ∀ m, constantCoeff (u m) = 0 := fun m => by
    simp only [hu, map_sub, constantCoeff_C, hc _ (hδ.1 m).1.isBounded, hb, sub_self]
  have hu0' : ∀ m, constantCoeff (u' m) = 0 := fun m => by
    simp only [hu', map_sub, constantCoeff_C, hc _ (hδ'.1 m).1.isBounded, hb, he m, sub_self]
  have hAu : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ u := fun m =>
    ⟨isIntegral_sub (hint _ (hδ.1 m).1) (isIntegral_C ((hbr m).trans hρ1.le)), by rw [hu0, norm_zero]; exact hρ0⟩
  have hAu' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ u' := fun m =>
    ⟨isIntegral_sub (hint _ (hδ'.1 m).1) (isIntegral_C ((hbr m).trans hρ1.le)), by rw [hu0', norm_zero]; exact hρ0⟩
  set W : Fin j → series j P := fun m => comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter b) (w m) + C (-evalAt b (w m)) with hW
  have key : ∀ v d : Fin j → series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ v → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ d → (∀ m, comparison d (w m) = w m) →
      (∀ n, comparison v (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter b n) = comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (d n)) →
      ∀ m, comparison v (W m) = comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (w m) + C (-evalAt b (w m)) := by
    intro v d hv hd hdw hvT m
    rw [hW, comp_add hv hρ0 hρ1 (hasBoundedCoeffs_comp hTb hρ0 hρ1.le (hwI m).isBounded) (hasBoundedCoeffs_C _), comp_C,
      comp_comp hv hTb hρ0 hρ1 (hwI m).isBounded, funext hvT, ← comp_comp hTa hd hρ0 hρ1 (hwI m).isBounded, hdw]
  have hvT : ∀ (v : Fin j → series j P) (d : Fin j → series j P), Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ v →
      (∀ n, v n = comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (d n) - C (b n)) → ∀ n, comparison v (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter b n) = comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (d n) := by
    intro v d hv hvd n
    rw [comp_recenter_apply hv hρ0 hρ1, hvd]; ring
  have hUU : ∀ m, subst u (W m) = subst u' (W m) := fun m => by
    rw [← comp_eq_subst hu0, ← comp_eq_subst hu0', key u δ hAu hAδ hwδ (hvT u δ hAu fun n => rfl),
      key u' δ' hAu' hAδ' hwδ' (hvT u' δ' hAu' fun n => rfl)]
  have hdet : (TowerDefect.linearMap W).det ≠ 0 := by
    rw [← TowerDefect.linearPart_eq, ← TowerDefect.constantCoeff_jacobian, hW,
      jacobian_add_C (fun m => comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter b) (w m)) (fun m => -evalAt b (w m)), jacobian_comp hTb hAw hρ0 hρ1,
      jacobian_recenter, mul_one, QuotientAdmissibility.constantCoeff_comp hTb hρ0 hρ1 (QuotientAdmissibility.isBounded_jacobian fun m => (hwI m).isBounded)]
    have e : (fun m => constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter b m)) = b := by funext m; simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter]
    rw [e, ← norm_ne_zero_iff, QuotientAdmissibility.norm_evalAt_const hJ hbD, norm_ne_zero_iff]
    exact hJ.1
  have huu := rigid hu0 hu0' hdet hUU
  funext m
  have h1 : comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (δ m) = comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (δ' m) := by
    have := congrFun huu m
    simpa [hu, hu'] using this
  rw [← comp_recenter_neg ha (hδ.1 m).1.isBounded, h1, comp_recenter_neg ha (hδ'.1 m).1.isBounded]

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.TranslationInvariance
