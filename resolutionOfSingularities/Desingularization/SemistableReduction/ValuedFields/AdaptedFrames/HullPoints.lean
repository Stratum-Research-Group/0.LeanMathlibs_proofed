import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PolynomialOn
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k M P : Type u} [Field k] [Field M] [Algebra k M] [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P] [Algebra k P] {m : ℕ}

lemma eq_of_forall_norm_le {x y : P} (h : ∀ ε : ℝ, 0 < ε → ‖x - y‖ ≤ ε) : x = y := by
  by_contra hne
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have := h (‖x - y‖ / 2) (by linarith)
  linarith

theorem hull_point (ex : M →ₐ[k] MvPowerSeries (Fin m) P) (hr : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (ex h))
    (hc : ∀ l, (X l : MvPowerSeries (Fin m) P) ∈ Submodule.span P (Set.range ex))
    (Q : M →* P)
    (hQ : ∀ (s : Finset M) (c : M → P), ‖∑ h ∈ s, c h * Q h‖ ≤ supNorm (∑ h ∈ s, c h • ex h)) :
    ∃ ζ : Fin m → P, (∀ l, ‖ζ l‖ ≤ 1) ∧ ∀ h, Q h = evalAt ζ (ex h) := by
  classical
  let exM : M →* MvPowerSeries (Fin m) P := (ex : M →+* MvPowerSeries (Fin m) P).toMonoidHom
  let EX : MonoidAlgebra P M →ₐ[P] MvPowerSeries (Fin m) P := MonoidAlgebra.lift P _ M exM
  let LQ : MonoidAlgebra P M →ₐ[P] P := MonoidAlgebra.lift P P M Q
  have hEXs : ∀ h, EX (MonoidAlgebra.single h 1) = ex h := fun h => by
    simp [EX, exM, MonoidAlgebra.lift_single]
  have hLQs : ∀ h, LQ (MonoidAlgebra.single h 1) = Q h := fun h => by
    simp [LQ, MonoidAlgebra.lift_single]
  have hbd : ∀ w : MonoidAlgebra P M, ‖LQ w‖ ≤ supNorm (EX w) := fun w => by
    have e1 : LQ w = ∑ h ∈ w.coeff.support, w.coeff h * Q h := by
      simp [LQ, MonoidAlgebra.lift_apply, Finsupp.sum, smul_eq_mul]
    have e2 : EX w = ∑ h ∈ w.coeff.support, w.coeff h • ex h := by
      simp [EX, exM, MonoidAlgebra.lift_apply, Finsupp.sum]
    rw [e1, e2]; exact hQ _ _
  have hspan : Submodule.span P (Set.range ex) ≤ LinearMap.range EX.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    exact ⟨MonoidAlgebra.single h 1, hEXs h⟩
  have hw : ∀ l, ∃ w : MonoidAlgebra P M, EX w = X l := fun l => by
    obtain ⟨w, hw⟩ := hspan (hc l); exact ⟨w, hw⟩
  choose w hw using hw
  have hζ : ∀ l, ‖LQ (w l)‖ ≤ 1 := fun l => by
    have := hbd (w l); rwa [hw, supNorm_X] at this
  refine ⟨fun l => LQ (w l), hζ, fun h => ?_⟩
  apply eq_of_forall_norm_le
  intro ε hε
  set f := ex h with hf_def
  have hfin := hr h ε hε
  set S := hfin.toFinset with hS
  have hSc : ∀ I, I ∉ S → ‖coeff I f‖ ≤ ε := fun I hI => by
    rw [hS, Set.Finite.mem_toFinset] at hI
    simp only [Set.mem_ofPred_eq, not_le] at hI
    exact hI.le
  set G := polynomialOn S f
  have hEG : EX (MvPolynomial.aeval w G) = (G : MvPowerSeries (Fin m) P) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [hw]
    exact aeval_X_coe G
  have hLG : LQ (MvPolynomial.aeval w G) = ∑ I ∈ S, coeff I f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun l => LQ (w l)) I := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    exact eval_polynomialOn _ S f
  have h1 : ‖Q h - ∑ I ∈ S, coeff I f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun l => LQ (w l)) I‖ ≤ ε := by
    rw [← hLQs h, ← hLG, ← map_sub]
    refine (hbd _).trans ?_
    rw [map_sub, hEXs, hEG]
    refine supNorm_le hε.le fun I => ?_
    rw [map_sub, coeff_polynomialOn]
    split_ifs with hI
    · rw [hf_def, sub_self, norm_zero]; exact hε.le
    · rw [sub_zero]; exact hSc I hI
  have h2 := norm_evalAt_sub_sum_le (a := fun l => LQ (w l)) hζ (hr h) S hε.le hSc
  have : Q h - evalAt (fun l => LQ (w l)) f =
      (Q h - ∑ I ∈ S, coeff I f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun l => LQ (w l)) I) -
        (evalAt (fun l => LQ (w l)) f - ∑ I ∈ S, coeff I f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun l => LQ (w l)) I) := by ring
  rw [this]
  have hm := IsUltrametricDist.norm_add_le_max (Q h - ∑ I ∈ S, coeff I f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun l => LQ (w l)) I)
    (-(evalAt (fun l => LQ (w l)) f - ∑ I ∈ S, coeff I f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun l => LQ (w l)) I))
  rw [norm_neg, ← sub_eq_add_neg] at hm
  exact hm.trans (max_le h1 h2)

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
