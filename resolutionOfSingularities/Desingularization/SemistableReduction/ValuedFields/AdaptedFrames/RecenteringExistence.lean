import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CompositionOperator
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : ChartDatum p η t j hj .top) [CompleteSpace P] [CharP P p]

theorem exists_recentering (hUU : HullDynamics.unitSubgroup.{u} p) (hT : TaylorData Y) {δ₀ : Fin j → series j Y.P₀}
    (hδ : IsDeckTransformation Y.S₀ hj δ₀) (hdisp : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ < 1) {d : Y.Kj ≃+* Y.Kj} (hd : BaseFieldExtension Y δ₀ d) {a : Fin j → P}
    (hval : valuationAt Y δ₀ a) :
    ∃ δ : Fin j → series j P, IsAutomorphism δ ∧ (∀ m, comparison δ (beta Y.S hj m) = beta Y.S hj m) ∧
      (∀ m, constantCoeff (δ m) = a m) ∧ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ := by
  haveI := charP_subfield p Y.Kj
  set ρ := Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ with hρdef
  have hρ0 : 0 ≤ ρ := Real.iSup_nonneg fun m => SeriesComposition.supNorm_nonneg _
  have haρ := norm_scalar_le Y hδ.1 hval
  let am : Fin j → Y.Kj := fun m => d (Y.uj m) - Y.uj m
  have ham : ∀ m, (am m : P) = a m := fun m => by
    show ((d (Y.uj m) - Y.uj m : Y.Kj) : P) = a m
    rw [Subfield.coe_sub, derivative_unitVector Y hδ.1 hval hd m]; ring
  let δ : Fin j → series j P := fun m => X m + taylorSeries Y (am m)
  have hTa : ∀ m J, ‖coeff J (taylorSeries Y (am m))‖ ≤ ρ := fun m J =>
    (coeff_compOperator_le Y _ J).trans (by rw [ham]; exact haρ m)
  have hint : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (δ m) := fun m I => by
    rw [map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hTa m I).trans hdisp.le))
    rw [coeff_X]; split_ifs <;> simp
  have hc : ∀ m, constantCoeff (δ m) = a m := fun m => by
    simp only [δ, map_add, constantCoeff_X, zero_add, constantCoeff_compOperator, ham]
  have hAut : IsAutomorphism δ := by
    refine ⟨fun m => ⟨hint m, by rw [hc]; exact (haρ m).trans_lt hdisp⟩, ?_⟩
    rw [BestApproximation.constantCoeff_jacobian]
    have e : (Matrix.of fun a b => coeff (Finsupp.single b 1) (δ a)) =
        1 + Matrix.of fun a b => coeff (Finsupp.single b 1) (taylorSeries Y (am a)) := by
      ext a b
      simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, δ, map_add, coeff_X]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg (fun h => hab (Finsupp.single_left_injective one_ne_zero h).symm), if_neg hab]
    rw [e]
    exact norm_det_one_add _ fun a b => (hTa a _).trans_lt hdisp
  refine ⟨δ, hAut, fun m => ?_, hc, ?_⟩
  · obtain ⟨hm, hdm⟩ := derivative_eq_of_baseField_invariant Y hδ hd m
    set x₀ : Y.Kj := ⟨_, hm⟩
    have hdx₀ : d x₀ = x₀ := Subtype.ext hdm
    let tm : Y.S.M := ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
    have hb : beta Y.S hj m = taylorSeries Y x₀ := by
      unfold beta taylorSeries
      rw [hT.hasTaylorExpansion tm (Subfield.inclusion Y.Kj_le x₀) rfl]
    have key : ∀ z, IsInDomain z → evalAt (fun i => evalAt z (δ i)) (taylorSeries Y x₀) = evalAt z (taylorSeries Y x₀) := by
      intro z hz
      set w : Fin j → P := fun i => evalAt z (δ i)
      have hw : IsInDomain w := evalAt_mem_disk_of_isAutomorphism hAut hz
      have hwz : ‖w - z‖ ≤ ρ := by
        refine (pi_norm_le_iff_of_nonneg hρ0).2 fun i => ?_
        have : (w - z) i = evalAt z (taylorSeries Y (am i)) := by
          simp only [Pi.sub_apply, w, δ]
          rw [eval_add hz (SeriesComposition.hasBoundedCoeffs_X _) (hasBoundedCoeffs_compOperator Y _), eval_X]; ring
        rw [this]
        exact (norm_eval_le (fun m => (hz m).le) _ (hasBoundedCoeffs_compOperator Y _)).trans (supNorm_le hρ0 (hTa i))
      let ψ₁ : Y.Kj →+* P := evalHom (taylorSeriesHom Y hT) (hasBoundedCoeffs_compOperator Y) w hw
      let ψ₂ : Y.Kj →+* P := (evalHom (taylorSeriesHom Y hT) (hasBoundedCoeffs_compOperator Y) z hz).comp d.toRingHom
      have hle : ∀ x, ‖ψ₂ x‖ ≤ ‖x‖ := fun x => by
        show ‖evalAt z (taylorSeries Y (d x))‖ ≤ ‖(x : P)‖
        refine (norm_eval_le (fun m => (hz m).le) _ (hasBoundedCoeffs_compOperator Y _)).trans ?_
        rw [← norm_derivative hdisp hd x]
        exact supNorm_le (norm_nonneg _) (coeff_compOperator_le Y _)
      have hclose : ∀ x, ‖ψ₁ x - ψ₂ x‖ ≤ ρ * ‖x‖ := fun x => by
        have h1 : ‖evalAt w (taylorSeries Y x) - evalAt z (taylorSeries Y x)‖ ≤ ρ * ‖(x : P)‖ :=
          (exists_lipschitz_bound (norm_nonneg _) (coeff_compOperator_le Y x) hw hz).trans (mul_le_mul_of_nonneg_right hwz (norm_nonneg _))
        have h2 : ‖evalAt z (taylorSeries Y (d x)) - evalAt z (taylorSeries Y x)‖ ≤ ρ * ‖(x : P)‖ := by
          have e : evalAt z (taylorSeries Y (d x)) - evalAt z (taylorSeries Y x) = evalAt z (taylorSeries Y (d x - x)) := by
            have := map_sub (evalHom (taylorSeriesHom Y hT) (hasBoundedCoeffs_compOperator Y) z hz) (d x) x
            exact this.symm
          rw [e]
          refine (norm_eval_le (fun m => (hz m).le) _ (hasBoundedCoeffs_compOperator Y _)).trans
            (supNorm_le (by positivity) fun J => (coeff_compOperator_le Y _ J).trans ?_)
          rw [Subfield.coe_sub]; exact hd.2.1 x
        show ‖evalAt w (taylorSeries Y x) - evalAt z (taylorSeries Y (d x))‖ ≤ ρ * ‖(x : P)‖
        calc ‖evalAt w (taylorSeries Y x) - evalAt z (taylorSeries Y (d x))‖ =
            ‖(evalAt w (taylorSeries Y x) - evalAt z (taylorSeries Y x)) + -(evalAt z (taylorSeries Y (d x)) - evalAt z (taylorSeries Y x))‖ := by ring_nf
          _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg]; exact max_le h1 h2)
      have hag : ∀ m, ψ₁ (Y.uj m) = ψ₂ (Y.uj m) := fun m => by
        show evalAt w (taylorSeries Y (Y.uj m)) = evalAt z (taylorSeries Y (d (Y.uj m)))
        have e : d (Y.uj m) = Y.uj m + am m := by simp [am]
        rw [e, compOperator_add Y hT, compOperator_coordinate, eval_add hw (SeriesComposition.hasBoundedCoeffs_C _) (SeriesComposition.hasBoundedCoeffs_X _), eval_C, eval_X,
          eval_add hz (SeriesComposition.hasBoundedCoeffs_add (SeriesComposition.hasBoundedCoeffs_C _) (SeriesComposition.hasBoundedCoeffs_X _)) (hasBoundedCoeffs_compOperator Y _),
          eval_add hz (SeriesComposition.hasBoundedCoeffs_C _) (SeriesComposition.hasBoundedCoeffs_X _), eval_C, eval_X]
        simp only [w, δ]
        rw [eval_add hz (SeriesComposition.hasBoundedCoeffs_X _) (hasBoundedCoeffs_compOperator Y _), eval_X]; ring
      have := (hUU Y.Kj (Fin j) Y.uj Y.opbj P ψ₂ hle).1 ψ₁ ρ hdisp hclose hag
      have h3 : evalAt w (taylorSeries Y x₀) = evalAt z (taylorSeries Y (d x₀)) := congrArg (fun f : Y.Kj →+* P => f x₀) this
      rw [h3, hdx₀]
    rw [hb]
    have hbd : IsBounded (taylorSeries Y x₀) := hasBoundedCoeffs_compOperator Y x₀
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_evalAt_eq_zero_of_large Y.T.big (SeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_comp_automorphism hAut hbd) hbd) fun z hz => ?_
    rw [eval_sub hz (hasBoundedCoeffs_comp_automorphism hAut hbd) hbd, evalAt_comp_automorphism hAut hz hbd, key z hz, sub_self]
  · refine Real.iSup_le (fun m => ?_) hρ0
    have : δ m - X m = taylorSeries Y (am m) := by simp only [δ]; ring
    rw [this]; exact supNorm_le hρ0 (hTa m)
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
