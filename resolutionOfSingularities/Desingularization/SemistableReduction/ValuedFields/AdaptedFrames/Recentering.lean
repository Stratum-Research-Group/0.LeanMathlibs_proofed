import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckBlocks
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [Field P] {j : ℕ}

lemma powerSeries_cancel (E : Fin j → MvPowerSeries (Fin j) P) (hE0 : ∀ m, constantCoeff (E m) = 0)
    (A : Matrix (Fin j) (Fin j) P) (hA : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hdet : A.det ≠ 0) {u u' : Fin j → MvPowerSeries (Fin j) P} (hu0 : ∀ m, constantCoeff (u m) = 0)
    (hu0' : ∀ m, constantCoeff (u' m) = 0) (heq : ∀ m, subst u (E m) = subst u' (E m)) : u = u' := by
  have hU : IsUnit A.det := Ne.isUnit hdet
  obtain ⟨G, hG0, hG1, hEG⟩ := WeightedBoxes.exists_inv E A A⁻¹ hE0 hA (Matrix.mul_nonsing_inv A hU)
  obtain ⟨H, hH0, -, hGH⟩ := WeightedBoxes.exists_inv G A⁻¹ A hG0 hG1 (Matrix.nonsing_inv_mul A hU)
  have sE : HasSubst E := hasSubst_of_constantCoeff_zero hE0
  have sG : HasSubst G := hasSubst_of_constantCoeff_zero hG0
  have sH : HasSubst H := hasSubst_of_constantCoeff_zero hH0
  have su : HasSubst u := hasSubst_of_constantCoeff_zero hu0
  have su' : HasSubst u' := hasSubst_of_constantCoeff_zero hu0'
  have hEH : E = H := by
    funext m
    have e1 : E m = subst (fun i => subst H (G i)) (E m) := by
      rw [funext hGH]; exact (congr_fun (subst_self (R := P)) (E m)).symm
    rw [e1, ← subst_comp_subst_apply (R := P) sG sH, hEG m, subst_X (R := P) sH]
  have hinv : ∀ l, subst E (G l) = X l := fun l => by rw [hEH]; exact hGH l
  funext l
  rw [← subst_X (R := P) su l, ← subst_X (R := P) su' l, ← hinv l,
    subst_comp_subst_apply (R := P) sE su, subst_comp_subst_apply (R := P) sE su', funext heq]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma partialDeriv_C (l : Fin j) (c : P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing l (C c : series j P) = 0 := by
  ext K; rw [SeriesComposition.coeff_pderiv, coeff_C, if_neg, mul_zero, map_zero]
  intro h; have := congrArg (fun F => F l) h; simp at this

lemma partialDeriv_X (l c : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing l (X c : series j P) = if l = c then 1 else 0 := by
  ext K
  rw [SeriesComposition.coeff_pderiv, coeff_X]
  by_cases hlc : l = c
  · subst hlc
    rw [if_pos rfl, coeff_one]
    by_cases hK : K = 0
    · subst hK; simp
    · rw [if_neg, if_neg hK, mul_zero]
      intro h; apply hK; simpa using h
  · rw [if_neg hlc, map_zero, if_neg, mul_zero]
    intro h; have := congrArg (fun F => F l) h
    simp [Finsupp.single_apply, Ne.symm hlc] at this

lemma isAutomorphism_recenter {a : Fin j → P} (ha : IsInDomain a) : IsAutomorphism (SeriesComposition.recenter a) := by
  obtain ⟨ρ, h0, h1, hr⟩ := SeriesComposition.exists_radius ha
  refine SeriesComposition.isAutomorphism_of_isAdmissible h1 (SeriesComposition.isAdmissible_recenter h1.le hr) ?_
  have : jacobian (SeriesComposition.recenter a) = jacobian (fun m => (X m : series j P)) := by
    unfold jacobian; congr 1; ext m l
    simp only [Matrix.of_apply, SeriesComposition.recenter, SeriesComposition.pderiv_add, partialDeriv_C, zero_add]
  rw [this, SeriesComposition.jacobian_X, map_one, norm_one]

lemma constantTerm_comp_recenter {a : Fin j → P} (ha : IsInDomain a) {f : series j P} (hf : IsBounded f) :
    constantCoeff (comparison (SeriesComposition.recenter a) f) = evalAt a f := by
  rw [← eval_zero_point, SeriesComposition.evalAt_recenter ha (fun m => by simp) hf]; simp

lemma automorphism_unique_at_zero {β : Fin j → series j P} (hβb : ∀ m, IsBounded (β m)) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β))
    {δ δ' : Fin j → series j P} (hδ : IsAutomorphism δ) (hδ' : IsAutomorphism δ')
    (hc : ∀ m, constantCoeff (δ m) = constantCoeff (δ' m)) (hβ : ∀ m, comparison δ (β m) = comparison δ' (β m)) :
    δ = δ' := by
  set b : Fin j → P := fun m => constantCoeff (δ m) with hb
  have hbD : IsInDomain b := fun m => (hδ.1 m).2
  have hR := isAutomorphism_recenter hbD
  set u : Fin j → series j P := fun m => δ m - C (b m) with hu
  set u' : Fin j → series j P := fun m => δ' m - C (b m) with hu'
  have hu0 : ∀ m, constantCoeff (u m) = 0 := fun m => by simp [hu, hb]
  have hu0' : ∀ m, constantCoeff (u' m) = 0 := fun m => by simp [hu', hb, hc]
  have huA : IsAutomorphism u := by
    refine ⟨fun m => ⟨fun I => ?_, by rw [hu0, norm_zero]; exact zero_lt_one⟩, ?_⟩
    · rw [hu, map_sub, coeff_C]; split_ifs with hI
      · subst hI; simp [hb]
      · rw [sub_zero]; exact (hδ.1 m).1 I
    · have : jacobian u = jacobian δ := by
        unfold jacobian; congr 1; ext m l; simp only [Matrix.of_apply, hu, sub_eq_add_neg, SeriesComposition.pderiv_add]
        rw [← map_neg, partialDeriv_C, add_zero]
      rw [this]; exact hδ.2
  have huA' : IsAutomorphism u' := by
    refine ⟨fun m => ⟨fun I => ?_, by rw [hu0', norm_zero]; exact zero_lt_one⟩, ?_⟩
    · rw [hu', map_sub, coeff_C]; split_ifs with hI
      · subst hI; simp [hb, hc]
      · rw [sub_zero]; exact (hδ'.1 m).1 I
    · have : jacobian u' = jacobian δ' := by
        unfold jacobian; congr 1; ext m l; simp only [Matrix.of_apply, hu', sub_eq_add_neg, SeriesComposition.pderiv_add]
        rw [← map_neg, partialDeriv_C, add_zero]
      rw [this]; exact hδ'.2
  have hδu : ∀ (v : Fin j → series j P), IsAutomorphism v → (∀ m, comparison v (SeriesComposition.recenter b m) = C (b m) + v m) := by
    intro v hv m
    rw [SeriesComposition.recenter, comp_add hv (SeriesComposition.hasBoundedCoeffs_C _) (SeriesComposition.hasBoundedCoeffs_X m), SeriesComposition.comp_C, SeriesComposition.comp_X]
  have e1 : ∀ m, comparison δ (β m) = comparison u (comparison (SeriesComposition.recenter b) (β m)) := fun m => by
    rw [comp_comp huA hR (hβb m)]; congr 1; funext i; rw [hδu u huA i, hu]; ring
  have e1' : ∀ m, comparison δ' (β m) = comparison u' (comparison (SeriesComposition.recenter b) (β m)) := fun m => by
    rw [comp_comp huA' hR (hβb m)]; congr 1; funext i; rw [hδu u' huA' i, hu']; ring
  set F : Fin j → series j P := fun m => comparison (SeriesComposition.recenter b) (β m) -
    C (constantCoeff (comparison (SeriesComposition.recenter b) (β m))) with hF
  have hF0 : ∀ m, constantCoeff (F m) = 0 := fun m => by simp [hF]
  have hRb : ∀ m, IsBounded (comparison (SeriesComposition.recenter b) (β m)) := fun m => hasBoundedCoeffs_comp hR (hβb m)
  have hsubst : ∀ m, subst u (F m) = subst u' (F m) := by
    intro m
    rw [← SeriesComposition.comp_eq_subst hu0, ← SeriesComposition.comp_eq_subst hu0', hF, comp_sub huA (hRb m) (SeriesComposition.hasBoundedCoeffs_C _),
      comp_sub huA' (hRb m) (SeriesComposition.hasBoundedCoeffs_C _), SeriesComposition.comp_C, SeriesComposition.comp_C, ← e1, ← e1', hβ]
  obtain ⟨ρ, h0, h1, hr⟩ := SeriesComposition.exists_radius hbD
  have hRA := SeriesComposition.isAdmissible_recenter h1.le hr
  set A : Matrix (Fin j) (Fin j) P := Matrix.of fun m l => evalAt b (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing l (β m)) with hAdef
  have hlin : ∀ m l, coeff (Finsupp.single l 1) (F m) = A m l := by
    intro m l
    have e2 : coeff (Finsupp.single l 1) (F m) = constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing l (comparison (SeriesComposition.recenter b) (β m))) := by
      rw [hF, map_sub, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), sub_zero,
        ← coeff_zero_eq_constantCoeff_apply, SeriesComposition.coeff_pderiv]; simp
    rw [e2, SeriesComposition.pderiv_comp hRA h0 h1 (hβb m) l]
    simp only [SeriesComposition.recenter, SeriesComposition.pderiv_add, partialDeriv_C, zero_add, partialDeriv_X, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [constantTerm_comp_recenter hbD (SeriesComposition.isBounded_pderiv (hβb m) l)]; rfl
  have hdet : A.det = evalAt b (jacobian β) := by
    let M : Matrix (Fin j) (Fin j) (SeriesComposition.bounded (Fin j) P) :=
      Matrix.of fun m l => ⟨Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing l (β m), SeriesComposition.isBounded_pderiv (hβb m) l⟩
    have e3 : (((SeriesComposition.bounded (Fin j) P).val : SeriesComposition.bounded (Fin j) P →+* series j P) M.det) = jacobian β := by
      rw [RingHom.map_det]; rfl
    have e4 : ((SeriesComposition.evalHom b hbD : SeriesComposition.bounded (Fin j) P →+* P) M.det) = A.det := by
      rw [RingHom.map_det]; rfl
    rw [← e4, ← e3]; rfl
  have hne : A.det ≠ 0 := by
    rw [hdet]; intro h0'
    have := norm_eval_constantNorm hJ hbD
    rw [h0', norm_zero] at this
    exact hJ.1 (norm_eq_zero.1 this.symm)
  have huu := powerSeries_cancel F hF0 A hlin hne hu0 hu0' hsubst
  funext m
  have := congr_fun huu m
  simp only [hu, hu'] at this
  exact sub_left_inj.1 this

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
