import Desingularization.LogResolution.AdditivePolynomials.DeckTransformationBlock
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [Field P] {j : ℕ}

lemma subst_injective_of_det_ne_zero (E : Fin j → MvPowerSeries (Fin j) P) (hE0 : ∀ m, constantCoeff (E m) = 0)
    (A : Matrix (Fin j) (Fin j) P) (hA : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hdet : A.det ≠ 0) {u u' : Fin j → MvPowerSeries (Fin j) P} (hu0 : ∀ m, constantCoeff (u m) = 0)
    (hu0' : ∀ m, constantCoeff (u' m) = 0) (heq : ∀ m, subst u (E m) = subst u' (E m)) : u = u' := by
  have hU : IsUnit A.det := Ne.isUnit hdet
  obtain ⟨G, hG0, hG1, hEG⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one E A A⁻¹ hE0 hA (Matrix.mul_nonsing_inv A hU)
  obtain ⟨H, hH0, -, hGH⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one G A⁻¹ A hG0 hG1 (Matrix.nonsing_inv_mul A hU)
  have sE : HasSubst E := hasSubst_of_constantCoeff_zero hE0
  have sG : HasSubst G := hasSubst_of_constantCoeff_zero hG0
  have sH : HasSubst H := hasSubst_of_constantCoeff_zero hH0
  have su : HasSubst u := hasSubst_of_constantCoeff_zero hu0
  have su' : HasSubst u' := hasSubst_of_constantCoeff_zero hu0'
  have hEH : E = H := by
    funext m
    have e1 : E m = subst (fun i => subst H (G i)) (E m) := by
      rw [funext hGH]
      exact (congr_fun (subst_self (R := P)) (E m)).symm
    rw [e1, ← subst_comp_subst_apply (R := P) sG sH, hEG m, subst_X (R := P) sH]
  have hinv : ∀ l, subst E (G l) = X l := fun l => by
    rw [hEH]
    exact hGH l
  funext l
  rw [← subst_X (R := P) su l, ← subst_X (R := P) su' l, ← hinv l,
    subst_comp_subst_apply (R := P) sE su, subst_comp_subst_apply (R := P) sE su', funext heq]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma formalPartialDeriv_C (l : Fin j) (c : P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  ext K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_C, if_neg, mul_zero, map_zero]
  intro h
  have := congrArg (fun F => F l) h
  simp at this

lemma formalPartialDeriv_X (l c : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (X c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = if l = c then 1 else 0 := by
  ext K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_X]
  by_cases hlc : l = c
  · subst hlc
    rw [if_pos rfl, coeff_one]
    by_cases hK : K = 0
    · subst hK
      simp
    · rw [if_neg, if_neg hK, mul_zero]
      intro h
      apply hK
      simpa using h
  · rw [if_neg hlc, map_zero, if_neg, mul_zero]
    intro h
    have := congrArg (fun F => F l) h
    simp [Finsupp.single_apply, Ne.symm hlc] at this

lemma isPolydiscAutomorphism_translateSubst {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) := by
  obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isPolydiscAutomorphism_of_isAdmissibleSubst h1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le hr) ?_
  have : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
    unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
    congr 1
    ext m l
    simp only [Matrix.of_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add, formalPartialDeriv_C, zero_add]
  rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X, map_one, norm_one]

lemma constantCoeff_comp_translateSubst {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) f) = Desingularization.NonarchimedeanAnalysis.evalTsum a f := by
  rw [← evalTsum_zero_eq_constantCoeff, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst ha (fun m => by simp) hf]
  simp

lemma eq_of_constantCoeff_eq_of_comp_eq {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ')
    (hc : ∀ m, constantCoeff (δ m) = constantCoeff (δ' m)) (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (β m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (β m)) :
    δ = δ' := by
  set b : Fin j → P := fun m => constantCoeff (δ m) with hb
  have hbD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b := fun m => (hδ.1 m).2
  have hR := isPolydiscAutomorphism_translateSubst hbD
  set u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => δ m - C (b m) with hu
  set u' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => δ' m - C (b m) with hu'
  have hu0 : ∀ m, constantCoeff (u m) = 0 := fun m => by simp [hu, hb]
  have hu0' : ∀ m, constantCoeff (u' m) = 0 := fun m => by simp [hu', hb, hc]
  have huA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism u := by
    refine ⟨fun m => ⟨fun I => ?_, by rw [hu0, norm_zero]; exact zero_lt_one⟩, ?_⟩
    · rw [hu, map_sub, coeff_C]
      split_ifs with hI
      · subst hI
        simp [hb]
      · rw [sub_zero]
        exact (hδ.1 m).1 I
    · have : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian u = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian δ := by
        unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
        congr 1
        ext m l
        simp only [Matrix.of_apply, hu, sub_eq_add_neg, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add]
        rw [← map_neg, formalPartialDeriv_C, add_zero]
      rw [this]
      exact hδ.2
  have huA' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism u' := by
    refine ⟨fun m => ⟨fun I => ?_, by rw [hu0', norm_zero]; exact zero_lt_one⟩, ?_⟩
    · rw [hu', map_sub, coeff_C]
      split_ifs with hI
      · subst hI
        simp [hb, hc]
      · rw [sub_zero]
        exact (hδ'.1 m).1 I
    · have : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian u' = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian δ' := by
        unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
        congr 1
        ext m l
        simp only [Matrix.of_apply, hu', sub_eq_add_neg, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add]
        rw [← map_neg, formalPartialDeriv_C, add_zero]
      rw [this]
      exact hδ'.2
  have hδu : ∀ (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism v → (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b m) = C (b m) + v m) := by
    intro v hv m
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, comp_add_of_hasBoundedCoeffs hv (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
  have e1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (β m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) (β m)) := fun m => by
    rw [comp_comp_of_hasBoundedCoeffs huA hR (hβb m)]
    congr 1
    funext i
    rw [hδu u huA i, hu]
    ring
  have e1' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (β m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp u' (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) (β m)) := fun m => by
    rw [comp_comp_of_hasBoundedCoeffs huA' hR (hβb m)]
    congr 1
    funext i
    rw [hδu u' huA' i, hu']
    ring
  set F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) (β m) -
    C (constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) (β m))) with hF
  have hF0 : ∀ m, constantCoeff (F m) = 0 := fun m => by simp [hF]
  have hRb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) (β m)) := fun m => hasBoundedCoeffs_comp hR (hβb m)
  have hsubst : ∀ m, subst u (F m) = subst u' (F m) := by
    intro m
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hu0, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hu0', hF,
      comp_sub_of_hasBoundedCoeffs huA (hRb m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _),
      comp_sub_of_hasBoundedCoeffs huA' (hRb m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, ← e1, ← e1', hβ]
  obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hbD
  have hRA := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le hr
  set A : Matrix (Fin j) (Fin j) P := Matrix.of fun m l => Desingularization.NonarchimedeanAnalysis.evalTsum b (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (β m)) with hAdef
  have hlin : ∀ m l, coeff (Finsupp.single l 1) (F m) = A m l := by
    intro m l
    have e2 : coeff (Finsupp.single l 1) (F m) =
        constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) (β m))) := by
      rw [hF, map_sub, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), sub_zero,
        ← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
      simp
    rw [e2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp hRA h0 h1 (hβb m) l]
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add, formalPartialDeriv_C, zero_add, formalPartialDeriv_X, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [constantCoeff_comp_translateSubst hbD (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hβb m) l)]
    rfl
  have hdet : A.det = Desingularization.NonarchimedeanAnalysis.evalTsum b (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := by
    let M : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
      Matrix.of fun m l => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (β m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hβb m) l⟩
    have e3 : (((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) M.det) = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β := by
      rw [RingHom.map_det]
      rfl
    have e4 : ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom b hbD : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* P) M.det) = A.det := by
      rw [RingHom.map_det]
      rfl
    rw [← e4, ← e3]
    rfl
  have hne : A.det ≠ 0 := by
    rw [hdet]
    intro h0'
    have := norm_evalTsum_of_hasConstantNorm hJ hbD
    rw [h0', norm_zero] at this
    exact hJ.1 (norm_eq_zero.1 this.symm)
  have huu := subst_injective_of_det_ne_zero F hF0 A hlin hne hu0 hu0' hsubst
  funext m
  have := congr_fun huu m
  simp only [hu, hu'] at this
  exact sub_left_inj.1 this

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
