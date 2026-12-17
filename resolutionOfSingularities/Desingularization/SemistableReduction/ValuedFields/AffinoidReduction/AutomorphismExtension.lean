import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.LinearPartJacobian
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullCoordinateChange
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem isAutomorphism_comp {c₁ σ τ F : Fin m → series m P}
    (hc₁ : IsAutomorphism c₁) (hc0 : ∀ l, constantCoeff (c₁ l) = 0)
    (hσi : ∀ a, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (σ a)) (hσ0 : ∀ a, constantCoeff (σ a) = 0)
    (hτi : ∀ a, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ a)) (hτ0 : ∀ a, constantCoeff (τ a) = 0)
    (hF : ∀ l, F l = subst σ (subst τ (F l))) (hdet : constantCoeff (jacobian F) ≠ 0) :
    IsAutomorphism (fun l => subst σ (c₁ l)) ∧ ∀ l, constantCoeff (subst σ (c₁ l)) = 0 := by
  have hs0 : ∀ l, constantCoeff (subst σ (c₁ l)) = 0 := fun l =>
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hσ0) hσ0 (hc0 l)
  have hρ0 : ∀ l, constantCoeff (subst σ (τ l)) = 0 := fun l =>
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hσ0) hσ0 (hτ0 l)
  have hF' : ∀ l, F l = subst (fun l => subst σ (τ l)) (F l) := fun l => by
    conv_lhs => rw [hF l]
    exact subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hτ0)
      (hasSubst_of_constantCoeff_zero hσ0) (F l)
  have h1 := linearPart_eq_one hρ0 hF' hdet
  rw [linearPart_subst hσ0] at h1
  have hd : (linearPart τ).det * (linearPart σ).det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
  have hn : ‖(linearPart τ).det‖ * ‖(linearPart σ).det‖ = 1 := by rw [← norm_mul, hd, norm_one]
  have ht := norm_det_linearPart_le hτi
  have hs := norm_det_linearPart_le hσi
  have hσn : ‖(linearPart σ).det‖ = 1 := by
    by_contra hne
    have hlt : ‖(linearPart σ).det‖ < 1 := lt_of_le_of_ne hs hne
    have : ‖(linearPart τ).det‖ * ‖(linearPart σ).det‖ < 1 := by
      calc _ ≤ 1 * ‖(linearPart σ).det‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hlt
    linarith
  refine ⟨⟨fun l => ⟨hasIntegralCoeffs_subst hσi hσ0 (hc₁.1 l).1, by rw [hs0, norm_zero]; exact one_pos⟩, ?_⟩, hs0⟩
  rw [constantCoeff_jacobian, linearPart_subst hσ0, Matrix.det_mul, norm_mul, hσn, mul_one, ← constantCoeff_jacobian]
  exact hc₁.2

variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma linearPart_map (h : P →+* Q) (c : Fin m → series m P) :
    linearPart (fun l => map h (c l)) = h.mapMatrix (linearPart c) := by
  ext a b; simp [linearPart, coeff_map]

lemma isAutomorphism_map (h : P →+* Q) (hh : ∀ x, ‖h x‖ = ‖x‖) {c : Fin m → series m P} (hc : IsAutomorphism c) :
    IsAutomorphism (fun l => map h (c l)) := by
  refine ⟨fun l => ⟨fun I => by rw [coeff_map, hh]; exact (hc.1 l).1 I, ?_⟩, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, hh, coeff_zero_eq_constantCoeff_apply]
    exact (hc.1 l).2
  · rw [constantCoeff_jacobian, linearPart_map, ← RingHom.map_det, hh, ← constantCoeff_jacobian]
    exact hc.2

lemma constantCoeff_map_eq_zero (h : P →+* Q) {c : Fin m → series m P} (hc : ∀ l, constantCoeff (c l) = 0) (l : Fin m) :
    constantCoeff (map h (c l)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hc, map_zero]

end

section
variable {k : Type u} [Field k]

abbrev mkExtension {A B : Type u} [NormedField A] [Algebra k A] [NormedField B] [IsUltrametricDist B]
    [Algebra k B] (hB : LargeAction k B) (f : A →ₐ[k] B) (hf : ∀ x, ‖f x‖ = ‖x‖) : FieldExtensionData k A :=
  ⟨B, hB, f, hf⟩

lemma mkExtension_apply {A B : Type u} [NormedField A] [Algebra k A] [NormedField B] [IsUltrametricDist B]
    [Algebra k B] (hB : LargeAction k B) (f : A →ₐ[k] B) (hf : ∀ x, ‖f x‖ = ‖x‖) (x : A) :
    (mkExtension hB f hf).i x = f x := rfl

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullCoordinateChange
