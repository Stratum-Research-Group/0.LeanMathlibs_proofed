import Desingularization.SemistableReduction.InitialFrames.LinearParts
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.IsometricConjugation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem isAutomorphism_subst_of_eq_subst_subst {c₁ σ τ F : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hc₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism c₁) (hc0 : ∀ l, constantCoeff (c₁ l) = 0)
    (hσi : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (σ a)) (hσ0 : ∀ a, constantCoeff (σ a) = 0)
    (hτi : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ a)) (hτ0 : ∀ a, constantCoeff (τ a) = 0)
    (hF : ∀ l, F l = subst σ (subst τ (F l))) (hdet : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) ≠ 0) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun l => subst σ (c₁ l)) ∧ ∀ l, constantCoeff (subst σ (c₁ l)) = 0 := by
  have hs0 : ∀ l, constantCoeff (subst σ (c₁ l)) = 0 := fun l =>
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hσ0) hσ0 (hc0 l)
  have hρ0 : ∀ l, constantCoeff (subst σ (τ l)) = 0 := fun l =>
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hσ0) hσ0 (hτ0 l)
  have hF' : ∀ l, F l = subst (fun l => subst σ (τ l)) (F l) := fun l => by
    conv_lhs => rw [hF l]
    exact subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hτ0)
      (hasSubst_of_constantCoeff_zero hσ0) (F l)
  have h1 := linearPart_eq_one_of_eq_subst hρ0 hF' hdet
  rw [linearPart_subst hσ0] at h1
  have hd : (linearPart τ).det * (linearPart σ).det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
  have hn : ‖(linearPart τ).det‖ * ‖(linearPart σ).det‖ = 1 := by rw [← norm_mul, hd, norm_one]
  have ht := norm_det_linearPart_le_one hτi
  have hs := norm_det_linearPart_le_one hσi
  have hσn : ‖(linearPart σ).det‖ = 1 := by
    by_contra hne
    have hlt : ‖(linearPart σ).det‖ < 1 := lt_of_le_of_ne hs hne
    have : ‖(linearPart τ).det‖ * ‖(linearPart σ).det‖ < 1 := by
      calc _ ≤ 1 * ‖(linearPart σ).det‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hlt
    linarith
  refine ⟨⟨fun l => ⟨isIntegral_subst hσi hσ0 (hc₁.1 l).1, by rw [hs0, norm_zero]; exact one_pos⟩, ?_⟩, hs0⟩
  rw [constantCoeff_jacobian_eq_det_linearPart, linearPart_subst hσ0, Matrix.det_mul, norm_mul, hσn, mul_one, ← constantCoeff_jacobian_eq_det_linearPart]
  exact hc₁.2

variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma linearPart_map (h : P →+* Q) (c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    linearPart (fun l => map h (c l)) = h.mapMatrix (linearPart c) := by
  ext a b; simp [linearPart, coeff_map]

lemma isAutomorphism_map_of_isometry (h : P →+* Q) (hh : ∀ x, ‖h x‖ = ‖x‖) {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism c) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun l => map h (c l)) := by
  refine ⟨fun l => ⟨fun I => by rw [coeff_map, hh]; exact (hc.1 l).1 I, ?_⟩, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, hh, coeff_zero_eq_constantCoeff_apply]
    exact (hc.1 l).2
  · rw [constantCoeff_jacobian_eq_det_linearPart, linearPart_map, ← RingHom.map_det, hh, ← constantCoeff_jacobian_eq_det_linearPart]
    exact hc.2

lemma constantCoeff_map_eq_zero (h : P →+* Q) {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hc : ∀ l, constantCoeff (c l) = 0) (l : Fin m) :
    constantCoeff (map h (c l)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hc, map_zero]

end

section
variable {k : Type u} [Field k]

abbrev extensionOfIsometry {A B : Type u} [NormedField A] [Algebra k A] [NormedField B] [IsUltrametricDist B]
    [Algebra k B] (hB : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k B) (f : A →ₐ[k] B) (hf : ∀ x, ‖f x‖ = ‖x‖) : BigIsometricExtension k A :=
  ⟨B, hB, f, hf⟩

lemma extensionOfIsometry_embedding_apply {A B : Type u} [NormedField A] [Algebra k A] [NormedField B] [IsUltrametricDist B]
    [Algebra k B] (hB : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k B) (f : A →ₐ[k] B) (hf : ∀ x, ‖f x‖ = ‖x‖) (x : A) :
    (extensionOfIsometry hB f hf).i x = f x := rfl

end

end Desingularization.SemistableReduction.AffinoidFrames.IsometricConjugation
