import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.CloseConjugates
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PartialDerivatives
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma eval_zero_point (g : series j P) : evalAt (fun _ => (0 : P)) g = constantCoeff g := by
  have h := const_comp (fun m => (X m : series j P)) g
  rw [comp_X_eq_self] at h
  simpa using h.symm

lemma coeff_single_eq (b : Fin j) (h : series j P) :
    coeff (Finsupp.single b 1) h = constantCoeff (pairing b h) := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv]; simp

lemma partialDerivative_mul (b : Fin j) (f g : series j P) : pairing b (f * g) = f * pairing b g + g * pairing b f := by
  rw [pderiv_eq, pderiv_eq, pderiv_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma partialDerivative_pow_char [CharP P p] (b : Fin j) (f : series j P) : pairing b (f ^ p) = 0 := by
  have : CharP (series j P) p :=
    charP_of_injective_algebraMap (algebraMap P (series j P)).injective p
  rw [pderiv_eq, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

variable (K' : Subfield P) (u : Fin j → K') (tay' : K' →+* series j P)

theorem partialDerivative_expansion [CharP P p] (hu : decomposition p u) (h5 : ∀ x I, coeff I (tay' x) ∈ K')
    (hc : ∀ x, constantCoeff (tay' x) = x) (hu' : ∀ m, tay' (u m) = C (u m : P) + X m)
    (b : Fin j) (x : K') :
    pairing b (tay' x) = tay' ⟨coeff (Finsupp.single b 1) (tay' x), h5 x _⟩ := by
  refine sub_eq_zero.1 (derivation_ext_of_decomposition (p := p) hu tay'
    (fun x => pairing b (tay' x) - tay' ⟨coeff (Finsupp.single b 1) (tay' x), h5 x _⟩)
    (fun x y => ?_) (fun x y => ?_) (fun m => ?_) (fun y => ?_) x)
  · have e : (⟨coeff (Finsupp.single b 1) (tay' (x + y)), h5 _ _⟩ : K') =
        ⟨coeff (Finsupp.single b 1) (tay' x), h5 _ _⟩ + ⟨coeff (Finsupp.single b 1) (tay' y), h5 _ _⟩ :=
      Subtype.ext (by simp [map_add])
    rw [e, map_add, map_add, pderiv_add]; abel
  · have e : (⟨coeff (Finsupp.single b 1) (tay' (x * y)), h5 _ _⟩ : K') =
        x * ⟨coeff (Finsupp.single b 1) (tay' y), h5 _ _⟩ + y * ⟨coeff (Finsupp.single b 1) (tay' x), h5 _ _⟩ := by
      apply Subtype.ext
      simp only [Subfield.coe_add, Subfield.coe_mul]
      rw [map_mul, coeff_single_eq, partialDerivative_mul, map_add, map_mul, map_mul, ← coeff_single_eq,
        ← coeff_single_eq, hc, hc]
    rw [e, map_add, map_mul, map_mul, map_mul, partialDerivative_mul]; ring
  · classical
    by_cases h : b = m
    · subst h
      have e : (⟨coeff (Finsupp.single b 1) (tay' (u b)), h5 _ _⟩ : K') = 1 :=
        Subtype.ext (by simp [hu', coeff_C, coeff_X])
      rw [e, map_one, hu', pderiv_add, pderiv_eq, pderiv_eq, pderiv_C, pderiv_X_self, zero_add, sub_self]
    · have e : (⟨coeff (Finsupp.single b 1) (tay' (u m)), h5 _ _⟩ : K') = 0 := by
        apply Subtype.ext
        have hne : Finsupp.single b 1 ≠ Finsupp.single m 1 := fun h' =>
          h (Finsupp.single_left_injective one_ne_zero h')
        simp [hu', coeff_C, coeff_X, hne]
      rw [e, map_zero, hu', pderiv_add, pderiv_eq, pderiv_eq, pderiv_C, pderiv_X_of_ne (Ne.symm h), add_zero,
        sub_zero]
  · have e : (⟨coeff (Finsupp.single b 1) (tay' (y ^ p)), h5 _ _⟩ : K') = 0 := by
      apply Subtype.ext
      show coeff (Finsupp.single b 1) (tay' (y ^ p)) = 0
      rw [map_pow, coeff_single_eq, partialDerivative_pow_char, map_zero]
    rw [e, map_zero, sub_zero, map_pow, partialDerivative_pow_char]

theorem jacobian_expansion [CharP P p] (hu : decomposition p u) (h5 : ∀ x I, coeff I (tay' x) ∈ K')
    (hc : ∀ x, constantCoeff (tay' x) = x) (hu' : ∀ m, tay' (u m) = C (u m : P) + X m)
    (xs : Fin j → K') :
    jacobian (fun m => tay' (xs m)) =
      tay' (Matrix.det (Matrix.of fun a b => (⟨coeff (Finsupp.single b 1) (tay' (xs a)), h5 _ _⟩ : K'))) := by
  rw [RingHom.map_det, jacobian]
  congr 1
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact partialDerivative_expansion (p := p) K' u tay' hu h5 hc hu' b (xs a)

theorem jacobian_criterion [CharP P p] (hu : decomposition p u) (h5 : ∀ x I, coeff I (tay' x) ∈ K')
    (hc : ∀ x, constantCoeff (tay' x) = x) (hu' : ∀ m, tay' (u m) = C (u m : P) + X m)
    (hle : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖(x : P)‖) (xs : Fin j → K')
    (h0 : constantCoeff (jacobian fun m => tay' (xs m)) ≠ 0) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian fun m => tay' (xs m)) := by
  rw [jacobian_expansion (p := p) K' u tay' hu h5 hc hu' xs] at h0 ⊢
  refine ⟨h0, fun I => ?_⟩
  rw [hc]; exact hle _ I
end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem jacobian_subst_const {w f : Fin j → series j P} (hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0)
    (hf : ∀ m, IsBounded (f m)) :
    constantCoeff (jacobian fun a => subst w (f a)) = constantCoeff (jacobian f) * constantCoeff (jacobian w) := by
  have hA : IsAdmissible 0 w := fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]⟩
  have hcs : ∀ a, subst w (f a) = comparison w (f a) := fun a =>
    (comp_eq_subst (fun m => (hw m).2) _).symm
  have hc0 : ∀ g, constantCoeff (comparison w g) = constantCoeff g := by
    intro g; rw [const_comp]; simp only [(hw _).2]; exact eval_zero_point g
  simp only [jacobian, hcs]
  rw [RingHom.map_det, RingHom.map_det, RingHom.map_det, ← Matrix.det_mul]
  congr 1
  refine Matrix.ext fun a b => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
    pderiv_comp hA le_rfl zero_lt_one (hf a) b, map_sum, map_mul, hc0]
end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PartialDerivatives
