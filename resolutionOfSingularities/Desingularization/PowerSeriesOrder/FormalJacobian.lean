import Desingularization.PowerSeriesOrder.IsometricTranslate
open MvPowerSeries

universe u
namespace Desingularization.FiniteGeneration.FormalPartialDerivatives
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma evalTsum_zero (g : PolydiscSeries j P) : evalTsum (fun _ => (0 : P)) g = constantCoeff g := by
  have h := constantCoeff_comp (fun m => (X m : PolydiscSeries j P)) g
  rw [comp_X_self] at h
  simpa using h.symm

lemma coeff_single_eq_constantCoeff_formalPartialDeriv (b : Fin j) (h : PolydiscSeries j P) :
    coeff (Finsupp.single b 1) h = constantCoeff (formalPartialDeriv b h) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalPartialDeriv]; simp

lemma formalPartialDeriv_mul (b : Fin j) (f g : PolydiscSeries j P) : formalPartialDeriv b (f * g) = f * formalPartialDeriv b g + g * formalPartialDeriv b f := by
  rw [formalPartialDeriv_eq_pderiv, formalPartialDeriv_eq_pderiv, formalPartialDeriv_eq_pderiv, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma formalPartialDeriv_pow_char [CharP P p] (b : Fin j) (f : PolydiscSeries j P) : formalPartialDeriv b (f ^ p) = 0 := by
  have : CharP (PolydiscSeries j P) p :=
    charP_of_injective_algebraMap (algebraMap P (PolydiscSeries j P)).injective p
  rw [formalPartialDeriv_eq_pderiv, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

variable (K' : Subfield P) (u : Fin j → K') (tay' : K' →+* PolydiscSeries j P)

theorem formalPartialDeriv_taylor [CharP P p] (hu : SpansOverPthPowers p u) (h5 : ∀ x I, coeff I (tay' x) ∈ K')
    (hc : ∀ x, constantCoeff (tay' x) = x) (hu' : ∀ m, tay' (u m) = C (u m : P) + X m)
    (b : Fin j) (x : K') :
    formalPartialDeriv b (tay' x) = tay' ⟨coeff (Finsupp.single b 1) (tay' x), h5 x _⟩ := by
  refine sub_eq_zero.1 (derivation_eq_zero_of_spansOverPthPowers (p := p) hu tay'
    (fun x => formalPartialDeriv b (tay' x) - tay' ⟨coeff (Finsupp.single b 1) (tay' x), h5 x _⟩)
    (fun x y => ?_) (fun x y => ?_) (fun m => ?_) (fun y => ?_) x)
  · have e : (⟨coeff (Finsupp.single b 1) (tay' (x + y)), h5 _ _⟩ : K') =
        ⟨coeff (Finsupp.single b 1) (tay' x), h5 _ _⟩ + ⟨coeff (Finsupp.single b 1) (tay' y), h5 _ _⟩ :=
      Subtype.ext (by simp [map_add])
    rw [e, map_add, map_add, formalPartialDeriv_add]; abel
  · have e : (⟨coeff (Finsupp.single b 1) (tay' (x * y)), h5 _ _⟩ : K') =
        x * ⟨coeff (Finsupp.single b 1) (tay' y), h5 _ _⟩ + y * ⟨coeff (Finsupp.single b 1) (tay' x), h5 _ _⟩ := by
      apply Subtype.ext
      simp only [Subfield.coe_add, Subfield.coe_mul]
      rw [map_mul, coeff_single_eq_constantCoeff_formalPartialDeriv, formalPartialDeriv_mul, map_add, map_mul, map_mul, ← coeff_single_eq_constantCoeff_formalPartialDeriv,
        ← coeff_single_eq_constantCoeff_formalPartialDeriv, hc, hc]
    rw [e, map_add, map_mul, map_mul, map_mul, formalPartialDeriv_mul]; ring
  · classical
    by_cases h : b = m
    · subst h
      have e : (⟨coeff (Finsupp.single b 1) (tay' (u b)), h5 _ _⟩ : K') = 1 :=
        Subtype.ext (by simp [hu', coeff_C, coeff_X])
      rw [e, map_one, hu', formalPartialDeriv_add, formalPartialDeriv_eq_pderiv, formalPartialDeriv_eq_pderiv, pderiv_C, pderiv_X_self, zero_add, sub_self]
    · have e : (⟨coeff (Finsupp.single b 1) (tay' (u m)), h5 _ _⟩ : K') = 0 := by
        apply Subtype.ext
        have hne : Finsupp.single b 1 ≠ Finsupp.single m 1 := fun h' =>
          h (Finsupp.single_left_injective one_ne_zero h')
        simp [hu', coeff_C, coeff_X, hne]
      rw [e, map_zero, hu', formalPartialDeriv_add, formalPartialDeriv_eq_pderiv, formalPartialDeriv_eq_pderiv, pderiv_C, pderiv_X_of_ne (Ne.symm h), add_zero,
        sub_zero]
  · have e : (⟨coeff (Finsupp.single b 1) (tay' (y ^ p)), h5 _ _⟩ : K') = 0 := by
      apply Subtype.ext
      show coeff (Finsupp.single b 1) (tay' (y ^ p)) = 0
      rw [map_pow, coeff_single_eq_constantCoeff_formalPartialDeriv, formalPartialDeriv_pow_char, map_zero]
    rw [e, map_zero, sub_zero, map_pow, formalPartialDeriv_pow_char]

theorem jacobian_taylor_eq_taylor_det [CharP P p] (hu : SpansOverPthPowers p u) (h5 : ∀ x I, coeff I (tay' x) ∈ K')
    (hc : ∀ x, constantCoeff (tay' x) = x) (hu' : ∀ m, tay' (u m) = C (u m : P) + X m)
    (xs : Fin j → K') :
    jacobian (fun m => tay' (xs m)) =
      tay' (Matrix.det (Matrix.of fun a b => (⟨coeff (Finsupp.single b 1) (tay' (xs a)), h5 _ _⟩ : K'))) := by
  rw [RingHom.map_det, jacobian]
  congr 1
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact formalPartialDeriv_taylor (p := p) K' u tay' hu h5 hc hu' b (xs a)

theorem hasConstantNorm_jacobian_of_constantCoeff_ne_zero [CharP P p] (hu : SpansOverPthPowers p u) (h5 : ∀ x I, coeff I (tay' x) ∈ K')
    (hc : ∀ x, constantCoeff (tay' x) = x) (hu' : ∀ m, tay' (u m) = C (u m : P) + X m)
    (hle : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖(x : P)‖) (xs : Fin j → K')
    (h0 : constantCoeff (jacobian fun m => tay' (xs m)) ≠ 0) : HasConstantNorm (jacobian fun m => tay' (xs m)) := by
  rw [jacobian_taylor_eq_taylor_det (p := p) K' u tay' hu h5 hc hu' xs] at h0 ⊢
  refine ⟨h0, fun I => ?_⟩
  rw [hc]; exact hle _ I
end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem constantCoeff_jacobian_subst {w f : Fin j → PolydiscSeries j P} (hw : ∀ m, HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    (hf : ∀ m, HasBoundedCoeffs (f m)) :
    constantCoeff (jacobian fun a => subst w (f a)) = constantCoeff (jacobian f) * constantCoeff (jacobian w) := by
  have hA : IsAdmissibleSubst 0 w := fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]⟩
  have hcs : ∀ a, subst w (f a) = comp w (f a) := fun a =>
    (comp_eq_subst (fun m => (hw m).2) _).symm
  have hc0 : ∀ g, constantCoeff (comp w g) = constantCoeff g := by
    intro g; rw [constantCoeff_comp]; simp only [(hw _).2]; exact evalTsum_zero g
  simp only [jacobian, hcs]
  rw [RingHom.map_det, RingHom.map_det, RingHom.map_det, ← Matrix.det_mul]
  congr 1
  refine Matrix.ext fun a b => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
    formalPartialDeriv_comp hA le_rfl zero_lt_one (hf a) b, map_sum, map_mul, hc0]
end

end Desingularization.FiniteGeneration.FormalPartialDerivatives
