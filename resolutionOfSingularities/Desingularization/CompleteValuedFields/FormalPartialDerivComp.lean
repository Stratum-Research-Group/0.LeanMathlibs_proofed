import Desingularization.CompleteValuedFields.FormalPartialDeriv
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {ρ : ℝ} {τ : Fin j → Polydisc.PolydiscSeries j P}

lemma formalPartialDeriv_aeval (τ : Fin j → Polydisc.PolydiscSeries j P) (p : MvPolynomial (Fin j) P) (m : Fin j) :
    formalPartialDeriv m (MvPolynomial.aeval τ p) =
      ∑ a, MvPolynomial.aeval τ (MvPolynomial.pderiv a p) * formalPartialDeriv m (τ a) := by
  rw [formalPartialDeriv_eq_pderiv, pderiv_aeval]; simp only [formalPartialDeriv_eq_pderiv]

lemma isCoeffBoundedPow_formalPartialDeriv_of_isAdmissibleSubst (hτ : IsAdmissibleSubst ρ τ) (m a : Fin j) : IsCoeffBoundedPow ρ 1 0 (formalPartialDeriv m (τ a)) :=
  isCoeffBoundedPow_exponent_zero_of_norm_coeff_le (hasIntegralCoeffs_formalPartialDeriv (hτ a).1 m)

theorem formalPartialDeriv_comp (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f : Polydisc.PolydiscSeries j P} (hf : HasBoundedCoeffs f)
    (m : Fin j) : formalPartialDeriv m (Polydisc.comp τ f) = ∑ a, Polydisc.comp τ (formalPartialDeriv a f) * formalPartialDeriv m (τ a) := by
  rw [← sub_eq_zero]
  have hA := supNorm_nonneg f
  refine eq_zero_of_forall_isCoeffBoundedPow (C := supNorm f) (fun N => ?_) hρ0 hρ1
  set p : Polydisc.PolydiscSeries j P := (truncBox N f : Polydisc.PolydiscSeries j P) with hp
  set r := f - p with hr
  have hpB : HasBoundedCoeffs p := hasBoundedCoeffs_truncBox hf N
  have hrB : HasBoundedCoeffs r := hasBoundedCoeffs_sub_truncBox hf N
  have hfr : f = p + r := by rw [hr, add_sub_cancel]
  have hrF : IsCoeffBoundedPow ρ (supNorm f) (N + 1) r :=
    isCoeffBoundedPow_of_hasOrderAtLeast (fun I => (norm_coeff_sub_truncBox_le N f I).trans (norm_coeff_le_supNorm hf I)) (hasOrderAtLeast_sub_truncBox N f) hρ0
  have e1 : formalPartialDeriv m (Polydisc.comp τ f) =
      ∑ a, MvPolynomial.aeval τ (MvPolynomial.pderiv a (truncBox N f)) * formalPartialDeriv m (τ a) +
        formalPartialDeriv m (Polydisc.comp τ r) := by
    rw [← formalPartialDeriv_aeval, ← comp_coe, ← hp, ← formalPartialDeriv_add, ← comp_add hτ hρ0 hρ1 hpB hrB, ← hfr]
  have e2 : ∀ a, Polydisc.comp τ (formalPartialDeriv a f) * formalPartialDeriv m (τ a) =
      MvPolynomial.aeval τ (MvPolynomial.pderiv a (truncBox N f)) * formalPartialDeriv m (τ a) +
        Polydisc.comp τ (formalPartialDeriv a r) * formalPartialDeriv m (τ a) := fun a => by
    rw [← comp_coe, ← formalPartialDeriv_coe, ← hp, ← add_mul, ← comp_add hτ hρ0 hρ1 (hasBoundedCoeffs_formalPartialDeriv hpB a)
      (hasBoundedCoeffs_formalPartialDeriv hrB a), ← formalPartialDeriv_add, ← hfr]
  rw [e1, Finset.sum_congr rfl (fun a _ => e2 a), Finset.sum_add_distrib, add_sub_add_left_eq_sub]
  refine IsCoeffBoundedPow.sub ((isCoeffBoundedPow_comp hτ hρ0 hρ1.le hA hrF).formalPartialDeriv m) (IsCoeffBoundedPow.sum hA hρ0 _ _ fun a _ => ?_)
  have := ((isCoeffBoundedPow_comp hτ hρ0 hρ1.le hA (hrF.formalPartialDeriv a))).mul (isCoeffBoundedPow_formalPartialDeriv_of_isAdmissibleSubst hτ m a) hρ0 hρ1.le hA zero_le_one
  rwa [mul_one, Nat.add_zero] at this

theorem jacobian_comp {σ' : Fin j → Polydisc.PolydiscSeries j P} (hτ : IsAdmissibleSubst ρ τ) (hσ : IsAdmissibleSubst ρ σ') (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Polydisc.jacobian (fun a => Polydisc.comp τ (σ' a)) = Polydisc.comp τ (Polydisc.jacobian σ') * Polydisc.jacobian τ := by
  have hent : (Matrix.of fun a b => formalPartialDeriv b (Polydisc.comp τ (σ' a))) =
      (Matrix.of fun a c => Polydisc.comp τ (formalPartialDeriv c (σ' a))) * Matrix.of fun c b => formalPartialDeriv b (τ c) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply, formalPartialDeriv_comp hτ hρ0 hρ1 (hσ.hasBoundedCoeffs a)]
    rfl
  unfold Polydisc.jacobian
  rw [hent, Matrix.det_mul]
  congr 1
  let M0 : Matrix (Fin j) (Fin j) (boundedSeries (Fin j) P) :=
    Matrix.of fun a c => ⟨formalPartialDeriv c (σ' a), hasBoundedCoeffs_formalPartialDeriv (hσ.hasBoundedCoeffs a) c⟩
  have h1 : (Matrix.of fun a c => formalPartialDeriv c (σ' a)).det = (boundedSeries (Fin j) P).val M0.det := by
    rw [AlgHom.map_det]; rfl
  rw [h1]
  show _ = substAlgHom hτ hρ0 hρ1 M0.det
  rw [AlgHom.map_det]; rfl

end

end Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
