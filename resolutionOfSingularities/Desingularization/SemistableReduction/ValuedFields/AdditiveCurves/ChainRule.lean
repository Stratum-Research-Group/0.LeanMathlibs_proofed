import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.PartialDerivative
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {ρ : ℝ} {τ : Fin j → GlobalFrames.series j P}

lemma pderiv_aeval (τ : Fin j → GlobalFrames.series j P) (p : MvPolynomial (Fin j) P) (m : Fin j) :
    pairing m (MvPolynomial.aeval τ p) =
      ∑ a, MvPolynomial.aeval τ (MvPolynomial.pderiv a p) * pairing m (τ a) := by
  rw [pderiv_eq, mvPolynomial_pderiv_aeval]
  simp only [pderiv_eq]

lemma pderiv_mem_filtration (hτ : IsAdmissible ρ τ) (m a : Fin j) : filtration ρ 1 0 (pairing m (τ a)) :=
  mem_filtration_of_hasBoundedCoeffs (isIntegral_pderiv (hτ a).1 m)

theorem pderiv_comp (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f : GlobalFrames.series j P} (hf : IsBounded f)
    (m : Fin j) : pairing m (GlobalFrames.comparison τ f) = ∑ a, GlobalFrames.comparison τ (pairing a f) * pairing m (τ a) := by
  rw [← sub_eq_zero]
  have hA := supNorm_nonneg f
  refine eq_zero_of_mem_filtration (C := supNorm f) (fun N => ?_) hρ0 hρ1
  set p : GlobalFrames.series j P := (truncate N f : GlobalFrames.series j P) with hp
  set r := f - p with hr
  have hpB : IsBounded p := isBounded_trunc hf N
  have hrB : IsBounded r := hasBoundedCoeffs_sub_truncate hf N
  have hfr : f = p + r := by rw [hr, add_sub_cancel]
  have hrF : filtration ρ (supNorm f) (N + 1) r :=
    mem_filtration_of_support (fun I => (norm_coeff_sub_trunc_le N f I).trans (norm_coeff_le_supNorm hf I)) (support_sub_trunc N f) hρ0
  have e1 : pairing m (GlobalFrames.comparison τ f) =
      ∑ a, MvPolynomial.aeval τ (MvPolynomial.pderiv a (truncate N f)) * pairing m (τ a) +
        pairing m (GlobalFrames.comparison τ r) := by
    rw [← pderiv_aeval, ← comp_coe, ← hp, ← pderiv_add, ← comp_add hτ hρ0 hρ1 hpB hrB, ← hfr]
  have e2 : ∀ a, GlobalFrames.comparison τ (pairing a f) * pairing m (τ a) =
      MvPolynomial.aeval τ (MvPolynomial.pderiv a (truncate N f)) * pairing m (τ a) +
        GlobalFrames.comparison τ (pairing a r) * pairing m (τ a) := fun a => by
    rw [← comp_coe, ← pderiv_coe, ← hp, ← add_mul, ← comp_add hτ hρ0 hρ1 (isBounded_pderiv hpB a)
      (isBounded_pderiv hrB a), ← pderiv_add, ← hfr]
  rw [e1, Finset.sum_congr rfl (fun a _ => e2 a), Finset.sum_add_distrib, add_sub_add_left_eq_sub]
  refine filtration.sub ((mem_filtration_comp hτ hρ0 hρ1.le hA hrF).pderiv m) (filtration.sum hA hρ0 _ _ fun a _ => ?_)
  have := ((mem_filtration_comp hτ hρ0 hρ1.le hA (hrF.pderiv a))).mul (pderiv_mem_filtration hτ m a) hρ0 hρ1.le hA zero_le_one
  rwa [mul_one, Nat.add_zero] at this

theorem jacobian_comp {σ' : Fin j → GlobalFrames.series j P} (hτ : IsAdmissible ρ τ) (hσ : IsAdmissible ρ σ') (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    GlobalFrames.jacobian (fun a => GlobalFrames.comparison τ (σ' a)) = GlobalFrames.comparison τ (GlobalFrames.jacobian σ') * GlobalFrames.jacobian τ := by
  have hent : (Matrix.of fun a b => pairing b (GlobalFrames.comparison τ (σ' a))) =
      (Matrix.of fun a c => GlobalFrames.comparison τ (pairing c (σ' a))) * Matrix.of fun c b => pairing b (τ c) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply, pderiv_comp hτ hρ0 hρ1 (hσ.isBounded a)]
    rfl
  unfold GlobalFrames.jacobian
  rw [hent, Matrix.det_mul]
  congr 1
  let M0 : Matrix (Fin j) (Fin j) (bounded (Fin j) P) :=
    Matrix.of fun a c => ⟨pairing c (σ' a), isBounded_pderiv (hσ.isBounded a) c⟩
  have h1 : (Matrix.of fun a c => pairing c (σ' a)).det = (bounded (Fin j) P).val M0.det := by
    rw [AlgHom.map_det]; rfl
  rw [h1]
  show _ = comparisonHom hτ hρ0 hρ1 M0.det
  rw [AlgHom.map_det]; rfl

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
