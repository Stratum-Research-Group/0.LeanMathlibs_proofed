import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerFlattening
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (i : P →+* Q)

lemma norm_coeff_map (hi : ∀ x, ‖i x‖ = ‖x‖) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    ‖coeff I (map i f)‖ = ‖coeff I f‖ := by rw [coeff_map, hi]

lemma hasBoundedCoeffs_map (hi : ∀ x, ‖i x‖ = ‖x‖) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map i f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [norm_coeff_map i hi]; exact hC I⟩

lemma hasIntegralCoeffs_map (hi : ∀ x, ‖i x‖ = ‖x‖) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map i f) :=
  fun I => by rw [norm_coeff_map i hi]; exact hf I

lemma supNorm_map (hi : ∀ x, ‖i x‖ = ‖x‖) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.supNorm (map i f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  congr 1
  ext I
  exact norm_coeff_map i hi f I

lemma map_monomialSubst (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    map i (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => map i (τ m)) I := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Finsupp.prod
  rw [map_prod]
  simp only [map_pow]

lemma map_formalPartialDeriv (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : map i (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (map i f) := by
  ext I
  rw [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_map, map_mul, map_natCast]

lemma map_jacobian (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : map i (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ) = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => map i (τ m) := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, map_formalPartialDeriv]

lemma isAdmissibleSubst_map (hi : ∀ x, ‖i x‖ = ‖x‖) {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ fun m => map i (τ m) := fun m =>
  ⟨hasIntegralCoeffs_map i hi (h m).1, by rw [constantCoeff_map, hi]; exact (h m).2⟩

lemma isPolydiscAutomorphism_map (hi : ∀ x, ‖i x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism fun m => map i (τ m) :=
  ⟨fun m => ⟨hasIntegralCoeffs_map i hi (h.1 m).1, by rw [constantCoeff_map, hi]; exact (h.1 m).2⟩, by
    rw [← map_jacobian, constantCoeff_map, hi]; exact h.2⟩

lemma continuous_of_norm_map_eq (hi : ∀ x, ‖i x‖ = ‖x‖) : Continuous i :=
  AddMonoidHomClass.continuous_of_bound i 1 fun x => by rw [hi, one_mul]

variable [IsUltrametricDist P] [CompleteSpace P]

lemma map_comp (hi : ∀ x, ‖i x‖ = ‖x‖) {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (τ m)) (map i f) := by
  ext J
  rw [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp,
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hτ hρ0 hρ1 hf J).map_tsum i (continuous_of_norm_map_eq i hi)]
  congr 1
  ext I
  rw [map_mul, ← coeff_map, ← coeff_map, map_monomialSubst]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma evalTsum_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum (fun _ => (0 : P)) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero, mul_one, coeff_zero_eq_constantCoeff_apply]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h
      push Not at h
      exact hI (Finsupp.ext h)
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun _ => (0 : P)) I = 0 := by
      unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) (zero_pow hm)
    rw [this, mul_zero]

lemma constantCoeff_comp {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← evalTsum_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hτ hρ0 hρ1 (fun _ => by simpa using hρ0) hf]
  simp only [evalTsum_zero]

lemma norm_evalTsum_of_hasConstantNorm {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f‖ = ‖constantCoeff f‖ := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨_, hf.2⟩
  have hc0 : 0 < ‖constantCoeff f‖ := norm_pos_iff.2 hf.1
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ ‖constantCoeff f‖ 1 (f - C (constantCoeff f)) := by
    intro J
    rw [map_sub, coeff_C]
    by_cases hJ : J = 0
    · subst hJ
      simp [coeff_zero_eq_constantCoeff_apply]
      positivity
    · rw [if_neg hJ, sub_zero]
      have : 1 - J.degree = 0 := by
        have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
        omega
      rw [this, pow_zero, mul_one]
      exact hf.2 J
  have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hρ (norm_nonneg _) hfil
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub ha hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, pow_one] at h1
  have hlt : ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f - constantCoeff f‖ < ‖constantCoeff f‖ :=
    lt_of_le_of_lt h1 (by nlinarith)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := Desingularization.NonarchimedeanAnalysis.evalTsum a f - constantCoeff f)
    (y := constantCoeff f) hlt.ne
  rw [sub_add_cancel] at this
  rw [this, max_eq_right hlt.le]

theorem jacobian_comp {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ)
    (hσ : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (σ' a)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ' a)) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian σ') * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ := by
  have hent : (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ' a))) =
      (Matrix.of fun a c => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (σ' a))) * Matrix.of fun c b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (τ c) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp hτ hρ0 hρ1 (hσ a)]
    rfl
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [hent, Matrix.det_mul]
  congr 1
  let M0 : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
    Matrix.of fun a c => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (σ' a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hσ a) c⟩
  have h1 : (Matrix.of fun a c => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (σ' a)).det = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val M0.det := by
    rw [AlgHom.map_det]
    rfl
  rw [h1]
  show _ = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hτ hρ0 hρ1 M0.det
  rw [AlgHom.map_det]
  rfl

lemma hasBoundedCoeffs_jacobian {σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (σ' a)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian σ') := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [Matrix.det_apply]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> rw [h]
    · rw [one_smul]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hσ _) _
    · rw [Units.neg_smul, one_smul]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hσ _) _)

lemma supNorm_of_hasConstantNorm {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) : Desingularization.NonarchimedeanAnalysis.supNorm f = ‖constantCoeff f‖ :=
  le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) hf.2) (by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ⟨_, hf.2⟩ 0)

end
end Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity
