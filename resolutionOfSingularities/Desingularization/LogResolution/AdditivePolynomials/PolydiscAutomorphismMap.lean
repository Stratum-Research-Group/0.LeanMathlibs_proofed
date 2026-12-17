import Desingularization.LogResolution.AdditivePolynomials.DescentLevelSameBlock
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (i : P →+* Q)

lemma norm_coeff_map (hi : ∀ x, ‖i x‖ = ‖x‖) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    ‖coeff I (map i f)‖ = ‖coeff I f‖ := by rw [coeff_map, hi]

lemma supNorm_map (hi : ∀ x, ‖i x‖ = ‖x‖) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.supNorm (map i f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm; congr 1; ext I; exact norm_coeff_map i hi f I

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma norm_evalTsum_of_hasConstantNorm {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f‖ = ‖constantCoeff f‖ := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨_, hf.2⟩
  have hc0 : 0 < ‖constantCoeff f‖ := norm_pos_iff.2 hf.1
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ ‖constantCoeff f‖ 1 (f - C (constantCoeff f)) := by
    intro J
    rw [map_sub, coeff_C]
    by_cases hJ : J = 0
    · subst hJ; simp [coeff_zero_eq_constantCoeff_apply]; positivity
    · rw [if_neg hJ, sub_zero]
      have : 1 - J.degree = 0 := by
        have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
        omega
      rw [this, pow_zero, mul_one]; exact hf.2 J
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
    rw [AlgHom.map_det]; rfl
  rw [h1]
  show _ = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hτ hρ0 hρ1 M0.det
  rw [AlgHom.map_det]; rfl

lemma hasBoundedCoeffs_jacobian {σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (σ' a)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian σ') := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian; rw [Matrix.det_apply]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> rw [h]
    · rw [one_smul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hσ _) _
    · rw [Units.neg_smul, one_smul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hσ _) _)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
lemma hasIntegralCoeffs_X (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  classical
  rw [coeff_X]; split_ifs <;> simp

lemma hasIntegralCoeffs_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  classical
  rw [coeff_C]; split_ifs
  · exact hc
  · simp

lemma hasIntegralCoeffs_sub {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f - g) := fun I => by
  rw [map_sub, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (by rw [norm_neg]; exact hg I))

lemma isCoeffBoundedPow_one_one_of_constantCoeff_eq_zero {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs h) (h0 : constantCoeff h = 0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 1 1 h := fun J => by
  by_cases hJ : J = 0
  · subst hJ; rw [coeff_zero_eq_constantCoeff_apply, h0, norm_zero]; positivity
  · have h1 : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
    have : 1 - J.degree = 0 := by omega
    rw [this, pow_zero, mul_one]; exact hh J

variable [CompleteSpace P]

lemma norm_constantCoeff_comp_eq_one {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) (h1 : ‖constantCoeff g‖ = 1) : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g)‖ = 1 := by
  set g0 := constantCoeff g with hg0
  have hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (g - C g0) := hasIntegralCoeffs_sub hg (hasIntegralCoeffs_C h1.le)
  have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g = C g0 + Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (g - C g0) := by
    conv_lhs => rw [show g = C g0 + (g - C g0) by ring]
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) ⟨1, hh⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]
  have hsmall : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (g - C g0))‖ ≤ ρ := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hτ hρ0 hρ1.le zero_le_one
      (isCoeffBoundedPow_one_one_of_constantCoeff_eq_zero hh (by rw [map_sub, constantCoeff_C, hg0, sub_self]) hρ0) 0
    simpa [coeff_zero_eq_constantCoeff_apply] using this
  rw [e, map_add, constantCoeff_C, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, h1]
  · exact max_eq_left (hsmall.trans hρ1.le)
  · rw [h1]; exact (hsmall.trans_lt hρ1).ne'

end

end Desingularization.LogResolution.AnalyticFrames.FiberAtZero
