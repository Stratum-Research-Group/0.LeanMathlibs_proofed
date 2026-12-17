import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TranslationDifferenceOperator
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ}

noncomputable def substHom (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : BoundedSeries j P →+* BoundedSeries j P :=
  ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hτ hρ0 hρ1).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)
    (fun f => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ hρ0 hρ1.le f.2)).toRingHom

lemma coe_substHom (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (f : BoundedSeries j P) :
    ((substHom hτ hρ0 hρ1 f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f := rfl

lemma coe_substHom_iterate (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) (f : BoundedSeries j P) :
    (((substHom hτ hρ0 hρ1)^[n] f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[n] (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_substHom, ih]

lemma comp_iterate_eq_self_of_iterate_X (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hper : ∀ m, (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[p] (X m) = X m) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[p] f = f := by
  let τn : ℕ → Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun n m => (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[n] (X m)
  have hA : ∀ n, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (τn n) := by
    intro n
    induction n with
    | zero => exact fun m => ⟨Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m, by simp [τn, hρ0]⟩
    | succ n ih =>
      have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp hτ ih hρ0 hρ1.le
      convert this using 1
      funext m; simp only [τn]; rw [Function.iterate_succ_apply']
  have key : ∀ n, (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[n] f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (τn n) f := by
    intro n
    induction n with
    | zero => simp only [Function.iterate_zero, id]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self f).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hτ (hA n) hρ0 hρ1 hf]
      congr 1; funext m; simp only [τn]; rw [Function.iterate_succ_apply']
  rw [key p]
  have : τn p = fun m => X m := funext hper
  rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

variable (π : P)

noncomputable def substDifferenceOperator (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hπ0 : π ≠ 0)
    (hper : ∀ m, (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[p] (X m) = X m) : Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData (BoundedSeries j P) p where
  T := substHom hτ hρ0 hρ1
  π := algebraMap P (BoundedSeries j P) π
  D := fun f => algebraMap P (BoundedSeries j P) π⁻¹ * (substHom hτ hρ0 hρ1 f - f)
  hT := fun f => by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ0, map_one, one_mul]; ring
  hπ := fun x hx => by
    have : algebraMap P (BoundedSeries j P) π⁻¹ * (algebraMap P (BoundedSeries j P) π * x) = x := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hπ0, map_one, one_mul]
    rw [← this, hx, mul_zero]
  Dπ := by
    have : substHom hτ hρ0 hρ1 (algebraMap P (BoundedSeries j P) π) = algebraMap P (BoundedSeries j P) π := by
      apply Subtype.ext; rw [coe_substHom]
      show Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) π) = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) π
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]
    rw [this, sub_self, mul_zero]
  hp := fun f => Subtype.ext (by rw [coe_substHom_iterate, comp_iterate_eq_self_of_iterate_X hτ hρ0 hρ1 hper f.2])

lemma coe_substDifferenceOperator_D (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hπ0 : π ≠ 0)
    (hper : ∀ m, (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[p] (X m) = X m) (f : BoundedSeries j P) :
    (((substDifferenceOperator π hτ hρ0 hρ1 hπ0 hper).D f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      C π⁻¹ * (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  show ((algebraMap P (BoundedSeries j P) π⁻¹ * (substHom hτ hρ0 hρ1 f - f) : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, coe_substHom]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (π : P)

lemma isIntegralPerturbation_X_of_supNorm_sub_le (hπ0 : π ≠ 0) (hτi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m)) (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖π‖) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.IsIntegralPerturbation π (τ m) (X m) := by
  refine ⟨hτi m, Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m, C π⁻¹ * (τ m - X m), fun I => ?_, ?_⟩
  · have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (τ m - X m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, hτi m⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
    rw [coeff_C_mul, norm_mul, norm_inv]
    calc ‖π‖⁻¹ * ‖coeff I (τ m - X m)‖ ≤ ‖π‖⁻¹ * ‖π‖ :=
          mul_le_mul_of_nonneg_left ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb I).trans (hd m)) (inv_nonneg.2 (norm_nonneg _))
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hπ0)
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ0, map_one, one_mul]; ring

lemma norm_coeff_comp_sub_le (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hπ0 : π ≠ 0) (hπ1 : ‖π‖ ≤ 1)
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖π‖) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin j →₀ ℕ) :
    ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - f)‖ ≤ ‖π‖ * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  have hX : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun m => ⟨Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m, by simp⟩
  have hs1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hτ hρ0 hρ1 hf J
  have hs2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hX le_rfl zero_lt_one hf J
  have e : coeff J f = coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => X m) f) := by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  rw [map_sub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, ← hs1.tsum_sub hs2]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) (fun I => ?_)
  obtain ⟨-, -, R, hR, hRe⟩ := Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.IsIntegralPerturbation.monomialSubst hπ1 (isIntegralPerturbation_X_of_supNorm_sub_le π hπ0 (fun m => (hτ m).1) hd) I
  rw [← mul_sub, hRe, map_add, add_sub_cancel_left, coeff_C_mul, norm_mul, norm_mul, mul_comm]
  have h1 : ‖π‖ * ‖coeff J R‖ ≤ ‖π‖ :=
    le_trans (mul_le_mul_of_nonneg_left (hR J) (norm_nonneg _)) (by rw [mul_one])
  exact mul_le_mul h1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I) (norm_nonneg _) (norm_nonneg _)

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators
