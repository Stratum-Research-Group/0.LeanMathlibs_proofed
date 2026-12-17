import Desingularization.SemistableReduction.TaylorPolydiscs.QuotientIsometry
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.AdmissibleSubstitutions

section
variable {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] [hp : Fact p.Prime] [CharP P p]
  [PerfectRing P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma constantCoeff_jac_taylor_sub_C_eq_toGaussField (w : Fin j → G.O) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => G.taylor (G.ψ (w m)) - C (G.ψ (w m))) =
      toGaussField G (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (isBounded_jacobian fun m => isBounded_coe G (w m)) := by
  classical
  let M0 : Matrix (Fin j) (Fin j) G.O :=
    Matrix.of fun a b => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), mem_of_isBounded G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (isBounded_coe G (w a)) b)⟩
  have h1 : (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = G.O.val M0.det := by
    unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian; rw [AlgHom.map_det]; rfl
  have h2 : toGaussField G (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (isBounded_jacobian fun m => isBounded_coe G (w m)) = G.ψ M0.det := by
    unfold toGaussField; congr 1; exact Subtype.ext h1
  rw [h2, RingHom.map_det]
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian; rw [RingHom.map_det]
  congr 1; ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M0]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, zero_add, map_sub, coeff_C,
    if_neg (by simp [Finsupp.single_eq_zero])]
  have := coeff_single_taylor_toGaussField G (isBounded_coe G (w a)) b
  rw [sub_zero]
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add, Nat.cast_one, one_mul]
  exact this

end

section

lemma admissible_and_coeffwiseClose_of_isAut {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {ρ : ℝ}
    {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max ρ 0) δ ∧ ∀ m, CoeffwiseClose (max ρ 0) (δ m) (X m) := by
  have hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m - X m) := fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, (h.1.1 m).1⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  refine ⟨fun m => ⟨(h.1.1 m).1, ?_⟩, fun m I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hb m) I).trans ((h.2 m).trans (le_max_left _ _))⟩
  have : constantCoeff (δ m) = coeff 0 (δ m - X m) := by
    rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_X, sub_zero]
  rw [this]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hb m) 0).trans ((h.2 m).trans (le_max_left _ _))

lemma comp_sub_C {j : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {ρ : ℝ}
    {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (c : E) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (F - C c) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F - C c := by
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hF (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c)
  rw [sub_add_cancel, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C] at this
  rw [this, add_sub_cancel_right]

end
end Desingularization.SemistableReduction.UniversalPolydiscs.AdmissibleSubstitutions
