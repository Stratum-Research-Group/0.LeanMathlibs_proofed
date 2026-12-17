import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleDegrees
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility

section
variable {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] [hp : Fact p.Prime] [CharP P p]
  [PerfectRing P p] (G : GlobalFrame p j P)

lemma jacobian_taylor (w : Fin j → G.O) :
    constantCoeff (jacobian fun m => G.taylor (G.ψ (w m)) - C (G.ψ (w m))) =
      chartMap G (jacobian fun m => (w m : series j P)) (isBounded_jacobian fun m => hasBoundedCoeffs_of_isBigO G (w m)) := by
  classical
  let M0 : Matrix (Fin j) (Fin j) G.O :=
    Matrix.of fun a b => ⟨pairing b (w a : series j P), mem_bigO G (isBounded_pderiv (hasBoundedCoeffs_of_isBigO G (w a)) b)⟩
  have h1 : (jacobian fun m => (w m : series j P)) = G.O.val M0.det := by
    unfold jacobian; rw [AlgHom.map_det]; rfl
  have h2 : chartMap G (jacobian fun m => (w m : series j P)) (isBounded_jacobian fun m => hasBoundedCoeffs_of_isBigO G (w m)) = G.ψ M0.det := by
    unfold chartMap; congr 1; exact Subtype.ext h1
  rw [h2, RingHom.map_det]
  unfold jacobian; rw [RingHom.map_det]
  congr 1; ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M0]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, zero_add, map_sub, coeff_C,
    if_neg (by simp [Finsupp.single_eq_zero])]
  have := taylor_linear G (hasBoundedCoeffs_of_isBigO G (w a)) b
  rw [sub_zero]
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add, Nat.cast_one, one_mul]
  exact this

end

section

lemma admissible_free {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {ρ : ℝ}
    {δ : Fin j → series j P} (h : IsAutomorphism δ ∧ ∀ m, supNorm (δ m - X m) ≤ ρ) :
    IsAdmissible (max ρ 0) δ ∧ ∀ m, Closure (max ρ 0) (δ m) (X m) := by
  have hb : ∀ m, IsBounded (δ m - X m) := fun m => hasBoundedCoeffs_sub ⟨1, (h.1.1 m).1⟩ (hasBoundedCoeffs_X m)
  refine ⟨fun m => ⟨(h.1.1 m).1, ?_⟩, fun m I => (norm_coeff_le_supNorm (hb m) I).trans ((h.2 m).trans (le_max_left _ _))⟩
  have : constantCoeff (δ m) = coeff 0 (δ m - X m) := by
    rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_X, sub_zero]
  rw [this]; exact (norm_coeff_le_supNorm (hb m) 0).trans ((h.2 m).trans (le_max_left _ _))

lemma comp_sub_C {j : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {ρ : ℝ}
    {τ : Fin j → series j E} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {F : series j E} (hF : IsBounded F) (c : E) :
    comparison τ (F - C c) = comparison τ F - C c := by
  have := comp_add hτ hρ0 hρ1 (hasBoundedCoeffs_sub hF (hasBoundedCoeffs_C c)) (hasBoundedCoeffs_C c)
  rw [sub_add_cancel, comp_C] at this
  rw [this, add_sub_cancel_right]

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility
