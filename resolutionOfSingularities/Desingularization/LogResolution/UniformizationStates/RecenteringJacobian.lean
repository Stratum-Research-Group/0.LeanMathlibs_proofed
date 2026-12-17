import Desingularization.CompleteValuedFields.NonconstantPart
import Desingularization.LogResolution.IsometricExtensions.GaussPointTowerLevels
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {j : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

lemma norm_evalTsum_eq_of_hasConstantNorm {J : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm J) {c : Fin j → F} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum c J‖ = ‖constantCoeff J‖ := by
  obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hc
  have hJB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs J := ⟨_, hJ.2⟩
  have hpos : 0 < ‖constantCoeff J‖ := norm_pos_iff.2 hJ.1
  have hsplit : Desingularization.NonarchimedeanAnalysis.evalTsum c J = constantCoeff J + Desingularization.NonarchimedeanAnalysis.evalTsum c (J - C (constantCoeff J)) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hc hJB (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]; ring
  have hsmall : ‖Desingularization.NonarchimedeanAnalysis.evalTsum c (J - C (constantCoeff J))‖ ≤ ‖constantCoeff J‖ * ρ := by
    apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hpos.le h0)
    intro I
    rw [norm_mul]
    by_cases hI : I = 0
    · subst hI; simp [coeff_zero_eq_constantCoeff_apply]; exact mul_nonneg hpos.le h0
    · rw [map_sub, coeff_C, if_neg hI, sub_zero]
      have hdeg : 1 ≤ I.degree := by
        rw [Nat.one_le_iff_ne_zero]; intro h; exact hI ((Finsupp.degree_eq_zero_iff I).1 h)
      exact mul_le_mul (hJ.2 I) ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree h0 hr I).trans (pow_le_of_le_one h0 h1.le (by omega)))
        (norm_nonneg _) hpos.le
  rw [hsplit]
  apply IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm _ |>.trans
  · apply max_eq_left; exact hsmall.trans (by nlinarith)
  · exact (hsmall.trans_lt (by nlinarith)).ne'

lemma coeff_single_eq_constantCoeff_formalPartialDeriv (m : Fin j) (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F) :
    coeff (Finsupp.single m 1) h = constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m h) := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]; simp

lemma formalPartialDeriv_translateSubst (c : Fin j → F) (a b : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst c a) = if a = b then 1 else 0 := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, map_add, pderiv_C, zero_add]
  split_ifs with h
  · subst h; exact pderiv_X_self
  · exact pderiv_X_of_ne h

lemma formalPartialDeriv_comp_translateSubst {c : Fin j → F} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (b : Fin j) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst c) g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst c) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g) := by
  obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hc
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le hr) h0 h1 hg, Finset.sum_eq_single b]
  · rw [formalPartialDeriv_translateSubst, if_pos rfl, mul_one]
  · intro a _ hab; rw [formalPartialDeriv_translateSubst, if_neg hab, mul_zero]
  · simp

lemma evalTsum_det {c : Fin j → F} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c) (M : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F))
    (hM : ∀ a b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (M a b)) : Desingularization.NonarchimedeanAnalysis.evalTsum c M.det = (M.map (Desingularization.NonarchimedeanAnalysis.evalTsum c)).det := by
  set Mb : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) F) := fun a b => ⟨M a b, hM a b⟩
  have h1 : M.det = ((Mb.det : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F) := by
    have h := AlgHom.map_det (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) F).val Mb
    have e : (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) F).val.mapMatrix Mb = M := by ext a b; rfl
    rw [e] at h; exact h.symm
  rw [h1]
  exact AlgHom.map_det (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom c hc) Mb

lemma jacobianAtOrigin_recenterSubConstantCoeff_ne_zero {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    {c : Fin j → F} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c) {κ : F} (hκ : κ ≠ 0) :
    Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun a => C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c a) ≠ 0 := by
  have hent : (Matrix.of fun a b => coeff (Finsupp.single b 1) (C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c a)) =
      κ • (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a)).map (Desingularization.NonarchimedeanAnalysis.evalTsum c) := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [coeff_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff, map_sub, coeff_C, if_neg (by simp), sub_zero, coeff_single_eq_constantCoeff_formalPartialDeriv,
      formalPartialDeriv_comp_translateSubst hc (hβ a), Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.constantCoeff_comp (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_translateSubst hc) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hβ a) b)]
    congr 2; funext l; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
  rw [Desingularization.LogResolution.FiberSystems.jacobianAtOrigin, hent, Matrix.det_smul,
    ← evalTsum_det hc (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a)) (fun a b => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hβ a) b)]
  refine mul_ne_zero (pow_ne_zero _ hκ) ?_
  rw [← norm_ne_zero_iff]
  show ‖Desingularization.NonarchimedeanAnalysis.evalTsum c (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ ≠ 0
  rw [norm_evalTsum_eq_of_hasConstantNorm hJ hc]; exact norm_ne_zero_iff.2 hJ.1

lemma exists_inverse_recenterSubConstantCoeff_of_mem_fiber (hN : Desingularization.LogResolution.FiberSystems.UltrametricInverseFunction.{u}) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : F, ‖a‖ = r)
    {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    {c : Fin j → F} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c) (hfib : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum c (β m) = constantCoeff (β m)) :
    ∃ (κ : F) (s : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F), κ ≠ 0 ∧ (∀ m, constantCoeff (s m) = 0) ∧
      (∀ m, subst s (C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m) = X m) ∧ (∀ m, subst (fun a => C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c a) (s m) = X m) := by
  have hB : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m) := fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst hc (hβ m)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  set M : ℝ := 1 + ∑ m, Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m) with hM
  have hM1 : 1 ≤ M := by
    have := Finset.sum_nonneg (s := Finset.univ) fun m _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m)
    linarith
  obtain ⟨κ, hκ⟩ := hon M⁻¹ (inv_nonneg.2 (by linarith))
  have hκ0 : κ ≠ 0 := by
    rw [← norm_ne_zero_iff, hκ]; exact inv_ne_zero (by linarith)
  have hint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m) ∧ constantCoeff (C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m) = 0 := fun m => by
    refine ⟨fun I => ?_, by rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.constantCoeff_recenterSubConstantCoeff hβ hc hfib, mul_zero]⟩
    rw [coeff_C_mul, norm_mul, hκ]
    have h1 : ‖coeff I (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m)‖ ≤ M := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hB m) I).trans (by
      rw [hM]
      have := Finset.single_le_sum (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m))
        (fun m _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Finset.mem_univ m)
      linarith)
    rw [inv_mul_le_iff₀ (by linarith)]; linarith
  obtain ⟨⟨s, hs, -⟩, -⟩ := hN j F (fun a => C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c a) hint (jacobianAtOrigin_recenterSubConstantCoeff_ne_zero hβ hJ hc hκ0)
  exact ⟨κ, s, hκ0, fun m => (hs m).1, fun m => (hs m).2.1, fun m => (hs m).2.2⟩

end
end Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
