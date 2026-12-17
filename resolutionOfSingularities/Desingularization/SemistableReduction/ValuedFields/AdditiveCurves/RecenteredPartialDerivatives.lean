import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DeckTransformation
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.GaussPointFiniteness
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {j : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

lemma norm_evalAt_const {J : series j F} (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant J) {c : Fin j → F} (hc : IsInDomain c) :
    ‖evalAt c J‖ = ‖constantCoeff J‖ := by
  obtain ⟨ρ, h0, h1, hr⟩ := exists_radius hc
  have hJB : IsBounded J := ⟨_, hJ.2⟩
  have hpos : 0 < ‖constantCoeff J‖ := norm_pos_iff.2 hJ.1
  have hsplit : evalAt c J = constantCoeff J + evalAt c (J - C (constantCoeff J)) := by
    rw [eval_sub hc hJB (hasBoundedCoeffs_C _), eval_C]; ring
  have hsmall : ‖evalAt c (J - C (constantCoeff J))‖ ≤ ‖constantCoeff J‖ * ρ := by
    apply norm_tsum_le_of_le (mul_nonneg hpos.le h0)
    intro I
    rw [norm_mul]
    by_cases hI : I = 0
    · subst hI; simp [coeff_zero_eq_constantCoeff_apply]; exact mul_nonneg hpos.le h0
    · rw [map_sub, coeff_C, if_neg hI, sub_zero]
      have hdeg : 1 ≤ I.degree := by
        rw [Nat.one_le_iff_ne_zero]; intro h; exact hI ((Finsupp.degree_eq_zero_iff I).1 h)
      exact mul_le_mul (hJ.2 I) ((norm_monomial_le h0 hr I).trans (pow_le_of_le_one h0 h1.le (by omega)))
        (norm_nonneg _) hpos.le
  rw [hsplit]
  apply IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm _ |>.trans
  · apply max_eq_left; exact hsmall.trans (by nlinarith)
  · exact (hsmall.trans_lt (by nlinarith)).ne'

lemma coeff_single_eq (m : Fin j) (h : series j F) :
    coeff (Finsupp.single m 1) h = constantCoeff (pairing m h) := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv]; simp

lemma partialDeriv_recenter (c : Fin j → F) (a b : Fin j) : pairing b (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter c a) = if a = b then 1 else 0 := by
  rw [pderiv_eq, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter, map_add, pderiv_C, zero_add]
  split_ifs with h
  · subst h; exact pderiv_X_self
  · exact pderiv_X_of_ne h

lemma partialDeriv_comp_recenter {c : Fin j → F} (hc : IsInDomain c) {g : series j F} (hg : IsBounded g) (b : Fin j) :
    pairing b (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter c) g) = comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter c) (pairing b g) := by
  obtain ⟨ρ, h0, h1, hr⟩ := exists_radius hc
  rw [pderiv_comp (isAdmissible_recenter h1.le hr) h0 h1 hg, Finset.sum_eq_single b]
  · rw [partialDeriv_recenter, if_pos rfl, mul_one]
  · intro a _ hab; rw [partialDeriv_recenter, if_neg hab, mul_zero]
  · simp

lemma evalAt_det {c : Fin j → F} (hc : IsInDomain c) (M : Matrix (Fin j) (Fin j) (series j F))
    (hM : ∀ a b, IsBounded (M a b)) : evalAt c M.det = (M.map (evalAt c)).det := by
  set Mb : Matrix (Fin j) (Fin j) (bounded (Fin j) F) := fun a b => ⟨M a b, hM a b⟩
  have h1 : M.det = ((Mb.det : bounded (Fin j) F) : series j F) := by
    have h := AlgHom.map_det (bounded (Fin j) F).val Mb
    have e : (bounded (Fin j) F).val.mapMatrix Mb = M := by ext a b; rfl
    rw [e] at h; exact h.symm
  rw [h1]
  exact AlgHom.map_det (evalHom c hc) Mb

lemma linearTerm_ne_zero {β : Fin j → series j F} (hβ : ∀ m, IsBounded (β m)) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β))
    {c : Fin j → F} (hc : IsInDomain c) {κ : F} (hκ : κ ≠ 0) :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart (fun a => C κ * baseChange β c a) ≠ 0 := by
  have hent : (Matrix.of fun a b => coeff (Finsupp.single b 1) (C κ * baseChange β c a)) =
      κ • (Matrix.of fun a b => pairing b (β a)).map (evalAt c) := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [coeff_C_mul, baseChange, map_sub, coeff_C, if_neg (by simp), sub_zero, coeff_single_eq,
      partialDeriv_comp_recenter hc (hβ a), constantCoeff_comp (unitIntegral_recenter hc) (isBounded_pderiv (hβ a) b)]
    congr 2; funext l; simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter]
  rw [Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart, hent, Matrix.det_smul,
    ← evalAt_det hc (Matrix.of fun a b => pairing b (β a)) (fun a b => isBounded_pderiv (hβ a) b)]
  refine mul_ne_zero (pow_ne_zero _ hκ) ?_
  rw [← norm_ne_zero_iff]
  show ‖evalAt c (jacobian β)‖ ≠ 0
  rw [norm_evalAt_const hJ hc]; exact norm_ne_zero_iff.2 hJ.1

lemma newton_root (hN : Desingularization.SemistableReduction.RegularModels.HullDynamics.NewtonPolygon.{u}) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : F, ‖a‖ = r)
    {β : Fin j → series j F} (hβ : ∀ m, IsBounded (β m)) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β))
    {c : Fin j → F} (hc : IsInDomain c) (hfib : ∀ m, evalAt c (β m) = constantCoeff (β m)) :
    ∃ (κ : F) (s : Fin j → series j F), κ ≠ 0 ∧ (∀ m, constantCoeff (s m) = 0) ∧
      (∀ m, subst s (C κ * baseChange β c m) = X m) ∧ (∀ m, subst (fun a => C κ * baseChange β c a) (s m) = X m) := by
  have hB : ∀ m, IsBounded (baseChange β c m) := fun m => hasBoundedCoeffs_sub (isBounded_recenter hc (hβ m)) (hasBoundedCoeffs_C _)
  set M : ℝ := 1 + ∑ m, supNorm (baseChange β c m) with hM
  have hM1 : 1 ≤ M := by
    have := Finset.sum_nonneg (s := Finset.univ) fun m _ => supNorm_nonneg (baseChange β c m)
    linarith
  obtain ⟨κ, hκ⟩ := hon M⁻¹ (inv_nonneg.2 (by linarith))
  have hκ0 : κ ≠ 0 := by
    rw [← norm_ne_zero_iff, hκ]; exact inv_ne_zero (by linarith)
  have hint : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (C κ * baseChange β c m) ∧ constantCoeff (C κ * baseChange β c m) = 0 := fun m => by
    refine ⟨fun I => ?_, by rw [map_mul, constantCoeff_baseChange hβ hc hfib, mul_zero]⟩
    rw [coeff_C_mul, norm_mul, hκ]
    have h1 : ‖coeff I (baseChange β c m)‖ ≤ M := (norm_coeff_le_supNorm (hB m) I).trans (by
      rw [hM]
      have := Finset.single_le_sum (f := fun m => supNorm (baseChange β c m))
        (fun m _ => supNorm_nonneg _) (Finset.mem_univ m)
      linarith)
    rw [inv_mul_le_iff₀ (by linarith)]; linarith
  obtain ⟨⟨s, hs, -⟩, -⟩ := hN j F (fun a => C κ * baseChange β c a) hint (linearTerm_ne_zero hβ hJ hc hκ0)
  exact ⟨κ, s, hκ0, fun m => (hs m).1, fun m => (hs m).2.1, fun m => (hs m).2.2⟩

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
