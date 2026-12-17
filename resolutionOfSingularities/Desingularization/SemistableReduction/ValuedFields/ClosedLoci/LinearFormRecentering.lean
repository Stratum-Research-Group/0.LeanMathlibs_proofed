import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.LinearFormTraceDescent
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma linearForm_comp_map {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (i : P →+* Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) {ρ : ℝ} {τ : Fin j → series j P} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {f : series j P} (hf : IsBounded f) :
    comparison (fun m => map i (τ m)) (map i f) = map i (comparison τ f) := by
  ext J
  have hmono : ∀ I, monomialSet (fun m => map i (τ m)) I = map i (monomialSet τ I) := by
    intro I
    simp [monomialSet, Finsupp.prod, map_prod, map_pow]
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  have h := ((summable_comp hτ hρ0 hρ1 hf J).hasSum).map i.toAddMonoidHom hc
  rw [coeff_map, coeff_comp, coeff_comp]
  refine Eq.trans ?_ h.tsum_eq
  congr 1
  funext I
  simp [coeff_map, hmono]

lemma partialDeriv_linearForm_recenter (a : Fin j → P) (b a' : Fin j) :
    pairing b (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a a') = if a' = b then 1 else 0 := by
  have : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a a' = ((MvPolynomial.C (a a') + MvPolynomial.X a' : MvPolynomial (Fin j) P) :
      series j P) := by
    rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter, MvPolynomial.coe_add, MvPolynomial.coe_C, MvPolynomial.coe_X]
  rw [this, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.pderiv_coe, map_add, MvPolynomial.pderiv_C, zero_add, MvPolynomial.pderiv_X]
  by_cases h : a' = b
  · subst h
    simp
  · rw [if_neg h, Pi.single_apply, if_neg h]
    simp

lemma linearForm_monomial_origin (I : Fin j →₀ ℕ) (hI : I ≠ 0) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (0 : Fin j → P) I = 0 := by
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (by simpa using hm)) (by simp; omega)

lemma eval_linearForm_origin (f : series j P) : evalAt (0 : Fin j → P) f = constantCoeff f := by
  rw [eval_eq_tsum, tsum_eq_single 0 (fun I hI => by rw [linearForm_monomial_origin I hI, mul_zero]), monomial_zero,
    mul_one, coeff_zero_eq_constantCoeff_apply]

lemma constantCoeff_linearForm_recenter {a : Fin j → P} (ha : IsInDomain a) {g : series j P} (hg : IsBounded g) :
    constantCoeff (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) g) = evalAt a g := by
  rw [← eval_linearForm_origin, evalAt_recenter ha (fun m => by simp) hg]
  simp

lemma linearPart_linearForm_recenter {a : Fin j → P} (ha : IsInDomain a) {f : series j P} (hf : IsBounded f) (b : Fin j) :
    coeff (Finsupp.single b 1) (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) f) = evalAt a (pairing b f) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius ha
  have h1 : ∀ g : series j P, coeff (Finsupp.single b 1) g = constantCoeff (pairing b g) := fun g => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
    simp
  rw [h1, pderiv_comp (isAdmissible_recenter hρ1.le hρ) hρ0 hρ1 hf b, Finset.sum_eq_single b]
  · rw [partialDeriv_linearForm_recenter, if_pos rfl, mul_one, constantCoeff_linearForm_recenter ha (isBounded_pderiv hf b)]
  · intro a' _ h
    rw [partialDeriv_linearForm_recenter, if_neg h, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ b) h

lemma det_linearForm_ne_zero {a : Fin j → P} (ha : IsInDomain a) {β : Fin j → series j P} (hb : ∀ m, IsBounded (β m))
    (hj : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) :
    (Matrix.of fun x b => coeff (Finsupp.single b 1) (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (β x))).det ≠ 0 := by
  have : (Matrix.of fun x b => coeff (Finsupp.single b 1) (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (β x))) =
      Matrix.of fun x b => evalAt a (pairing b (β x)) := by
    ext x b
    simp only [Matrix.of_apply]
    exact linearPart_linearForm_recenter ha (hb x) b
  rw [this, ← evalAt_jacobian β hb ha, ← norm_ne_zero_iff, norm_evalAt_const hj ha, norm_ne_zero_iff]
  exact hj.1

lemma linearForm_recenter {δ : Fin j → series j P} (hδ : IsAutomorphism δ) {f : series j P} (hf : IsBounded f) :
    comparison δ f = comparison (fun m => δ m - C (constantCoeff (δ m)))
      (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter fun m => constantCoeff (δ m)) f) := by
  obtain ⟨ρ, hρ0, hρ1, hadm⟩ := isAdmissible_of_isAutomorphism hδ
  set a : Fin j → P := fun m => constantCoeff (δ m)
  have hε : IsAdmissible ρ (fun m => δ m - C (a m)) := fun m => ⟨fun I => by
      rw [map_sub, coeff_C]
      split_ifs with h
      · rw [h, coeff_zero_eq_constantCoeff_apply, sub_self, norm_zero]
        exact zero_le_one
      · rw [sub_zero]
        exact (hadm m).1 I, by simp [a, hρ0]⟩
  rw [comp_comp hε (isAdmissible_recenter hρ1.le fun m => (hadm m).2) hρ0 hρ1 hf]
  congr 1
  funext m
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter, comp_add hε hρ0 hρ1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _), comp_C, comp_X]
  ring

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
