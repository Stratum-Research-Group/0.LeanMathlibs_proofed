import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.CorrectionPolynomial
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerTaylor

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
  (O : Subalgebra P (series j P)) (ξ : O →+* Q)

theorem automorphism_correctionPoly (hO : ∀ f, f ∈ O ↔ IsBounded f) (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series j P))
    {B : Fin j → series j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (hBi : ∀ a, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (B a))
    {v : Fin j → series j P} (hv : HullDynamics.autIdentityComponent v) :
    (∀ m, IsInValuationRing O (heightValuation hB0 (v m))) ∧ HullDynamics.autIdentityComponent (fun m => comparisonMatrix O ξ (heightValuation hB0 (v m))) := by
  have hvi : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (v m) := fun m => (hv.1.1 m).1
  have hVi : ∀ m I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (coeff I (heightValuation hB0 (v m))) := fun m I => by
    rw [coeff_correctionPoly]
    refine (integralSubring j P).sub_mem (isIntegral_subst hB0 hBi (isIntegral_hasseDeriv I (hvi m))) ?_
    split_ifs
    · exact isIntegral_subst hB0 hBi (hvi m)
    · exact (integralSubring j P).zero_mem
  have hmem : ∀ m, IsInValuationRing O (heightValuation hB0 (v m)) := fun m => mem_integers_of_isIntegral O hO (hVi m)
  have hc : ∀ m I, coeff I (comparisonMatrix O ξ (heightValuation hB0 (v m))) = ξ ⟨_, hmem m I⟩ := fun m I =>
    coeff_comparisonMatrix O ξ (hmem m I)
  have h0 : ∀ m, constantCoeff (comparisonMatrix O ξ (heightValuation hB0 (v m))) = 0 := fun m => by
    rw [← coeff_zero_eq_constantCoeff_apply, hc]
    have : (⟨coeff 0 (heightValuation hB0 (v m)), hmem m 0⟩ : O) = 0 :=
      Subtype.ext (by
        show coeff 0 (heightValuation hB0 (v m)) = 0
        rw [coeff_zero_eq_constantCoeff_apply, correctionPoly_const])
    rw [this, map_zero]
  have hint : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (comparisonMatrix O ξ (heightValuation hB0 (v m))) := fun m I => by
    rw [hc, hξ]; exact supNorm_le_one_of_isIntegral (hVi m I)
  have hM : ∀ a b, subst B (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b (v a)) ∈ O := fun a b =>
    (hO _).2 (hasBoundedCoeffs_of_isIntegral (isIntegral_subst hB0 hBi (isIntegral_pderiv (hvi a) b)))
  have hjac : constantCoeff (jacobian fun m => comparisonMatrix O ξ (heightValuation hB0 (v m))) =
      ξ (Matrix.det (Matrix.of fun a b => (⟨subst B (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b (v a)), hM a b⟩ : O))) := by
    rw [GlobalFrames.jacobian, RingHom.map_det, RingHom.map_det]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, zero_add, hc]
    simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add, Nat.cast_one, one_mul]
    congr 1
    apply Subtype.ext
    show coeff _ (heightValuation hB0 (v a)) = _
    rw [coeff_correctionPoly, if_neg (by simp), sub_zero, hasseDeriv_single]
  have hdet : ((Matrix.det (Matrix.of fun a b => (⟨subst B (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b (v a)), hM a b⟩ : O)) : O) : series j P) =
      subst B (jacobian v) := by
    rw [← reduce_apply, RingHom.map_det, GlobalFrames.jacobian, ← baseSubst_apply hB0, RingHom.map_det]
    congr 1
    ext a b
    simp [reduce_apply, baseSubst_apply, RingHom.mapMatrix_apply]
  have hsup : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst B (jacobian v)) = 1 := by
    have hi := isIntegral_subst hB0 hBi (isIntegral_jacobian hvi)
    refine le_antisymm (supNorm_le_one_of_isIntegral hi) ?_
    have := norm_coeff_le_supNorm (hasBoundedCoeffs_of_isIntegral hi) 0
    rwa [coeff_zero_eq_constantCoeff_apply, HullDynamics.DifferenceSignature.constantCoeff_subst hB0, hv.1.2] at this
  refine ⟨hmem, ⟨fun m => ⟨hint m, by rw [h0, norm_zero]; exact zero_lt_one⟩, ?_⟩, h0⟩
  rw [hjac, hξ, hdet, hsup]

end

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
  (O : Subalgebra P (series j P)) (ξ : O →+* Q) {p : ℕ} [hp : Fact p.Prime] [CharP P p]

lemma norm_xi_eq_norm_pi (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series j P)) (π : P) : ‖ξ (algebraMap P O π)‖ = ‖π‖ := by
  rw [hξ, Subalgebra.coe_algebraMap, algebraMap_powerSeries, supNorm_C]

theorem tower_expansion (hO : ∀ f, f ∈ O ↔ IsBounded f) (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series j P))
    (r : ℕ) (w : Fin j → series j P) (hw : HullDynamics.IsTower p r w) :
    (∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0) ∧ (∀ m, IsInValuationRing O (derivative w m)) ∧
      HullDynamics.IsTower p r (fun m => comparisonMatrix O ξ (derivative w m)) := by
  induction hw with
  | base v hv =>
    have hX := automorphism_correctionPoly O ξ hO hξ (B := fun a => (X a : series j P)) (fun a => by simp) isIntegral_X hv
    refine ⟨fun m => ⟨(hv.1.1 m).1, hv.2 m⟩, fun m => ?_, ?_⟩
    · rw [derivation_eq_correctionPoly]; exact hX.1 m
    · have e : (fun m => comparisonMatrix O ξ (derivative v m)) = fun m => comparisonMatrix O ξ (heightValuation (B := fun a => (X a : series j P))
          (fun a => by simp) (v m)) := funext fun m => by rw [derivation_eq_correctionPoly]
      rw [e]; exact HullDynamics.IsTower.base _ hX.2
  | step r w a π v hw hπ0 hπ1 hv ih =>
    obtain ⟨hwi, hwm, ht⟩ := ih
    have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hwi m).2
    have hwI : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) := fun m => (hwi m).1
    have hAi : ∀ b, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (ambientAlgebra p w a π b) := fun b => isIntegral_subst hw0 hwI (isIntegral_rootPoly a hπ1 b)
    have hV := automorphism_correctionPoly O ξ hO hξ (twistedPoly_const hw0 a π) hAi hv
    have key : ∀ m, IsInValuationRing O (derivative (fun m => subst w (subst (HullDynamics.artinSchreier p a π : Fin j → series j P) (v m))) m) ∧
        comparisonMatrix O ξ (derivative (fun m => subst w (subst (HullDynamics.artinSchreier p a π : Fin j → series j P) (v m))) m) =
          subst (fun b => comparisonMatrix O ξ (derivative w b))
            (subst (HullDynamics.artinSchreier p a (ξ (algebraMap P O π)) : Fin j → series j Q)
              (comparisonMatrix O ξ (heightValuation (twistedPoly_const hw0 a π) (v m)))) := by
      intro m
      rw [derivation_succ hw0 a π v m]
      obtain ⟨h1, e1⟩ := subst_xiMul O ξ (normalizedRootPoly_const (p := p) a π) (normalizedRootPoly_mem_integers O a π) (hV.1 m)
      obtain ⟨h2, e2⟩ := subst_xiMul O ξ (derivation_const w) hwm h1
      refine ⟨h2, ?_⟩
      rw [e2, e1]
      congr 2
      funext b
      exact xiMul_normalizedRootPoly O ξ a π b
    refine ⟨fun m => ⟨isIntegral_subst hw0 hwI (isIntegral_subst (rootPoly_const a π) (isIntegral_rootPoly a hπ1) (hv.1.1 m).1), ?_⟩,
      fun m => (key m).1, ?_⟩
    · rw [HullDynamics.DifferenceSignature.constantCoeff_subst hw0, HullDynamics.DifferenceSignature.constantCoeff_subst (rootPoly_const a π)]
      exact hv.2 m
    · have e : (fun m => comparisonMatrix O ξ (derivative (fun m => subst w (subst (HullDynamics.artinSchreier p a π : Fin j → series j P) (v m))) m)) =
          fun m => subst (fun b => comparisonMatrix O ξ (derivative w b))
            (subst (HullDynamics.artinSchreier p a (ξ (algebraMap P O π)) : Fin j → series j Q)
              (comparisonMatrix O ξ (heightValuation (twistedPoly_const hw0 a π) (v m)))) := funext fun m => (key m).2
      rw [e]
      have hn := norm_xi_eq_norm_pi O ξ hξ π
      exact HullDynamics.IsTower.step r _ a _ _ ht (fun h => hπ0 (norm_eq_zero.1 (by rw [← hn, h, norm_zero])))
        (by rw [hn]; exact hπ1) hV.2

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerTaylor
