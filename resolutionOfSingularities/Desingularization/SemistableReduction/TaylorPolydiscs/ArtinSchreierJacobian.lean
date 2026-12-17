import Desingularization.SemistableReduction.TaylorPolydiscs.FiniteAutomorphismOrder
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.SubstitutionGroup

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma jacobianAtOrigin_eq_constantCoeff_jac (f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : jacobianAtOrigin f = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f) := by
  unfold jacobianAtOrigin Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

lemma norm_jacobianAtOrigin_le_one {f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f m)) : ‖jacobianAtOrigin f‖ ≤ 1 := by
  rw [jacobianAtOrigin_eq_constantCoeff_jac]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian h)

lemma jacobianAtOrigin_tupleComp [CompleteSpace P] {τ σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralOpenDiscTuple τ)
    (h0 : ∀ m, constantCoeff (τ m) = 0) (hσ : IsIntegralOpenDiscTuple σ') : jacobianAtOrigin (tupleComp τ σ') = jacobianAtOrigin σ' * jacobianAtOrigin τ := by
  obtain ⟨ρ', h0', h1', hτ', hσ'', -⟩ := exists_admissible_radius_lt_one hτ hσ (inDisc_zero (P := P))
  rw [jacobianAtOrigin_eq_constantCoeff_jac, jacobianAtOrigin_eq_constantCoeff_jac, jacobianAtOrigin_eq_constantCoeff_jac]
  show constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ' a)) = _
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hτ' hσ'' h0' h1', map_mul,
    constantCoeff_comp hτ (isBounded_of_isIntegral (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian fun m => (hσ m).1))]
  have : (fun m => constantCoeff (τ m)) = (0 : Fin j → P) := funext h0
  rw [this, evalAt_zero]

lemma isIntegral_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  rw [coeff_C]
  split_ifs
  · exact hc
  · simp

lemma isAut_idTuple : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (idTuple : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have e : (idTuple : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = fun m => X m := rfl
  refine ⟨fun m => ⟨isIntegral_X m, by simp [idTuple]⟩, ?_⟩
  rw [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X]
  simp

lemma isAutFixingOrigin_X : IsAutFixingOrigin (fun m => X m : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  ⟨isAut_idTuple, fun m => constantCoeff_X m⟩

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ)

lemma constantCoeff_artinSchreierSubst (hp : p ≠ 0) (a m : Fin j) (π : P) : constantCoeff (artinSchreierSubst p a π m) = 0 := by
  unfold artinSchreierSubst
  split_ifs <;> simp [constantCoeff_X, zero_pow hp]

lemma isIntegralOpenDiscTuple_artinSchreierSubst (hp : p ≠ 0) (a : Fin j) {π : P} (hπ : ‖π‖ ≤ 1) : IsIntegralOpenDiscTuple (artinSchreierSubst p a π) := by
  intro m
  refine ⟨?_, by rw [constantCoeff_artinSchreierSubst p hp]; simp⟩
  unfold artinSchreierSubst
  split_ifs
  · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).sub_mem ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).pow_mem (isIntegral_X m) _)
      ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).mul_mem (isIntegral_C (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ))
        (isIntegral_X m))
  · exact isIntegral_X m

lemma charP_powerSeries [CharP P p] : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p :=
  charP_of_injective_algebraMap (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).injective p

lemma pderiv_X (b m : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = if b = m then 1 else 0 := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, MvPowerSeries.pderiv_X]
  split_ifs <;> simp_all

lemma pderiv_artinSchreierSubst [Fact p.Prime] [CharP P p] (a b m : Fin j) (π : P) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (artinSchreierSubst p a π m) = if b = m then (if m = a then -C (π ^ (p - 1)) else 1) else 0 := by
  classical
  have := charP_powerSeries (j := j) (P := P) p
  by_cases h : m = a
  · subst h
    rw [show artinSchreierSubst p m π m = X m ^ p - C (π ^ (p - 1)) * X m by simp [artinSchreierSubst], Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, map_sub,
      Derivation.leibniz, pderiv_pow, pderiv_C, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, pderiv_X]
    simp only [CharP.cast_eq_zero, zero_mul, smul_eq_mul]
    split_ifs <;> simp_all
  · rw [show artinSchreierSubst p a π m = X m by simp [artinSchreierSubst, h], pderiv_X]
    simp [h]

lemma jac_artinSchreierSubst [Fact p.Prime] [CharP P p] (a : Fin j) (π : P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (artinSchreierSubst p a π) = -C (π ^ (p - 1)) := by
  classical
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  have : (Matrix.of fun m b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (artinSchreierSubst p a π m)) =
      Matrix.diagonal (fun m => if m = a then -C (π ^ (p - 1)) else 1) := by
    ext m b
    rw [Matrix.of_apply, pderiv_artinSchreierSubst, Matrix.diagonal_apply]
    by_cases h : m = b
    · subst h
      simp
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [this, Matrix.det_diagonal]
  simp [Finset.prod_ite_eq']

lemma jacobianAtOrigin_artinSchreierSubst [Fact p.Prime] [CharP P p] (a : Fin j) (π : P) : jacobianAtOrigin (artinSchreierSubst p a π) = -π ^ (p - 1) := by
  rw [jacobianAtOrigin_eq_constantCoeff_jac, jac_artinSchreierSubst, map_neg, constantCoeff_C]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.SubstitutionGroup
