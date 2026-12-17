import Desingularization.LogResolution.OrthonormalFrames.SupNormReduction
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

universe u
namespace Desingularization.LogResolution.DeckTransformations.HullTensorLift

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma isRestricted_aeval {ι : Type} {y : ι → MvPowerSeries (Fin m) P} (hy : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (y l))
    (G : MvPolynomial ι P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPolynomial.aeval y G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simpa [MvPowerSeries.algebraMap_apply] using Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C (σ := Fin m) c
  | add f g hf hg => rw [map_add]; exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add hf hg
  | mul_X f i hf => rw [map_mul, MvPolynomial.aeval_X]; exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul hf (hy i)

theorem algebraicIndependent_reduction_of_norm_coeff_le {y : Fin m → MvPowerSeries (Fin m) P} (hr : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (y l))
    (hi : ∀ l, CoeffNormLeOne (y l))
    (hg : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G)) :
    AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) fun l => reduction (y l) := by
  classical
  rw [AlgebraicIndependent, injective_iff_map_eq_zero]
  intro G hG
  by_contra hne
  obtain ⟨G', rfl⟩ := MvPolynomial.map_surjective (IsLocalRing.residue (normValuationSubring P))
    IsLocalRing.residue_surjective G
  obtain ⟨hI, hr0⟩ := reduction_aeval hi G'
  rw [hG] at hr0
  have hlt := supNorm_lt_one_of_reduction_eq_zero (isRestricted_aeval hr _) hI hr0
  obtain ⟨I₀, hI₀⟩ : ∃ I₀, (G'.map (IsLocalRing.residue (normValuationSubring P))).coeff I₀ ≠ 0 := by
    by_contra h; push Not at h; exact hne (MvPolynomial.ext _ _ (by simpa using h))
  rw [MvPolynomial.coeff_map, FiberSystems.ReductionSpanFiltration.residue_ne_zero_iff_norm_eq_one] at hI₀
  have := hg (G'.map (normValuationSubring P).subtype) I₀
  rw [MvPolynomial.coeff_map] at this
  simp only [ValuationSubring.coe_subtype] at this
  rw [hI₀] at this
  linarith

end

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {m : ℕ}

def unitBallHom (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) : normValuationSubring P →+* normValuationSubring Q where
  toFun a := ⟨i a, mem_normValuationSubring.2 (by rw [hi]; exact mem_normValuationSubring.1 a.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

instance instIsLocalHomUnitBallHom (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) : IsLocalHom (unitBallHom i hi) where
  map_nonunit a ha := by
    rw [isUnit_iff_norm_eq_one] at ha ⊢
    rw [← hi]; exact ha

noncomputable def residueFieldMap (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) : Desingularization.NonarchimedeanAnalysis.NormResidueField P →+* Desingularization.NonarchimedeanAnalysis.NormResidueField Q :=
  IsLocalRing.ResidueField.map (unitBallHom i hi)

lemma reduction_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {f : MvPowerSeries (Fin m) P} (hf : CoeffNormLeOne f) :
    reduction (MvPowerSeries.map i f) = MvPowerSeries.map (residueFieldMap i hi) (reduction f) := by
  have hf' : CoeffNormLeOne (MvPowerSeries.map i f) := fun I => by rw [coeff_map, hi]; exact hf I
  ext I
  rw [coeff_reduction hf', coeff_map (residueFieldMap i hi), coeff_reduction hf]
  unfold residueFieldMap
  rw [IsLocalRing.ResidueField.map_residue]
  congr 1

lemma hasIntegralCoeffs_pow {f : MvPowerSeries (Fin m) P} (hf : CoeffNormLeOne f) : ∀ q : ℕ, CoeffNormLeOne (f ^ q)
  | 0 => by simpa using coeffNormLeOne_C (P := P) (m := m) (c := 1) (by simp)
  | q + 1 => by rw [pow_succ]; exact coeffNormLeOne_mul (hasIntegralCoeffs_pow hf q) hf

lemma reduction_pow {f : MvPowerSeries (Fin m) P} (hf : CoeffNormLeOne f) (q : ℕ) : reduction (f ^ q) = reduction f ^ q := by
  induction q with
  | zero => simp [reduction_one]
  | succ q ih => rw [pow_succ, reduction_mul (hasIntegralCoeffs_pow hf q) hf, ih, pow_succ]

theorem algebraicIndependent_reduction_map_pow (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {y : Fin m → MvPowerSeries (Fin m) P}
    (hr : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (y l)) (hint : ∀ l, CoeffNormLeOne (y l))
    (hg : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G))
    {q : ℕ} (hq : 0 < q) :
    AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) fun l => reduction (MvPowerSeries.map i (y l ^ q)) := by
  have h1 := Desingularization.FiniteGeneration.AlgebraicIndependenceOfPowers.algebraicIndependent_map (residueFieldMap i hi) _ (Desingularization.FiniteGeneration.AlgebraicIndependenceOfPowers.algebraicIndependent_pow _ (algebraicIndependent_reduction_of_norm_coeff_le hr hint hg) hq)
  have e : (fun l => reduction (MvPowerSeries.map i (y l ^ q))) =
      fun l => MvPowerSeries.map (residueFieldMap i hi) (reduction (y l) ^ q) := by
    funext l; rw [reduction_map i hi (hasIntegralCoeffs_pow (hint l) q), reduction_pow (hint l)]
  rw [e]; exact h1

end
end Desingularization.LogResolution.DeckTransformations.HullTensorLift
