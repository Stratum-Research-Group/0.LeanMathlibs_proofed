import Desingularization.SemistableReduction.InitialFrames.ReductionSupNorm
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TensorLiftHulls

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma isRestricted_aeval {ι : Type} {y : ι → MvPowerSeries (Fin m) P} (hy : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (y l))
    (G : MvPolynomial ι P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPolynomial.aeval y G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simpa [MvPowerSeries.algebraMap_apply] using Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.isRestricted_C (σ := Fin m) c
  | add f g hf hg => rw [map_add]; exact Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.isRestricted_add hf hg
  | mul_X f i hf => rw [map_mul, MvPolynomial.aeval_X]; exact Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.isRestricted_mul hf (hy i)

theorem algebraicIndependent_reduction_of_gauss_norm {y : Fin m → MvPowerSeries (Fin m) P} (hr : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (y l))
    (hi : ∀ l, CoeffsNormLeOne (y l))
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
  have hlt := supN_lt_one_of_reduction_eq_zero (isRestricted_aeval hr _) hI hr0
  obtain ⟨I₀, hI₀⟩ : ∃ I₀, (G'.map (IsLocalRing.residue (normValuationSubring P))).coeff I₀ ≠ 0 := by
    by_contra h; push Not at h; exact hne (MvPolynomial.ext _ _ (by simpa using h))
  rw [MvPolynomial.coeff_map, UniversalPolydiscs.ReducedAutomorphismAction.residue_ne_zero_iff_norm_eq_one] at hI₀
  have := hg (G'.map (normValuationSubring P).subtype) I₀
  rw [MvPolynomial.coeff_map] at this
  simp only [ValuationSubring.coe_subtype] at this
  rw [hI₀] at this
  linarith

end

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {m : ℕ}

def unitBallMap (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) : normValuationSubring P →+* normValuationSubring Q where
  toFun a := ⟨i a, mem_normValuationSubring_iff.2 (by rw [hi]; exact mem_normValuationSubring_iff.1 a.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

instance instIsLocalHomUnitBallMap (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) : IsLocalHom (unitBallMap i hi) where
  map_nonunit a ha := by
    rw [isUnit_iff_norm_eq_one] at ha ⊢
    rw [← hi]; exact ha

noncomputable def residueFieldMap (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) : Desingularization.NonarchimedeanAnalysis.NormResidueField P →+* Desingularization.NonarchimedeanAnalysis.NormResidueField Q :=
  IsLocalRing.ResidueField.map (unitBallMap i hi)

lemma reduction_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {f : MvPowerSeries (Fin m) P} (hf : CoeffsNormLeOne f) :
    reduction (MvPowerSeries.map i f) = MvPowerSeries.map (residueFieldMap i hi) (reduction f) := by
  have hf' : CoeffsNormLeOne (MvPowerSeries.map i f) := fun I => by rw [coeff_map, hi]; exact hf I
  ext I
  rw [coeff_reduction hf', coeff_map (residueFieldMap i hi), coeff_reduction hf]
  unfold residueFieldMap
  rw [IsLocalRing.ResidueField.map_residue]
  congr 1

lemma coeffsNormLeOne_pow {f : MvPowerSeries (Fin m) P} (hf : CoeffsNormLeOne f) : ∀ q : ℕ, CoeffsNormLeOne (f ^ q)
  | 0 => by simpa using coeffsNormLeOne_C (P := P) (m := m) (c := 1) (by simp)
  | q + 1 => by rw [pow_succ]; exact coeffsNormLeOne_mul (coeffsNormLeOne_pow hf q) hf

lemma reduction_pow {f : MvPowerSeries (Fin m) P} (hf : CoeffsNormLeOne f) (q : ℕ) : reduction (f ^ q) = reduction f ^ q := by
  induction q with
  | zero => simp [reduction_one]
  | succ q ih => rw [pow_succ, reduction_mul (coeffsNormLeOne_pow hf q) hf, ih, pow_succ]

theorem algebraicIndependent_reduction_map_pow (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {y : Fin m → MvPowerSeries (Fin m) P}
    (hr : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (y l)) (hint : ∀ l, CoeffsNormLeOne (y l))
    (hg : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G))
    {q : ℕ} (hq : 0 < q) :
    AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) fun l => reduction (MvPowerSeries.map i (y l ^ q)) := by
  have h1 := Desingularization.FiniteGeneration.AlgebraicIndependenceOfPowers.algebraicIndependent_map (residueFieldMap i hi) _ (Desingularization.FiniteGeneration.AlgebraicIndependenceOfPowers.algebraicIndependent_pow _ (algebraicIndependent_reduction_of_gauss_norm hr hint hg) hq)
  have e : (fun l => reduction (MvPowerSeries.map i (y l ^ q))) =
      fun l => MvPowerSeries.map (residueFieldMap i hi) (reduction (y l) ^ q) := by
    funext l; rw [reduction_map i hi (coeffsNormLeOne_pow (hint l) q), reduction_pow (hint l)]
  rw [e]; exact h1

end
end Desingularization.SemistableReduction.AffinoidFrames.TensorLiftHulls
