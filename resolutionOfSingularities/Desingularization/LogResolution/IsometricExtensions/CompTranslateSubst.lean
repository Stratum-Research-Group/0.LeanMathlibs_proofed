import Desingularization.LogResolution.IsometricExtensions.CoeffsInRangeSubring
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma comp_map_eq_map_comp {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (i : P →+* Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (τ m)) (map i f) = map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  ext J
  have hmono : ∀ I, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => map i (τ m)) I = map i (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := by
    intro I; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod, map_prod, map_pow]
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  have h := ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hτ hρ0 hρ1 hf J).hasSum).map i.toAddMonoidHom hc
  rw [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  refine Eq.trans ?_ h.tsum_eq
  congr 1; funext I
  simp [coeff_map, hmono]

lemma formalPartialDeriv_translateSubst (a : Fin j → P) (b a' : Fin j) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a a') = if a' = b then 1 else 0 := by
  have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a a' = ((MvPolynomial.C (a a') + MvPolynomial.X a' : MvPolynomial (Fin j) P) :
      Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, MvPolynomial.coe_add, MvPolynomial.coe_C, MvPolynomial.coe_X]
  rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_coe, map_add, MvPolynomial.pderiv_C, zero_add, MvPolynomial.pderiv_X]
  by_cases h : a' = b
  · subst h; simp
  · rw [if_neg h, Pi.single_apply, if_neg h]; simp

lemma monomialEval_zero_of_ne_zero_of_ultrametric (I : Fin j →₀ ℕ) (hI : I ≠ 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin j → P) I = 0 := by
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (by simpa using hm)) (by simp; omega)

lemma evalTsum_zero_eq_constantCoeff_of_ultrametric (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0 (fun I hI => by rw [monomialEval_zero_of_ne_zero_of_ultrametric I hI, mul_zero]), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero,
    mul_one, coeff_zero_eq_constantCoeff_apply]

lemma constantCoeff_comp_translateSubst {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) g) = Desingularization.NonarchimedeanAnalysis.evalTsum a g := by
  rw [← evalTsum_zero_eq_constantCoeff_of_ultrametric, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst ha (fun m => by simp) hg]
  simp

lemma coeff_single_one_comp_translateSubst {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (b : Fin j) :
    coeff (Finsupp.single b 1) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) f) = Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have h1 : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, coeff (Finsupp.single b 1) g = constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g) := fun g => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalPartialDeriv]; simp
  rw [h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hρ1.le hρ) hρ0 hρ1 hf b, Finset.sum_eq_single b]
  · rw [formalPartialDeriv_translateSubst, if_pos rfl, mul_one, constantCoeff_comp_translateSubst ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv hf b)]
  · intro a' _ h; rw [formalPartialDeriv_translateSubst, if_neg h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ b) h

lemma det_linearCoeff_comp_translateSubst_ne_zero {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) :
    (Matrix.of fun x b => coeff (Finsupp.single b 1) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (β x))).det ≠ 0 := by
  have : (Matrix.of fun x b => coeff (Finsupp.single b 1) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (β x))) =
      Matrix.of fun x b => Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β x)) := by
    ext x b; simp only [Matrix.of_apply]; exact coeff_single_one_comp_translateSubst ha (hb x) b
  rw [this, ← evalTsum_jacobian β hb ha, ← norm_ne_zero_iff, norm_evalTsum_of_hasConstantNorm hj ha, norm_ne_zero_iff]
  exact hj.1

lemma comp_eq_comp_translateSubst_constantCoeff {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => δ m - C (constantCoeff (δ m)))
      (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun m => constantCoeff (δ m)) f) := by
  obtain ⟨ρ, hρ0, hρ1, hadm⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ
  set a : Fin j → P := fun m => constantCoeff (δ m)
  have hε : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun m => δ m - C (a m)) := fun m => ⟨fun I => by
      rw [map_sub, coeff_C]; split_ifs with h
      · rw [h, coeff_zero_eq_constantCoeff_apply, sub_self, norm_zero]; exact zero_le_one
      · rw [sub_zero]; exact (hadm m).1 I, by simp [a, hρ0]⟩
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hε (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hρ1.le fun m => (hadm m).2) hρ0 hρ1 hf]
  congr 1; funext m
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hε hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
  ring

end
end Desingularization.LogResolution.FiberSystems.DeckSetTranslation
