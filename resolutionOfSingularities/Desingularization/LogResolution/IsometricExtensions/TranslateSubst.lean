import Desingularization.LogResolution.IsometricExtensions.OrderAndAgreement
import Desingularization.LogResolution.IsometricExtensions.SeriesCoefficientMap
import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierPolynomial
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslateCoordinate

open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma formalPartialDeriv_add_C (c : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (x : P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (f + C x) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c f := by
  ext K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_add, coeff_C, if_neg, add_zero]
  intro h
  have := congrArg (fun I : Fin j →₀ ℕ => I c) h
  simp at this

lemma formalPartialDeriv_translateSubst (b : Fin j → P) (c n : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b n) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (X n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, add_comm, formalPartialDeriv_add_C]

lemma jacobian_translateSubst (b : Fin j → P) : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) = 1 := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X (j := j) (P := P)]
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian; congr 1; exact Matrix.ext fun a c => formalPartialDeriv_translateSubst b c a

lemma jacobian_add_C (f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (x : Fin j → P) : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m => f m + C (x m)) = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian; congr 1; exact Matrix.ext fun a c => formalPartialDeriv_add_C c (f a) (x a)

lemma comp_translateSubst_apply {ρ : ℝ} {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ v) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (b : Fin j → P) (n : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b n) = C (b n) + v n := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hv hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X n), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

theorem polydiscAutomorphism_eq_of_evalTsum_eq {w δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hwI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m)) (hw0 : ∀ m, constantCoeff (w m) = 0)
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ') (hwδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (w m) = w m)
    (hwδ' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (w m) = w m) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    (he : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m) = Desingularization.NonarchimedeanAnalysis.evalTsum a (δ' m)) : δ = δ' := by
  obtain ⟨ρ1, h10, h11, hA1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ
  obtain ⟨ρ2, h20, h21, hA2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ'
  obtain ⟨ρ3, h30, hRho3LtOne, hr3⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  set ρ := max ρ1 (max ρ2 ρ3) with hρdef
  have hρ0 : 0 ≤ ρ := le_max_of_le_left h10
  have hρ1 : ρ < 1 := max_lt h11 (max_lt h21 hRho3LtOne)
  have hAδ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA1 (le_max_left _ _)
  have hAδ' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA2 ((le_max_left _ _).trans (le_max_right _ _))
  have har : ∀ m, ‖a m‖ ≤ ρ := fun m => (hr3 m).trans ((le_max_right _ _).trans (le_max_right _ _))
  set b : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m) with hb
  have hbr : ∀ m, ‖b m‖ ≤ ρ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hAδ hρ0 hρ1.le har
  have hbD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b := fun m => (hbr m).trans_lt hρ1
  have hTa : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hρ1.le har
  have hTb : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hρ1.le hbr
  have hAw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ w := fun m => ⟨hwI m, by rw [hw0, norm_zero]; exact hρ0⟩
  have hc : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) f) = Desingularization.NonarchimedeanAnalysis.evalTsum a f := fun f hf => by
    rw [QuotientPolydiscHomogeneity.constantCoeff_comp hTa hρ0 hρ1 hf]; congr 1; funext m; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
  have hint : ∀ f, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) f) := fun f hf =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_exponent_zero_iff.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hTa hρ0 hρ1.le zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_exponent_zero_iff.2 hf))
  set u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (δ m) - C (b m) with hu
  set u' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (δ' m) - C (b m) with hu'
  have hu0 : ∀ m, constantCoeff (u m) = 0 := fun m => by
    simp only [hu, map_sub, constantCoeff_C, hc _ (hδ.1 m).1.hasBoundedCoeffs, hb, sub_self]
  have hu0' : ∀ m, constantCoeff (u' m) = 0 := fun m => by
    simp only [hu', map_sub, constantCoeff_C, hc _ (hδ'.1 m).1.hasBoundedCoeffs, hb, he m, sub_self]
  have hAu : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ u := fun m =>
    ⟨hasIntegralCoeffs_sub (hint _ (hδ.1 m).1) (hasIntegralCoeffs_C ((hbr m).trans hρ1.le)), by rw [hu0, norm_zero]; exact hρ0⟩
  have hAu' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ u' := fun m =>
    ⟨hasIntegralCoeffs_sub (hint _ (hδ'.1 m).1) (hasIntegralCoeffs_C ((hbr m).trans hρ1.le)), by rw [hu0', norm_zero]; exact hρ0⟩
  set W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) (w m) + C (-Desingularization.NonarchimedeanAnalysis.evalTsum b (w m)) with hW
  have key : ∀ v d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ v → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ d → (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp d (w m) = w m) →
      (∀ n, Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b n) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (d n)) →
      ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (W m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (w m) + C (-Desingularization.NonarchimedeanAnalysis.evalTsum b (w m)) := by
    intro v d hv hd hdw hvT m
    rw [hW, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hv hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hTb hρ0 hρ1.le (hwI m).hasBoundedCoeffs) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hv hTb hρ0 hρ1 (hwI m).hasBoundedCoeffs, funext hvT, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hTa hd hρ0 hρ1 (hwI m).hasBoundedCoeffs, hdw]
  have hvT : ∀ (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ v →
      (∀ n, v n = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (d n) - C (b n)) → ∀ n, Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b n) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (d n) := by
    intro v d hv hvd n
    rw [comp_translateSubst_apply hv hρ0 hρ1, hvd]; ring
  have hUU : ∀ m, subst u (W m) = subst u' (W m) := fun m => by
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hu0, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hu0', key u δ hAu hAδ hwδ (hvT u δ hAu fun n => rfl),
      key u' δ' hAu' hAδ' hwδ' (hvT u' δ' hAu' fun n => rfl)]
  have hdet : (DerivativeDefect.linearPartMatrix W).det ≠ 0 := by
    rw [← DerivativeDefect.jacobianAtOrigin_eq_det, ← DerivativeDefect.constantCoeff_jacobian, hW,
      jacobian_add_C (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) (w m)) (fun m => -Desingularization.NonarchimedeanAnalysis.evalTsum b (w m)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hTb hAw hρ0 hρ1,
      jacobian_translateSubst, mul_one, QuotientPolydiscHomogeneity.constantCoeff_comp hTb hρ0 hρ1 (QuotientPolydiscHomogeneity.hasBoundedCoeffs_jacobian fun m => (hwI m).hasBoundedCoeffs)]
    have e : (fun m => constantCoeff (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b m)) = b := by funext m; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
    rw [e, ← norm_ne_zero_iff, QuotientPolydiscHomogeneity.norm_evalTsum_of_hasConstantNorm hJ hbD, norm_ne_zero_iff]
    exact hJ.1
  have huu := eq_of_subst_eq_of_det_ne_zero hu0 hu0' hdet hUU
  funext m
  have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (δ m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (δ' m) := by
    have := congrFun huu m
    simpa [hu, hu'] using this
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_translateSubst_neg ha (hδ.1 m).1.hasBoundedCoeffs, h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_translateSubst_neg ha (hδ'.1 m).1.hasBoundedCoeffs]

end
end Desingularization.LogResolution.FiberSystems.TranslateCoordinate
