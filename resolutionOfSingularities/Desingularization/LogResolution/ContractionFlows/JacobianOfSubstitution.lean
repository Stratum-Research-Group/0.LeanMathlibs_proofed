import Desingularization.LogResolution.ContractionFlows.ZeroConstantSubstitution
import Desingularization.LogResolution.ContractionFlows.TaylorShiftSubstitution
import Desingularization.LogResolution.ContractionFlows.JacobianChainRule
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma formalPartialDeriv_translateSubst (x : Fin j → P) (a b : Fin j) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x a) = if a = b then 1 else 0 := by
  classical
  ext K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, map_add, coeff_C, coeff_X]
  by_cases hab : a = b
  · subst hab
    by_cases hK : K = 0
    · subst hK; simp
    · have h1 : K + Finsupp.single a 1 ≠ 0 := by simp
      have h2 : K + Finsupp.single a 1 ≠ Finsupp.single a 1 := by
        intro h; exact hK (by simpa using h)
      simp [h1, h2, coeff_one, hK]
  · have h1 : K + Finsupp.single b 1 ≠ 0 := by simp
    have h2 : K + Finsupp.single b 1 ≠ Finsupp.single a 1 := by
      intro h
      have := congrArg (fun f => f b) h
      simp [Ne.symm hab] at this
    simp [h1, h2, hab]

lemma formalPartialDeriv_comp_translateSubst {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (b : Fin j) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) F) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b F) := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := exists_isAdmissibleSubst_translateSubst hx
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp hA h0 h1 hF b, Finset.sum_eq_single b]
  · rw [formalPartialDeriv_translateSubst, if_pos rfl, mul_one]
  · intro a _ hab; rw [formalPartialDeriv_translateSubst, if_neg hab, mul_zero]
  · intro h; exact absurd (Finset.mem_univ b) h

lemma coeff_single_one_eq_constantCoeff_formalPartialDeriv (b : Fin j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    coeff (Finsupp.single b 1) G = constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b G) := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]; simp

theorem coeff_single_one_mvTaylorShiftSubConst {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : CoeffNormLeOne F) (b : Fin j) :
    coeff (Finsupp.single b 1) (mvTaylorShiftSubConst x F) = Desingularization.NonarchimedeanAnalysis.evalTsum x (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b F) := by
  classical
  have hne : (Finsupp.single b 1 : Fin j →₀ ℕ) ≠ 0 := by simp
  rw [mvTaylorShiftSubConst, map_sub, coeff_C, if_neg hne, sub_zero, coeff_single_one_eq_constantCoeff_formalPartialDeriv,
    formalPartialDeriv_comp_translateSubst hx (hasBoundedCoeffs_of_coeffNormLeOne hF), constantCoeff_comp_translateSubst hx (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_of_coeffNormLeOne hF) b)]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma exists_boundedSeries_jacobian_eq_det (F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hF : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F m)) :
    ∃ D : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, (D : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F ∧
      D = (Matrix.of fun a b => (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hF a) b⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)).det := by
  refine ⟨_, ?_, rfl⟩
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  have := AlgHom.map_det (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val
    (Matrix.of fun a b => (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hF a) b⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P))
  exact this.trans rfl

lemma hasBoundedCoeffs_jacobian (F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hF : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F m)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) := by
  obtain ⟨D, hD, -⟩ := exists_boundedSeries_jacobian_eq_det F hF
  rw [← hD]; exact D.2

lemma evalTsum_jacobian_eq_det {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) (F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hF : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F m)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) = (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F a))).det := by
  obtain ⟨D, hD, hD2⟩ := exists_boundedSeries_jacobian_eq_det F hF
  rw [← hD]
  show Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom y hy D = _
  rw [hD2, AlgHom.map_det]; rfl

theorem eq_of_subst_eq_of_evalTsum_jacobian_ne_zero {F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : ∀ m, CoeffNormLeOne (F m)) {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y)
    (hjac : Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) ≠ 0)
    {Γ₁ Γ₂ : Fin j → PowerSeries P} (h1 : ∀ m, PowerSeries.constantCoeff (Γ₁ m) = 0)
    (h2 : ∀ m, PowerSeries.constantCoeff (Γ₂ m) = 0)
    (h : ∀ m, (subst Γ₁ (mvTaylorShiftSubConst y (F m)) : PowerSeries P) = subst Γ₂ (mvTaylorShiftSubConst y (F m))) : Γ₁ = Γ₂ := by
  set E : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => mvTaylorShiftSubConst y (F m) with hEdef
  have hE0 : ∀ m, constantCoeff (E m) = 0 := fun m => (coeffNormLeOne_mvTaylorShiftSubConst hy (hF m)).2.1
  set A : Matrix (Fin j) (Fin j) P := Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F a)) with hAdef
  have hdet : A.det ≠ 0 := by
    rw [hAdef, ← evalTsum_jacobian_eq_det hy F (fun m => hasBoundedCoeffs_of_coeffNormLeOne (hF m))]; exact hjac
  have hU : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  obtain ⟨G, hG0, -, -, hEG⟩ := PowerVariableSubstitution.exists_subst_inverse_of_mul_eq_one E A A⁻¹ hE0
    (fun m l => by rw [hEdef, coeff_single_one_mvTaylorShiftSubConst hy (hF m) l]; rfl) (Matrix.mul_nonsing_inv _ hU)
  have key : ∀ (Γ : Fin j → PowerSeries P), (∀ m, PowerSeries.constantCoeff (Γ m) = 0) →
      ∀ l, Γ l = subst (fun s => (subst Γ (E s) : PowerSeries P)) (G l) := by
    intro Γ hΓ l
    have hΓ' : ∀ m, MvPowerSeries.constantCoeff (Γ m) = 0 := hΓ
    rw [← subst_subst hE0 hΓ' (G l), hEG l, subst_X_of_constantCoeff_eq_zero hΓ' l]
  funext l
  rw [key Γ₁ h1 l, key Γ₂ h2 l]
  congr 1; funext s; exact h s

theorem evalTsum_jacobian_ne_zero_of_hasConstantNorm {w β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, CoeffNormLeOne (w m) ∧ constantCoeff (w m) = 0)
    (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => subst w (β' m))) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (w m)) (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') ≠ 0 := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ w := fun m => ⟨fun I => (hw m).1 I, by rw [(hw m).2, norm_zero]; exact hρ0⟩
  have hsub : (fun m => subst w (β' m)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (β' m) :=
    funext fun m => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hw l).2) (β' m)).symm
  rw [hsub, BaseChangeConjugation.jacobian_comp_eq_mul hA hβ' hρ0 hρ1] at hJ
  have hn := BaseChangeConjugation.norm_evalTsum_of_hasConstantNorm hJ ha
  have hne : Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn; exact hJ.1 (norm_eq_zero.1 hn.symm)
  have hb1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') := hasBoundedCoeffs_jacobian β' hβ'
  have hb2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w) := hasBoundedCoeffs_jacobian w fun m => hasBoundedCoeffs_of_coeffNormLeOne (hw m).1
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA hρ0 hρ1.le hb1) hb2,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hA hρ0 hρ1 hρ hb1] at hne
  exact left_ne_zero_of_mul hne

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
