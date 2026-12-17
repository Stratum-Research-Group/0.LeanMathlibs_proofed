import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.IntegralSubstitution
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.UnitRescaleCurve
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.JacobianMap
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma lift_pderiv_recenter (x : Fin j → P) (a b : Fin j) :
    pairing b (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x a) = if a = b then 1 else 0 := by
  classical
  ext K
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter, map_add, coeff_C, coeff_X]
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

lemma lift_pderiv_comp_recenter {x : Fin j → P} (hx : IsInDomain x) {F : series j P} (hF : IsBounded F) (b : Fin j) :
    pairing b (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) F) = comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) (pairing b F) := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := rescale_admissible hx
  rw [pderiv_comp hA h0 h1 hF b, Finset.sum_eq_single b]
  · rw [lift_pderiv_recenter, if_pos rfl, mul_one]
  · intro a _ hab; rw [lift_pderiv_recenter, if_neg hab, mul_zero]
  · intro h; exact absurd (Finset.mem_univ b) h

lemma lift_coeff_single (b : Fin j) (G : series j P) :
    coeff (Finsupp.single b 1) G = constantCoeff (pairing b G) := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv]; simp

theorem linear_recenter {x : Fin j → P} (hx : IsInDomain x) {F : series j P} (hF : IntegralityCondition F) (b : Fin j) :
    coeff (Finsupp.single b 1) (recenter x F) = evalAt x (pairing b F) := by
  classical
  have hne : (Finsupp.single b 1 : Fin j →₀ ℕ) ≠ 0 := by simp
  rw [recenter, map_sub, coeff_C, if_neg hne, sub_zero, lift_coeff_single,
    lift_pderiv_comp_recenter hx (rescale_isIntegral_bounded hF), rescale_constantCoeff_comp_recenter hx (isBounded_pderiv (rescale_isIntegral_bounded hF) b)]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma lift_jacobian_norm_le (F : Fin j → series j P) (hF : ∀ m, IsBounded (F m)) :
    ∃ D : bounded (Fin j) P, (D : series j P) = jacobian F ∧
      D = (Matrix.of fun a b => (⟨pairing b (F a), isBounded_pderiv (hF a) b⟩ : bounded (Fin j) P)).det := by
  refine ⟨_, ?_, rfl⟩
  unfold jacobian
  have := AlgHom.map_det (bounded (Fin j) P).val
    (Matrix.of fun a b => (⟨pairing b (F a), isBounded_pderiv (hF a) b⟩ : bounded (Fin j) P))
  exact this.trans rfl

lemma lift_isBounded_jacobian (F : Fin j → series j P) (hF : ∀ m, IsBounded (F m)) : IsBounded (jacobian F) := by
  obtain ⟨D, hD, -⟩ := lift_jacobian_norm_le F hF
  rw [← hD]; exact D.2

lemma lift_evalAt_jacobian {y : Fin j → P} (hy : IsInDomain y) (F : Fin j → series j P) (hF : ∀ m, IsBounded (F m)) :
    evalAt y (jacobian F) = (Matrix.of fun a b => evalAt y (pairing b (F a))).det := by
  obtain ⟨D, hD, hD2⟩ := lift_jacobian_norm_le F hF
  rw [← hD]
  show evalHom y hy D = _
  rw [hD2, AlgHom.map_det]; rfl

theorem injective_of_etale {F : Fin j → series j P} (hF : ∀ m, IntegralityCondition (F m)) {y : Fin j → P} (hy : IsInDomain y)
    (hjac : evalAt y (jacobian F) ≠ 0)
    {Γ₁ Γ₂ : Fin j → PowerSeries P} (h1 : ∀ m, PowerSeries.constantCoeff (Γ₁ m) = 0)
    (h2 : ∀ m, PowerSeries.constantCoeff (Γ₂ m) = 0)
    (h : ∀ m, (subst Γ₁ (recenter y (F m)) : PowerSeries P) = subst Γ₂ (recenter y (F m))) : Γ₁ = Γ₂ := by
  set E : Fin j → series j P := fun m => recenter y (F m) with hEdef
  have hE0 : ∀ m, constantCoeff (E m) = 0 := fun m => (recenter_isIntegral hy (hF m)).2.1
  set A : Matrix (Fin j) (Fin j) P := Matrix.of fun a b => evalAt y (pairing b (F a)) with hAdef
  have hdet : A.det ≠ 0 := by
    rw [hAdef, ← lift_evalAt_jacobian hy F (fun m => rescale_isIntegral_bounded (hF m))]; exact hjac
  have hU : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  obtain ⟨G, hG0, -, -, hEG⟩ := ExpansionDerivation.inv_eq E A A⁻¹ hE0
    (fun m l => by rw [hEdef, linear_recenter hy (hF m) l]; rfl) (Matrix.mul_nonsing_inv _ hU)
  have key : ∀ (Γ : Fin j → PowerSeries P), (∀ m, PowerSeries.constantCoeff (Γ m) = 0) →
      ∀ l, Γ l = subst (fun s => (subst Γ (E s) : PowerSeries P)) (G l) := by
    intro Γ hΓ l
    have hΓ' : ∀ m, MvPowerSeries.constantCoeff (Γ m) = 0 := hΓ
    rw [← subst_subst hE0 hΓ' (G l), hEG l, subst_X hΓ' l]
  funext l
  rw [key Γ₁ h1 l, key Γ₂ h2 l]
  congr 1; funext s; exact h s

theorem jacobian_at_point {w β' : Fin j → series j P} (hw : ∀ m, IntegralityCondition (w m) ∧ constantCoeff (w m) = 0)
    (hβ' : ∀ m, IsBounded (β' m)) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian fun m => subst w (β' m))) {a : Fin j → P} (ha : IsInDomain a) :
    evalAt (fun m => evalAt a (w m)) (jacobian β') ≠ 0 := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius ha
  have hA : IsAdmissible ρ w := fun m => ⟨fun I => (hw m).1 I, by rw [(hw m).2, norm_zero]; exact hρ0⟩
  have hsub : (fun m => subst w (β' m)) = fun m => comparison w (β' m) :=
    funext fun m => (comp_eq_subst (fun l => (hw l).2) (β' m)).symm
  rw [hsub, JacobianInverse.hasBoundedCoeffs_jacobian_comp hA hβ' hρ0 hρ1] at hJ
  have hn := JacobianInverse.norm_evalAt_eq_norm_constantCoeff hJ ha
  have hne : evalAt a (comparison w (jacobian β') * jacobian w) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn; exact hJ.1 (norm_eq_zero.1 hn.symm)
  have hb1 : IsBounded (jacobian β') := lift_isBounded_jacobian β' hβ'
  have hb2 : IsBounded (jacobian w) := lift_isBounded_jacobian w fun m => rescale_isIntegral_bounded (hw m).1
  rw [eval_mul ha (hasBoundedCoeffs_comp hA hρ0 hρ1.le hb1) hb2,
    evalAt_comp hA hρ0 hρ1 hρ hb1] at hne
  exact left_ne_zero_of_mul hne

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
