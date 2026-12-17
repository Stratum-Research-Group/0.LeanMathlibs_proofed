import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.InverseBaseChange
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse

section
variable {P Q : Type u} [NormedField P] [NormedField Q] [IsUltrametricDist Q] {j : ℕ}

lemma supNorm_map_of_isometry (φ : P →+* Q) (hφ : ∀ x, ‖φ x‖ = ‖x‖) (f : GlobalFrames.series j P) :
    supNorm (map φ f) = supNorm f := by
  unfold supNorm
  congr 1
  funext I
  rw [coeff_map, hφ]

lemma isometry_symm (g : Q ≃+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) (x : Q) : ‖g.symm x‖ = ‖x‖ := by
  have h := hg (g.symm x)
  rw [RingEquiv.apply_symm_apply] at h
  exact h.symm

variable [CompleteSpace Q]

lemma evalAt_map_equiv (g : Q ≃+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) {c : Fin j → Q} (hc : GlobalFrames.IsInDomain c)
    {F : GlobalFrames.series j Q} (hF : IsBounded F) :
    evalAt c (map (g : Q →+* Q) F) = g (evalAt (fun m => g.symm (c m)) F) := by
  have hc' : GlobalFrames.IsInDomain (fun m => g.symm (c m)) := fun m => by rw [isometry_symm g hg]; exact hc m
  have hs := summable_eval hc' hF
  have hcont : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous
  rw [eval_eq_tsum, eval_eq_tsum, ← (hs.hasSum.map g hcont).tsum_eq]
  congr 1
  funext I
  simp [coeff_map, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, map_prod, map_pow]

lemma isUnit_constantCoeff_jacobian {ρ : ℝ} {τ F : Fin j → GlobalFrames.series j Q} (hadm : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hF : ∀ l, IsBounded (F l)) (hCN : GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian F)) (g : Q →+* Q)
    (hg : ∀ x, ‖g x‖ = ‖x‖) (h : ∀ l, GlobalFrames.comparison τ (F l) = map g (F l))
    (hc : ∀ m, ‖constantCoeff (τ m)‖ < 1) : ‖constantCoeff (GlobalFrames.jacobian τ)‖ = 1 := by
  have hchain := hasBoundedCoeffs_jacobian_comp hadm hF hρ0 hρ1
  rw [show (fun l => GlobalFrames.comparison τ (F l)) = fun l => map g (F l) from funext h, jacobian_map] at hchain
  have hc2 := congrArg constantCoeff hchain
  rw [map_mul, constantCoeff_comp, constantCoeff_map] at hc2
  have he := norm_evalAt_eq_norm_constantCoeff hCN (a := fun m => constantCoeff (τ m)) hc
  have hn := congrArg norm hc2
  rw [norm_mul, hg, he] at hn
  have hpos : 0 < ‖constantCoeff (GlobalFrames.jacobian F)‖ := norm_pos_iff.2 hCN.1
  have key := hn.symm
  rw [mul_eq_left₀ hpos.ne'] at key
  exact key

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse
