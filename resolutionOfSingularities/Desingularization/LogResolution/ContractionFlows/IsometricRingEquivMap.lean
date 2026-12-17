import Desingularization.LogResolution.ContractionFlows.BaseMapBaseChange
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

section
variable {P Q : Type u} [NormedField P] [NormedField Q] [IsUltrametricDist Q] {j : ℕ}

lemma supNorm_map_of_isometry (φ : P →+* Q) (hφ : ∀ x, ‖φ x‖ = ‖x‖) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.supNorm (map φ f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  congr 1
  funext I
  rw [coeff_map, hφ]

lemma norm_symm_apply (g : Q ≃+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) (x : Q) : ‖g.symm x‖ = ‖x‖ := by
  have h := hg (g.symm x)
  rw [RingEquiv.apply_symm_apply] at h
  exact h.symm

variable [CompleteSpace Q]

lemma evalTsum_map_ringEquiv (g : Q ≃+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) {c : Fin j → Q} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c)
    {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.evalTsum c (map (g : Q →+* Q) F) = g (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => g.symm (c m)) F) := by
  have hc' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => g.symm (c m)) := fun m => by rw [norm_symm_apply g hg]; exact hc m
  have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hc' hF
  have hcont : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← (hs.hasSum.map g hcont).tsum_eq]
  congr 1
  funext I
  simp [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]

lemma norm_constantCoeff_jacobian_eq_one {ρ : ℝ} {τ F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hF : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F l)) (hCN : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F)) (g : Q →+* Q)
    (hg : ∀ x, ‖g x‖ = ‖x‖) (h : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (F l) = map g (F l))
    (hc : ∀ m, ‖constantCoeff (τ m)‖ < 1) : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ)‖ = 1 := by
  have hchain := jacobian_comp_eq_mul hadm hF hρ0 hρ1
  rw [show (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (F l)) = fun l => map g (F l) from funext h, jacobian_map] at hchain
  have hc2 := congrArg constantCoeff hchain
  rw [map_mul, constantCoeff_comp, constantCoeff_map] at hc2
  have he := norm_evalTsum_of_hasConstantNorm hCN (a := fun m => constantCoeff (τ m)) hc
  have hn := congrArg norm hc2
  rw [norm_mul, hg, he] at hn
  have hpos : 0 < ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F)‖ := norm_pos_iff.2 hCN.1
  have key := hn.symm
  rw [mul_eq_left₀ hpos.ne'] at key
  exact key

end

end Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation
