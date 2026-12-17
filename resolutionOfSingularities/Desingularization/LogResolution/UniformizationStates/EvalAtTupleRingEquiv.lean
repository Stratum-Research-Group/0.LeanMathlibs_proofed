import Desingularization.LogResolution.UniformizationStates.InvariantConstantCoeff
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma isIntegralConstantCoeffLtOne_comp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne τ) (hσ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne σ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ a) := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.exists_isAdmissibleSubst_radius_lt_one hτ (a := 0) (fun m => by simp)
  intro a
  refine ⟨fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA h0 h1.le (hσ.hasBoundedCoeffs a)) I).trans
    ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA h0 h1.le (hσ.hasBoundedCoeffs a)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hσ a).1)), ?_⟩
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.constantCoeff_comp hτ (hσ.hasBoundedCoeffs a)]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.inOpenUnitPolydisc_evalTsum hσ (fun m => (hτ m).2) a

lemma evalAtTuple_comp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne τ) (hσ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne σ) {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) :
    Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple (fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ a)) x = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple σ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ x) := by
  funext a
  exact Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_comp hτ hx (hσ.hasBoundedCoeffs a)

lemma evalAtTuple_X {x : Fin j → Q} : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)) x = x := by
  funext m
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

variable (g : Q ≃+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖)
include hg

lemma norm_symm_apply : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by rw [← hg, RingEquiv.apply_symm_apply]

lemma inOpenUnitPolydisc_apply {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => g (x m) := fun m => by
  rw [hg]
  exact hx m

lemma inOpenUnitPolydisc_symm_apply {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => g.symm (x m) := fun m => by
  rw [norm_symm_apply g hg]
  exact hx m

lemma evalTsum_map_ringEquiv {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (map (g : Q →+* Q) f) = g (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => g.symm (x m)) f) := by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_map (g : Q →+* Q) hg (inOpenUnitPolydisc_symm_apply g hg hx) hf
  simpa using h

lemma evalAtTuple_map_ringEquiv {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hσ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne σ) {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) :
    Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple (fun a => map (g : Q →+* Q) (σ a)) x = fun m => g (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple σ (fun l => g.symm (x l)) m) := by
  funext m
  exact evalTsum_map_ringEquiv g hg hx (hσ.hasBoundedCoeffs m)

lemma isIntegralConstantCoeffLtOne_map {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hσ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne σ) : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne fun a => map (g : Q →+* Q) (σ a) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_map (g : Q →+* Q) hg hσ

end
end Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
