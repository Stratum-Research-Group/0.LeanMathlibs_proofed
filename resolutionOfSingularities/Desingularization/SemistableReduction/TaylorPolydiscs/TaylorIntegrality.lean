import Desingularization.SemistableReduction.TaylorPolydiscs.TaylorShift
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] [PerfectRing P p]

theorem isIntegral_of_zero_of_taylor (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O)
    (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) {H : Type u} [NormedField H] [IsUltrametricDist H]
    [CompleteSpace H] (T₁ : G.E →+* H) (hS : ∀ x, ‖T₁ x‖ = ‖x‖) {d : ℝ} {l : P} (hl0 : l ≠ 0)
    (hdl : d ≤ ‖l‖) (hl1 : ‖l‖ < 1) (e : Fin j → H) (he_le : ∀ m, ‖e m‖ ≤ d)
    (hzero : ∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum e (map T₁ (G.taylor (G.ψ (β x)))) = T₁ (G.ψ (β x))) :
    ∀ m, @IsIntegral G.E H _ _ T₁.toAlgebra (e m) := by
  have hπ : ‖G.ψ (algebraMap P G.O l)‖ = ‖l‖ := norm_psi_algebraMap G l
  have hπ0 : 0 < ‖G.ψ (algebraMap P G.O l)‖ := by
    rw [hπ]
    exact norm_pos_iff.2 hl0
  have hπ1 : ‖G.ψ (algebraMap P G.O l)‖ < 1 := by
    rw [hπ]
    exact hl1
  have hTπ : T₁ (G.ψ (algebraMap P G.O l)) ≠ 0 := by
    intro h
    have h2 := hS (G.ψ (algebraMap P G.O l))
    rw [h, norm_zero] at h2
    linarith
  have hz1 : ∀ m, ‖e m / T₁ (G.ψ (algebraMap P G.O l))‖ ≤ 1 := fun m => by
    rw [norm_div, hS, hπ]
    exact div_le_one_of_le₀ ((he_le m).trans hdl) (norm_nonneg _)
  have hzp : (fun m => T₁ (G.ψ (algebraMap P G.O l)) * (e m / T₁ (G.ψ (algebraMap P G.O l)))) = e := by
    funext m
    field_simp
  have hz' : ∀ m, ‖T₁ (G.ψ (algebraMap P G.O l)) * (e m / T₁ (G.ψ (algebraMap P G.O l)))‖ < 1 :=
    fun m => by
      rw [show T₁ (G.ψ (algebraMap P G.O l)) * (e m / T₁ (G.ψ (algebraMap P G.O l))) = e m from
        congrFun hzp m]
      exact (he_le m).trans_lt (hdl.trans_lt hl1)
  have hz0 : ∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => e m / T₁ (G.ψ (algebraMap P G.O l)))
      (map T₁ (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.differenceSystem G β (G.ψ (algebraMap P G.O l)) x)) = 0 := fun x => by
    have h := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.evalTsum_map_differenceSystem (β := β) (hS := hS) (G.ψ (algebraMap P G.O l)) hz' x
    rw [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.taylorPointHom_apply, hzp, hzero x, sub_self] at h
    exact h
  have hsep := (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.zeros_differenceSystem_finite_and_isSeparable (β := β) (hS := hS) hFZ hj (G.ψ (algebraMap P G.O l)) hπ0 hπ1).2 _ hz1 hz0
  intro m
  letI : Algebra G.E H := T₁.toAlgebra
  have hm : e m = algebraMap G.E H (G.ψ (algebraMap P G.O l)) *
      (e m / T₁ (G.ψ (algebraMap P G.O l))) := (congrFun hzp m).symm
  rw [hm]
  exact IsIntegral.mul isIntegral_algebraMap (hsep m).isIntegral

end

end Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition
