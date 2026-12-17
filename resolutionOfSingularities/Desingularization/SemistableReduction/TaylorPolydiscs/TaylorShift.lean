import Desingularization.SemistableReduction.TaylorPolydiscs.OriginFixingAutomorphism
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u}
  [NormedField P] [IsUltrametricDist P]

lemma norm_psi_algebraMap (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (l : P) : ‖G.ψ (algebraMap P G.O l)‖ = ‖l‖ := by
  rw [G.iso]
  have : ((algebraMap P G.O l : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C l := by rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]; rfl
  rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

lemma isBounded_taylor (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (x : G.E) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G.taylor x) := ⟨‖x‖, fun I => G.norm_coeff_taylor_le x I⟩

theorem exists_ne_zero_zero_of_taylor_of_ne [CharP P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O)
    {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H)
    (d : ℝ) (hd : d < 1) (hPt : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d T₁ T₂) (hne : T₁ ≠ T₂) :
    ∃ e : Fin j → H, e ≠ 0 ∧ (∀ m, ‖e m‖ ≤ d) ∧
      ∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum e (map T₁ (G.taylor (G.ψ (β x)))) = T₁ (G.ψ (β x)) := by
  haveI : CharP G.E p := charP_of_injective_ringHom (G.ψ.comp (algebraMap P G.O)).injective p
  obtain ⟨⟨hiso, -, hcβ⟩, hdist⟩ := hPt
  have hS : ∀ x, ‖T₁ x‖ = ‖x‖ := fun x => (hiso x).1
  have hd0 : 0 ≤ d := by have := hdist 1; simpa using this
  obtain ⟨ha, hT⟩ := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.exists_eq_taylorPointHom G.norm_coeff_taylor_le hS G.constantCoeff_taylor G.opb G.taylor_coordinate T₂ (fun x => (hiso x).2.le)
    hd0 hd hdist
  have hu1 : ∀ m, ‖G.ψ (G.u m)‖ ≤ 1 := (G.opb.2 (fun _ => 0) (fun _ => 0)).2
  refine ⟨fun m => T₂ (G.ψ (G.u m)) - T₁ (G.ψ (G.u m)), fun h0 => ?_, fun m =>
    (hdist _).trans (by simpa using mul_le_mul_of_nonneg_left (hu1 m) hd0), fun x => ?_⟩
  · refine hne (RingHom.ext fun x => ?_)
    rw [DFunLike.congr_fun hT x, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.taylorPointHom_apply, h0, evalAt_zero, constantCoeff_map, G.constantCoeff_taylor]
  · rw [hcβ x, DFunLike.congr_fun hT (G.ψ (β x)), Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.taylorPointHom_apply]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition
