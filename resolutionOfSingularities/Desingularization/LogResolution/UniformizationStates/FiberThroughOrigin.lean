import Desingularization.LogResolution.UniformizationStates.PolydiscAutomorphism
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

lemma norm_comp_of_norm_map_eq {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (i : P →+* Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) (x : Fin j → P) : ‖(fun l => i (x l))‖ = ‖x‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => by
      rw [hi]; exact norm_le_pi_norm x l)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => by
      rw [← hi]; exact norm_le_pi_norm (fun l => i (x l)) l)

lemma evalAtTuple_zero {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ 0 = fun m => constantCoeff (τ m) := by
  funext m
  exact Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_zero _

section
variable {k : Type u} [Field k] {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O}

lemma le_norm_sub_of_mem_fiberThroughOrigin (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) {ρ : ℝ}
    (hρ : ∀ b ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), b ≠ 0 → ρ ≤ ‖b‖)
    {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q)
    (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (hF1 : Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = (fun a m => i (a m)) '' Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    {z b : Fin j → Q} (hz : z ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hb : b ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hzb : z ≠ b) : ρ ≤ ‖z - b‖ := by
  have : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  have hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => (G.O_eq _).1 (β m).2
  set βQ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) with hβQdef
  have hβQ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (βQ m) := fun m => Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.hasBoundedCoeffs_map i hi (hβ m)
  obtain ⟨g', τ', hτ'0, hC⟩ := hH.all Q i hQ hi b hb.1
  have hgI := hC.1
  have hτ' := hC.2.1
  have hconj : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (βQ m) = map (g' : Q →+* Q) (βQ m) := hC.2.2.1
  obtain ⟨τi, hτi, hl, hr⟩ := exists_inverse_evalAtTuple hτ'
  have hτi1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτi
  have hτ'1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ'
  have h0b : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ' 0 = b := by rw [evalAtTuple_zero]; funext m; exact hτ'0 m
  have hgc : ∀ m, g' (constantCoeff (βQ m)) = constantCoeff (βQ m) := fun m => by
    have := evalTsum_evalAtTuple_eq_map_evalTsum g' hgI hτ' hβQ hβQ hconj (w := 0) (fun l => by simp) m
    rw [h0b, hb.2 m] at this
    simp only [Pi.zero_apply, map_zero] at this
    rw [show (fun _ : Fin j => (0 : Q)) = 0 from rfl, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_zero] at this; exact this.symm
  set w := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi z with hw
  have hwD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc w := inOpenUnitPolydisc_evalAtTuple hτi1 hz.1
  set y : Fin j → Q := fun l => g'.symm (w l) with hy
  have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := inOpenUnitPolydisc_symm_apply g' hgI hwD
  have hyF : y ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin βQ := ⟨hyD, fun m => by
    apply g'.injective
    rw [hgc, ← evalTsum_evalAtTuple_eq_map_evalTsum g' hgI hτ' hβQ hβQ hconj hwD m, hr z hz.1, hz.2 m]⟩
  have hy0 : y ≠ 0 := by
    intro h
    apply hzb
    have hw0 : w = 0 := by
      funext l
      have := congrFun h l
      simp only [hy, Pi.zero_apply] at this
      simpa using congrArg g' this
    rw [← hr z hz.1, ← hw, hw0, h0b]
  rw [hF1] at hyF
  obtain ⟨y₀, hy₀, hy₀e⟩ := hyF
  have hy₀0 : y₀ ≠ 0 := by
    rintro rfl; apply hy0; rw [← hy₀e]; funext l; simp
  have h1 : ρ ≤ ‖y‖ := by rw [← hy₀e, norm_comp_of_norm_map_eq i hi]; exact hρ y₀ hy₀ hy₀0
  refine h1.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_)
  have hτib : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi b = 0 := by rw [← h0b, hl 0 (fun l => by simp)]
  have := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.norm_evalAtTuple_sub_le hτi1 hb.1 hz.1 (norm_nonneg (z - b)) (fun m => norm_le_pi_norm (z - b) m) l
  rw [hτib] at this
  simp only [Pi.zero_apply, sub_zero] at this
  rw [hy, PolydiscAutomorphisms.norm_symm_apply g' hgI]
  exact this

end
end Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
