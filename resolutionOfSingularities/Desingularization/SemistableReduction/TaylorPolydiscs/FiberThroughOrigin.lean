import Desingularization.SemistableReduction.TaylorPolydiscs.RescaledNonconstantPart
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

lemma exists_ne_zero_le_norm_lt_one (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {ρ : ℝ} (hρ : ρ < 1) : ∃ l : P, l ≠ 0 ∧ ρ ≤ ‖l‖ ∧ ‖l‖ < 1 := by
  obtain ⟨l, hl⟩ := hP.onto (max ρ (1 / 2)) (le_max_of_le_right (by norm_num))
  refine ⟨l, fun h => ?_, by rw [hl]; exact le_max_left _ _, by rw [hl]; exact max_lt hρ (by norm_num)⟩
  rw [h, norm_zero] at hl
  have := le_max_right ρ (1 / 2 : ℝ)
  rw [← hl] at this
  norm_num at this

lemma completeSpace_of_big (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph

theorem fiberThroughOrigin_map_eq_image (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => map i (β m)) = (fun a m => i (a m)) '' Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin β := by
  haveI := completeSpace_of_big hP
  haveI := hP.ac
  ext a
  constructor
  · rintro ⟨ha, hz⟩
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
    obtain ⟨l, hl0, hρl, hl1⟩ := exists_ne_zero_le_norm_lt_one hP hρ1
    have hz' : ∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (β x)) = i (constantCoeff (β x)) := fun x => by
      rw [hz x, constantCoeff_map]
    obtain ⟨c, hc⟩ := (finite_and_exists_lift_of_isAlgClosed hFZ hb hj i hi hl0 hl1).2 a (fun m => (hρ m).trans hρl) hz'
    have hcn : ∀ m, ‖c m‖ < 1 := fun m => by rw [← hi, hc]; exact ha m
    refine ⟨c, ⟨hcn, fun x => i.injective ?_⟩, by funext m; exact hc m⟩
    rw [← evalAt_map i hi hcn (hb x)]
    have : (fun m => i (c m)) = a := funext hc
    rw [this, hz']
  · rintro ⟨c, ⟨hc, hz⟩, rfl⟩
    refine ⟨fun m => by rw [hi]; exact hc m, fun x => ?_⟩
    rw [evalAt_map i hi hc (hb x), hz x, constantCoeff_map]

theorem fiberThroughOrigin_norm_le_finite (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) {ρ : ℝ} (hρ : ρ < 1) : {a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin β | ‖a‖ ≤ ρ}.Finite := by
  haveI := completeSpace_of_big hP
  haveI := hP.ac
  obtain ⟨l, hl0, hρl, hl1⟩ := exists_ne_zero_le_norm_lt_one hP hρ
  refine ((finite_and_exists_lift_of_isAlgClosed hFZ hb hj (RingHom.id P) (fun x => rfl) hl0 hl1).1).subset fun a ha => ?_
  refine ⟨fun m => ((norm_le_pi_norm a m).trans ha.2).trans hρl, fun x => ?_⟩
  have := ha.1.2 x
  simpa using this

end

end Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition
