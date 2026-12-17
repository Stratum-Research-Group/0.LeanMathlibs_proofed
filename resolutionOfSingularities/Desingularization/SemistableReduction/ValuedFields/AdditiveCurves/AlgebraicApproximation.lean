import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.PreactionToAction
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.ClosenessEstimates
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GradedPieceRoots
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
namespace AlgebraicApproximation

lemma norm_eq_of_norm_sub_lt {P : Type u} [NormedField P] [IsUltrametricDist P] {a b : P}
    (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h1 := IsUltrametricDist.norm_add_le_max (a - b) b
  have h2 := IsUltrametricDist.norm_add_le_max (b - a) a
  rw [sub_add_cancel] at h1
  rw [sub_add_cancel, norm_sub_rev] at h2
  apply le_antisymm
  · exact h1.trans (max_le h.le le_rfl)
  · rcases le_max_iff.1 h2 with h3 | h3
    · linarith
    · exact h3

theorem exists_near_algebraic {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P]
    [Algebra k P] (hBig : LargeAction k P) (M : IntermediateField k P) (τ : P) (r s : ℝ) (hrs : r < s)
    (hyp : ∀ h : P ≃ₐ[k] P, IsIsoOver (M : Set P) h → ‖h τ - τ‖ ≤ r) :
    ∃ c ∈ algebraicClosure M P, ‖τ - c‖ ≤ s := by
  haveI := hBig.ac
  have hr0 : 0 ≤ r := by
    have := hyp AlgEquiv.refl ⟨fun _ => rfl, fun _ _ => rfl⟩
    simpa using this
  by_contra H
  push_neg at H
  obtain ⟨t, hrt, hts⟩ := exists_between hrs
  obtain ⟨b, hb⟩ := hBig.onto t (hr0.trans hrt.le)
  let C := algebraicClosure M P
  haveI : IsAlgClosed C := IsAlgClosure.isAlgClosed M
  let φ : C →+* P := algebraMap C P
  obtain ⟨L, σ, hσ, ⟨hτL, hστ⟩, hfix⟩ := Desingularization.SemistableReduction.RegularModels.GeometricFields.SphericallyComplete.exists_sigma φ (b := τ) (b' := τ + b)
    (fun c => by
      rw [add_sub_cancel_left, hb]
      exact lt_trans hts (H c c.2))
  obtain ⟨ρ, hρ, hρσ⟩ := Desingularization.SemistableReduction.RegularModels.GeometricFields.exists_root_of_nested P hBig.sph L σ hσ
  have hρC : ∀ c : C, ρ (c : P) = c := by
    intro c
    obtain ⟨hc, hc'⟩ := hfix c
    exact (hρσ ⟨φ c, hc⟩).trans hc'
  have hρM : ∀ x ∈ M, ρ x = x := by
    intro x hx
    have : x ∈ C := by
      have := (algebraicClosure M P).algebraMap_mem (⟨x, hx⟩ : M)
      simpa using this
    exact hρC ⟨x, this⟩
  let h : P ≃ₐ[k] P := AlgEquiv.ofRingEquiv (f := ρ) (fun x => hρM _ (M.algebraMap_mem x))
  have hiso : IsIsoOver (M : Set P) h := by
    refine ⟨fun x => ?_, fun x hx => hρM x hx⟩
    by_cases hx : x = 0
    · simp [h, hx]
    · exact norm_eq_of_norm_sub_lt (hρ x hx)
  have h1 := hyp h hiso
  have h2 : h τ = τ + b := by
    have := hρσ ⟨τ, hτL⟩
    simp only [h, AlgEquiv.ofRingEquiv_apply]
    rw [this, hστ]
  rw [h2, add_sub_cancel_left, hb] at h1
  linarith

end AlgebraicApproximation
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
