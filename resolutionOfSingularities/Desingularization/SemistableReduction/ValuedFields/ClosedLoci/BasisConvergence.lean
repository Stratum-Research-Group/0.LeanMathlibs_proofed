import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ConjugateMembership
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FinitenessEstimates

section
variable {p j : ℕ} {P : Type u} [NormedField P] {G : GlobalFrame p j P} {H : Type u} [NormedField H]
  {m₀ : ℕ} {M : Matrix (Fin m₀) (Fin m₀) G.E}

lemma dist_le_of_le_right {A : Type u} [NormedField A] (i : A →+* H) (hi : ∀ a, ‖i a‖ = ‖a‖) (S₁ S₂ : G.E →+* A)
    {c : ℝ} (h : LengthLe G M S₁ S₂ c) : LengthLe G M (i.comp S₁) (i.comp S₂) c := by
  refine ⟨h.1, fun a b => ?_⟩
  rw [matrix_eq_expansion, matrix_eq_expansion]
  simp only [Matrix.map_apply, hi]
  exact h.2 a b

lemma dist_le_of_le_left {A : Type u} [NormedField A] (i : A →+* H) (hi : ∀ a, ‖i a‖ = ‖a‖) (S₁ S₂ : G.E →+* A)
    {c : ℝ} (h : LengthLe G M (i.comp S₁) (i.comp S₂) c) : LengthLe G M S₁ S₂ c := by
  refine ⟨h.1, fun a b => ?_⟩
  have h2 := h.2 a b
  rw [matrix_eq_expansion, matrix_eq_expansion] at h2
  simp only [Matrix.map_apply, hi] at h2
  exact h2

end

lemma tendsto_basis {H : Type u} [NormedField H] (Hf : Subfield H) {j q : ℕ} (u : Fin j → H)
    (hu : ∀ m, u m ∈ Hf) (B : ℝ)
    (h : ∀ y ∈ Hf, ∃! c : (Fin j → Fin q) → Hf,
      y = ∑ I, (∏ m, u m ^ (I m : ℕ)) * (c I : H) ^ q ∧ ∀ I, ‖c I‖ ^ q ≤ B * ‖y‖) (x : Hf) :
    ∃! z : (Fin j → Fin q) → Hf,
      x = ∑ I, (∏ m, (⟨u m, hu m⟩ : Hf) ^ (I m : ℕ)) * z I ^ q ∧ ∀ I, ‖z I‖ ^ q ≤ B * ‖x‖ := by
  have key : ∀ z : (Fin j → Fin q) → Hf, ((x : H) = ∑ I, (∏ m, u m ^ (I m : ℕ)) * (z I : H) ^ q) ↔
      x = ∑ I, (∏ m, (⟨u m, hu m⟩ : Hf) ^ (I m : ℕ)) * z I ^ q := fun z => by
    rw [Subtype.ext_iff]; push_cast; rfl
  exact (existsUnique_congr fun z => (key z).and Iff.rfl).mp (h x x.2)

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FinitenessEstimates
