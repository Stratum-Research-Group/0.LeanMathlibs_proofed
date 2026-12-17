import Desingularization.SemistableReduction.TaylorPolydiscs.GraphPointCoordinates
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.TransitionBound

section
variable {p j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {H : Type u} [NormedField H]
  {m₀ : ℕ} {M : Matrix (Fin m₀) (Fin m₀) G.E}

lemma distLe_comp_isometry {A : Type u} [NormedField A] (i : A →+* H) (hi : ∀ a, ‖i a‖ = ‖a‖) (S₁ S₂ : G.E →+* A)
    {c : ℝ} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M S₁ S₂ c) : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (i.comp S₁) (i.comp S₂) c := by
  refine ⟨h.1, fun a b => ?_⟩
  rw [map_mul_inv_map_comp, map_mul_inv_map_comp]
  simp only [Matrix.map_apply, hi]
  exact h.2 a b

lemma distLe_of_distLe_comp_isometry {A : Type u} [NormedField A] (i : A →+* H) (hi : ∀ a, ‖i a‖ = ‖a‖) (S₁ S₂ : G.E →+* A)
    {c : ℝ} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (i.comp S₁) (i.comp S₂) c) : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M S₁ S₂ c := by
  refine ⟨h.1, fun a b => ?_⟩
  have h' := h.2 a b
  rw [map_mul_inv_map_comp, map_mul_inv_map_comp] at h'
  simp only [Matrix.map_apply, hi] at h'
  exact h'

end

lemma existsUnique_expansion_in_subfield {H : Type u} [NormedField H] (Hf : Subfield H) {j q : ℕ} (u : Fin j → H)
    (hu : ∀ m, u m ∈ Hf) (B : ℝ)
    (h : ∀ y ∈ Hf, ∃! c : (Fin j → Fin q) → Hf,
      y = ∑ I, (∏ m, u m ^ (I m : ℕ)) * (c I : H) ^ q ∧ ∀ I, ‖c I‖ ^ q ≤ B * ‖y‖) (x : Hf) :
    ∃! z : (Fin j → Fin q) → Hf,
      x = ∑ I, (∏ m, (⟨u m, hu m⟩ : Hf) ^ (I m : ℕ)) * z I ^ q ∧ ∀ I, ‖z I‖ ^ q ≤ B * ‖x‖ := by
  have key : ∀ z : (Fin j → Fin q) → Hf, ((x : H) = ∑ I, (∏ m, u m ^ (I m : ℕ)) * (z I : H) ^ q) ↔
      x = ∑ I, (∏ m, (⟨u m, hu m⟩ : Hf) ^ (I m : ℕ)) * z I ^ q := fun z => by
    rw [Subtype.ext_iff]; push_cast; rfl
  exact (existsUnique_congr fun z => (key z).and Iff.rfl).mp (h x x.2)

end Desingularization.SemistableReduction.UniversalPolydiscs.TransitionBound
