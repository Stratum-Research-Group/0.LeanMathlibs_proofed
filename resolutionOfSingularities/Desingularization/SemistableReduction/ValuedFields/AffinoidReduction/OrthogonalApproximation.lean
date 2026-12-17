import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.NearbyDatum
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.NearbyData
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
open Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence (lift_mul lift_add lift_sub lift_sum lift_one hasBoundedCoeffs_lift supNorm_lift coeff_lift_map liftHom liftHom_apply)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : ExtensionKind} {Y : ChartDatum p η t j hj κ} (D : NearbyDatum Y)
include D

noncomputable def baseRing : Subring P where
  carrier := {x | ∃ g : series j Y.P₀, IsBounded g ∧ x = baseField (Y := Y) (hj := hj) g}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f * g, hasBoundedCoeffs_mul hf hg, (mul_mem_closedBall D hf hg).symm⟩
  one_mem' := ⟨1, hasBoundedCoeffs_one, (one_mem_closedBall D).symm⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f + g, hasBoundedCoeffs_add hf hg, (add_mem_closedBall D hf hg).symm⟩
  zero_mem' := ⟨0, hasBoundedCoeffs_zero, (zero_mem_closedBall D).symm⟩
  neg_mem' := by rintro _ ⟨f, hf, rfl⟩; exact ⟨-f, hasBoundedCoeffs_neg hf, (neg_mem_closedBall D hf).symm⟩

lemma isOrthogonal_ring (r : Fin D.d → P) (hr : ∀ i, r i ∈ baseRing D) (i : Fin D.d) :
    ‖r i‖ ≤ ‖∑ i', r i' * bound D i'‖ := by
  choose c hc hrc using hr
  have : r = fun i => baseField (c i) := funext hrc
  subst this; exact isOrthogonal_algebra D c hc i

lemma isOrthogonal_field (q : Fin D.d → P) (hq : ∀ i, ∃ A ∈ baseRing D, ∃ B ∈ baseRing D, B ≠ 0 ∧ q i = A / B) (i : Fin D.d) :
    ‖q i‖ ≤ ‖∑ i', q i' * bound D i'‖ := by
  classical
  choose A hA B hB hB0 hq using hq
  have hBp0 : (∏ l, B l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hB0 l
  have hmem : ∀ i, (∏ l, B l) * q i ∈ baseRing D := by
    intro i
    have : (∏ l, B l) * q i = A i * ∏ l ∈ Finset.univ.erase i, B l := by
      rw [hq i, ← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i)]
      field_simp [hB0 i]
    rw [this]; exact mul_mem (hA i) (prod_mem fun l _ => hB l)
  have h := isOrthogonal_ring D (fun i => (∏ l, B l) * q i) hmem i
  simp only [mul_assoc, ← Finset.mul_sum, norm_mul] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.2 hBp0)

lemma exists_approximation (x : P) (hx : x ∈ Y.T.K') : ∃ q : P, (∃ A ∈ baseRing D, ∃ B ∈ baseRing D, B ≠ 0 ∧ q = A / B) ∧
    (‖x - q‖ < ‖x‖ ∨ x - q = 0) := by
  by_cases h0 : x = 0
  · exact ⟨0, ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp⟩, Or.inr (by simp [h0])⟩
  obtain ⟨a, b, g, g', hg, hg', ha, hb, hlt⟩ := Y.K'_imm x hx h0
  have ea : Y.ξ a = baseField g := by rw [baseField, ← ha, lift_of]
  have eb : Y.ξ b = baseField g' := by rw [baseField, ← hb, lift_of]
  have hb0 : Y.ξ b ≠ 0 := by
    intro h; rw [h, div_zero, sub_zero] at hlt; exact lt_irrefl _ hlt
  exact ⟨_, ⟨_, ⟨g, hg, ea⟩, _, ⟨g', hg', eb⟩, hb0, rfl⟩, Or.inl hlt⟩

lemma isOrthogonal_extension (c : Fin D.d → P) (hc : ∀ i, c i ∈ Y.T.K') (i : Fin D.d) :
    ‖c i‖ ≤ ‖∑ i', c i' * bound D i'‖ := by
  classical
  by_cases hci : c i = 0
  · rw [hci, norm_zero]; exact norm_nonneg _
  choose q hq hcl using fun l => exists_approximation D (c l) (hc l)
  have : Nonempty (Fin D.d) := ⟨i⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_max fun l => ‖c l‖
  set M := ‖c i0‖
  have hM : 0 < M := lt_of_lt_of_le (norm_pos_iff.2 hci) (hi0 i)
  have hqn : ∀ l, ‖q l‖ = ‖c l‖ := fun l => by
    rcases hcl l with h | h
    · exact norm_eq_of_norm_sub_lt h
    · rw [sub_eq_zero] at h; rw [h]
  have hS : M ≤ ‖∑ l, q l * bound D l‖ := by
    have := isOrthogonal_field D q hq i0; rw [hqn] at this; exact this
  have hDl : ‖∑ l, (c l - q l) * bound D l‖ < M := by
    refine norm_sum_lt _ _ hM fun l _ => ?_
    rw [norm_mul]
    have h1 : ‖c l - q l‖ < M := by
      rcases hcl l with h | h
      · exact lt_of_lt_of_le h (hi0 l)
      · rw [h, norm_zero]; exact hM
    calc ‖c l - q l‖ * ‖bound D l‖ ≤ ‖c l - q l‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_basis_le D l) (norm_nonneg _)
      _ < M := by rw [mul_one]; exact h1
  have hsum : ∑ l, c l * bound D l = ∑ l, q l * bound D l + ∑ l, (c l - q l) * bound D l := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ => ?_; ring
  rw [hsum, norm_add_eq_left (lt_of_lt_of_le hDl hS)]
  exact (hi0 i).trans hS

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.NearbyData
