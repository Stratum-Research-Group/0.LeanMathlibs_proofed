import Desingularization.LogResolution.OrthonormalFrames.BaseQuotientData
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame (baseToAll_mul baseToAll_add baseToAll_sub baseToAll_sum baseToAll_one hasBoundedCoeffs_baseToAll supNorm_baseToAll coeff_mapDomain_castLE_baseToAll liftAlgHom liftAlgHom_apply)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : QuotientKind} {Y : DescentLevel p η t j hj κ} (D : BaseQuotientData Y)
include D

noncomputable def substSubring : Subring P where
  carrier := {x | ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ x = evalBaseSubst (Y := Y) (hj := hj) g}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f * g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hf hg, (evalBaseSubst_mul D hf hg).symm⟩
  one_mem' := ⟨1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, (evalBaseSubst_one D).symm⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f + g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hf hg, (evalBaseSubst_add D hf hg).symm⟩
  zero_mem' := ⟨0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, (evalBaseSubst_zero D).symm⟩
  neg_mem' := by rintro _ ⟨f, hf, rfl⟩; exact ⟨-f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg hf, (evalBaseSubst_neg D hf).symm⟩

lemma norm_le_norm_sum_mul_basisElem_of_mem_substSubring (r : Fin D.d → P) (hr : ∀ i, r i ∈ substSubring D) (i : Fin D.d) :
    ‖r i‖ ≤ ‖∑ i', r i' * basisElem D i'‖ := by
  choose c hc hrc using hr
  have e : r = fun i => evalBaseSubst (c i) := funext hrc
  subst e
  exact norm_evalBaseSubst_le_norm_sum_mul_basisElem D c hc i

lemma norm_le_norm_sum_mul_basisElem_of_div_substSubring (q : Fin D.d → P) (hq : ∀ i, ∃ A ∈ substSubring D, ∃ B ∈ substSubring D, B ≠ 0 ∧ q i = A / B) (i : Fin D.d) :
    ‖q i‖ ≤ ‖∑ i', q i' * basisElem D i'‖ := by
  classical
  choose A hA B hB hB0 hq using hq
  have hBp0 : (∏ l, B l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hB0 l
  have hmem : ∀ i, (∏ l, B l) * q i ∈ substSubring D := by
    intro i
    have e : (∏ l, B l) * q i = A i * ∏ l ∈ Finset.univ.erase i, B l := by
      rw [hq i, ← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i)]
      field_simp [hB0 i]
    rw [e]
    exact mul_mem (hA i) (prod_mem fun l _ => hB l)
  have h := norm_le_norm_sum_mul_basisElem_of_mem_substSubring D (fun i => (∏ l, B l) * q i) hmem i
  simp only [mul_assoc, ← Finset.mul_sum, norm_mul] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.2 hBp0)

lemma exists_div_substSubring_norm_sub_lt (x : P) (hx : x ∈ Y.T.K') : ∃ q : P, (∃ A ∈ substSubring D, ∃ B ∈ substSubring D, B ≠ 0 ∧ q = A / B) ∧
    (‖x - q‖ < ‖x‖ ∨ x - q = 0) := by
  by_cases h0 : x = 0
  · exact ⟨0, ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp⟩, Or.inr (by simp [h0])⟩
  obtain ⟨a, b, g, g', hg, hg', ha, hb, hlt⟩ := Y.K'_imm x hx h0
  have ea : Y.ξ a = evalBaseSubst g := by rw [evalBaseSubst, ← ha, boundedEvalExt_coe]
  have eb : Y.ξ b = evalBaseSubst g' := by rw [evalBaseSubst, ← hb, boundedEvalExt_coe]
  have hb0 : Y.ξ b ≠ 0 := by
    intro h
    rw [h, div_zero, sub_zero] at hlt
    exact lt_irrefl _ hlt
  exact ⟨_, ⟨_, ⟨g, hg, ea⟩, _, ⟨g', hg', eb⟩, hb0, rfl⟩, Or.inl hlt⟩

lemma norm_le_norm_sum_mul_basisElem_of_mem_coeffField (c : Fin D.d → P) (hc : ∀ i, c i ∈ Y.T.K') (i : Fin D.d) :
    ‖c i‖ ≤ ‖∑ i', c i' * basisElem D i'‖ := by
  classical
  by_cases hci : c i = 0
  · rw [hci, norm_zero]; exact norm_nonneg _
  choose q hq hcl using fun l => exists_div_substSubring_norm_sub_lt D (c l) (hc l)
  have : Nonempty (Fin D.d) := ⟨i⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_max fun l => ‖c l‖
  set M := ‖c i0‖
  have hM : 0 < M := lt_of_lt_of_le (norm_pos_iff.2 hci) (hi0 i)
  have hqn : ∀ l, ‖q l‖ = ‖c l‖ := fun l => by
    rcases hcl l with h | h
    · exact norm_eq_of_norm_sub_lt h
    · rw [sub_eq_zero] at h; rw [h]
  have hS : M ≤ ‖∑ l, q l * basisElem D l‖ := by
    have h := norm_le_norm_sum_mul_basisElem_of_div_substSubring D q hq i0
    rw [hqn] at h
    exact h
  have hDl : ‖∑ l, (c l - q l) * basisElem D l‖ < M := by
    refine norm_sum_lt_of_forall_lt _ _ hM fun l _ => ?_
    rw [norm_mul]
    have h1 : ‖c l - q l‖ < M := by
      rcases hcl l with h | h
      · exact lt_of_lt_of_le h (hi0 l)
      · rw [h, norm_zero]; exact hM
    calc ‖c l - q l‖ * ‖basisElem D l‖ ≤ ‖c l - q l‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_basisElem_le_one D l) (norm_nonneg _)
      _ < M := by rw [mul_one]; exact h1
  have hsum : ∑ l, c l * basisElem D l = ∑ l, q l * basisElem D l + ∑ l, (c l - q l) * basisElem D l := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum, norm_add_eq_left_of_lt (lt_of_lt_of_le hDl hS)]
  exact (hi0 i).trans hS

end
end Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation
