import Desingularization.SemistableReduction.OrthonormalFrames.PBasisFrobeniusSum
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation Desingularization.SemistableReduction.AffinoidFrames

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p] {K' : Subfield E} {j m : ℕ}

noncomputable def subfieldMonomial (u : Fin j → K') (I : Fin j → Fin p) : E := ∏ i, ((u i : K') : E) ^ (I i : ℕ)

noncomputable def mixedMonomial (u : Fin j → K') (w : Fin m → E) (α : (Fin j → Fin p) × (Fin m → Fin p)) : E :=
  subfieldMonomial u α.1 * ∏ k, w k ^ (α.2 k : ℕ)

lemma norm_pBasis_apply_le_one (u : Fin j → K') (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (i : Fin j) : ‖((u i : K') : E)‖ ≤ 1 :=
  (hO.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 i

lemma norm_subfieldMonomial_le_one (u : Fin j → K') (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (I : Fin j → Fin p) : ‖(subfieldMonomial u I : E)‖ ≤ 1 := by
  unfold subfieldMonomial
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_pBasis_apply_le_one u hO i)

lemma norm_mixedMonomial_le_one (u : Fin j → K') (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) {w : Fin m → E} (hw : ∀ k, ‖w k‖ ≤ 1)
    (α : (Fin j → Fin p) × (Fin m → Fin p)) : ‖mixedMonomial u w α‖ ≤ 1 := by
  unfold mixedMonomial
  rw [norm_mul, norm_prod]
  refine mul_le_one₀ (norm_subfieldMonomial_le_one u hO _) (by positivity) ?_
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
  intro k _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hw k)

lemma exists_eq_sum_subfieldMonomial_mul_pow (u : Fin j → K') (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (x : E) (hx : x ∈ K') :
    ∃ a : (Fin j → Fin p) → E, (∀ I, a I ∈ K') ∧ (∀ I, ‖a I‖ ^ p ≤ ‖x‖) ∧
      x = ∑ I, subfieldMonomial u I * a I ^ p := by
  obtain ⟨a, ha⟩ := hO.1 ⟨x, hx⟩
  refine ⟨fun I => (a I : E), fun I => (a I).2, fun I => ?_, ?_⟩
  · have h := (hO.2 a I).1
    rw [← ha] at h
    exact h
  · have h := congrArg (fun y : K' => (y : E)) ha
    refine h.trans ?_
    push_cast
    rfl

lemma norm_pow_le_norm_sum_subfieldMonomial_mul_pow (u : Fin j → K') (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (a : (Fin j → Fin p) → E) (ha : ∀ I, a I ∈ K')
    (I : Fin j → Fin p) : ‖a I‖ ^ p ≤ ‖∑ I, subfieldMonomial u I * a I ^ p‖ := by
  have h1 := (hO.2 (fun I => ⟨a I, ha I⟩) I).1
  have h2 : ((∑ I', (∏ i, u i ^ (I' i : ℕ)) * (⟨a I', ha I'⟩ : K') ^ p : K') : E) =
      ∑ I, subfieldMonomial u I * a I ^ p := by
    unfold subfieldMonomial
    push_cast
    rfl
  calc ‖a I‖ ^ p = ‖(⟨a I, ha I⟩ : K')‖ ^ p := rfl
    _ ≤ _ := h1
    _ = ‖((∑ I', (∏ i, u i ^ (I' i : ℕ)) * (⟨a I', ha I'⟩ : K') ^ p : K') : E)‖ := rfl
    _ = _ := by rw [h2]

end

end Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
