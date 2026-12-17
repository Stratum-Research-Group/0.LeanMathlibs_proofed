import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.FrobeniusSeries
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p] {K' : Subfield E} {j m : ℕ}

noncomputable def mu (u : Fin j → K') (I : Fin j → Fin p) : E := ∏ i, ((u i : K') : E) ^ (I i : ℕ)

noncomputable def mapOfFun (u : Fin j → K') (w : Fin m → E) (α : (Fin j → Fin p) × (Fin m → Fin p)) : E :=
  mu u α.1 * ∏ k, w k ^ (α.2 k : ℕ)

lemma norm_unit_le (u : Fin j → K') (hO : IsOrthogonalBasis p u) (i : Fin j) : ‖((u i : K') : E)‖ ≤ 1 :=
  (hO.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 i

lemma mu_le (u : Fin j → K') (hO : IsOrthogonalBasis p u) (I : Fin j → Fin p) : ‖(mu u I : E)‖ ≤ 1 := by
  unfold mu
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_unit_le u hO i)

lemma supNorm_le (u : Fin j → K') (hO : IsOrthogonalBasis p u) {w : Fin m → E} (hw : ∀ k, ‖w k‖ ≤ 1)
    (α : (Fin j → Fin p) × (Fin m → Fin p)) : ‖mapOfFun u w α‖ ≤ 1 := by
  unfold mapOfFun
  rw [norm_mul, norm_prod]
  refine mul_le_one₀ (mu_le u hO _) (by positivity) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun k _ => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hw k))

lemma orthogonal_decomposition (u : Fin j → K') (hO : IsOrthogonalBasis p u) (x : E) (hx : x ∈ K') :
    ∃ a : (Fin j → Fin p) → E, (∀ I, a I ∈ K') ∧ (∀ I, ‖a I‖ ^ p ≤ ‖x‖) ∧
      x = ∑ I, mu u I * a I ^ p := by
  obtain ⟨a, ha⟩ := hO.1 ⟨x, hx⟩
  refine ⟨fun I => (a I : E), fun I => (a I).2, fun I => ?_, ?_⟩
  · have := (hO.2 a I).1
    rw [← ha] at this
    exact this
  · have := congrArg (fun y : K' => (y : E)) ha
    refine this.trans ?_
    push_cast
    rfl

lemma norm_le_of_orthogonal (u : Fin j → K') (hO : IsOrthogonalBasis p u) (a : (Fin j → Fin p) → E) (ha : ∀ I, a I ∈ K')
    (I : Fin j → Fin p) : ‖a I‖ ^ p ≤ ‖∑ I, mu u I * a I ^ p‖ := by
  have h1 := (hO.2 (fun I => ⟨a I, ha I⟩) I).1
  have h2 : ((∑ I', (∏ i, u i ^ (I' i : ℕ)) * (⟨a I', ha I'⟩ : K') ^ p : K') : E) =
      ∑ I, mu u I * a I ^ p := by
    unfold mu
    push_cast
    rfl
  calc ‖a I‖ ^ p = ‖(⟨a I, ha I⟩ : K')‖ ^ p := rfl
    _ ≤ _ := h1
    _ = ‖((∑ I', (∏ i, u i ^ (I' i : ℕ)) * (⟨a I', ha I'⟩ : K') ^ p : K') : E)‖ := rfl
    _ = _ := by rw [h2]

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
