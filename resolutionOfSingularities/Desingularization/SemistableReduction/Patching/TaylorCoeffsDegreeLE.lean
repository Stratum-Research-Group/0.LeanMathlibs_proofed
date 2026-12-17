import Desingularization.SemistableReduction.Patching.SpanIn
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

namespace TaylorCoeffSpan
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem coeff_subst_mem_spanIn (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) {R : Subalgebra k K} {σ σ' : Type} [Finite σ]
    (cc : σ → MvPowerSeries σ' K) (hcc : Desingularization.SemistableReduction.BallFamilies.HasZeroConstantCoeffIn (R : Set K) cc) (F : MvPowerSeries σ K) (n : ℕ)
    (d : σ' →₀ ℕ) (hd : d.degree ≤ n) :
    coeff d (subst cc F) ∈ Desingularization.LogRegularModels.spanIn R {x | ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e F} := by
  rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogOrder.coeff_subst_eq_coeff_subst_truncLe cc (fun i => (hcc i).2) n F d hd]
  have hlow : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {x | ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e F}) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogOrder.truncLe n F) := by
    intro e
    rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogOrder.coeff_truncLe]
    split_ifs with h
    · exact Submodule.subset_span ⟨e, h, rfl⟩
    · exact Submodule.zero_mem _
  exact hSA.coefIn_subst hcc hlow d

theorem isModelCenter_unique_isPoint_pullback_subset (L : LocalAlgebraInputs k) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {s J : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J)
    {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w ∈ F.tube F.X) {R : Subalgebra k K} (hR : IsCenterOnNormalizedBlowup F s w R) :
    (∀ R', IsCenterOnNormalizedBlowup F s w R' → R' = R) ∧ IsPoint R ∧ Desingularization.LogRegularModels.pullback F.X F.π R ⊆ R ∧ Desingularization.LogRegularModels.pullback F.X J R ⊆ R := by
  have hW : F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  obtain ⟨R1, -, hu⟩ := L.model.centre hW hw
  have huniq : ∀ R', IsCenterOnNormalizedBlowup F s w R' → R' = R := fun R' h => (hu R' h).trans (hu R hR).symm
  have hdom : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, subset_rfl⟩
  obtain ⟨hpt, -, hπ, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.isPoint_and_pull_boundary_of_dominates L.base L.normalizedBlowupChartDescription F hs hs hR.1 hR.1 hdom
  refine ⟨huniq, hpt, hπ, ?_⟩
  obtain ⟨R0, h0, d0⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.exists_dominated_of_mem_normalizedBlowup hR.1
  rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.pull_eq_spanIn_of_dominates L.base F.var h0 (L.base.pt hpt).1 d0 J]
  have hsub : J R0 ⊆ R0 := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties.subset_of_isIdealSheaf (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties.isOpenSubspace_self F.var) hJ.1 h0
  exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogOrder.spanIn_subset_of_subset fun x hx => d0.1 (hsub hx)

def taylorCoeffsDegreeLE (τ : K → MvPowerSeries σ K) (I : Set K) (n : ℕ) : Set K :=
  {x | ∃ f ∈ I, ∃ d : σ →₀ ℕ, d.degree ≤ n ∧ x = coeff d (τ f)}

theorem taylorCoeffsDegreeLE_mono (τ : K → MvPowerSeries σ K) (I : Set K) : ∀ n m, n ≤ m → taylorCoeffsDegreeLE τ I n ⊆ taylorCoeffsDegreeLE τ I m := by
  rintro n m h x ⟨f, hf, d, hd, rfl⟩
  exact ⟨f, hf, d, hd.trans h, rfl⟩

theorem zero_mem_taylorCoeffsDegreeLE {R : Subalgebra k K} (τ : K →ₐ[k] MvPowerSeries σ K) (S : Set K) (n : ℕ) :
    (0 : K) ∈ taylorCoeffsDegreeLE (⇑τ) (Desingularization.LogRegularModels.spanIn R S) n :=
  ⟨0, Submodule.zero_mem _, 0, by simp, by simp⟩

theorem taylorCoeffsDegreeLE_subset {R : Subalgebra k K} (τ : K → MvPowerSeries σ K) (hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f))
    {I : Set K} (hI : I ⊆ R) (n : ℕ) : taylorCoeffsDegreeLE τ I n ⊆ R := by
  rintro x ⟨f, hf, d, -, rfl⟩
  exact hk f (hI hf) d

end TaylorCoeffSpan
end Desingularization.SemistableReduction.Cubes
