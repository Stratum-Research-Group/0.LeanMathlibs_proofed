import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.FinitelyGeneratedSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

namespace TaylorCoeffSpan
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem coeff_subst_mem_span_coeff_of_degree_le (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) {R : Subalgebra vk.integer K} {σ σ' : Type} [Finite σ]
    (cc : σ → MvPowerSeries σ' K) (hcc : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HasCoeffsInWithoutConstant (R : Set K) cc) (F : MvPowerSeries σ K) (n : ℕ)
    (d : σ' →₀ ℕ) (hd : d.degree ≤ n) :
    coeff d (subst cc F) ∈ span R {x | ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e F} := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TruncatedSubstitution.coeff_subst_eq_coeff_subst_trunc cc (fun i => (hcc i).2) n F d hd]
  have hlow : HasCoeffsIn (span R {x | ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e F})
      (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TruncatedSubstitution.truncTotalDegree n F) := by
    intro e
    rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TruncatedSubstitution.coeff_trunc]
    split_ifs with h
    · exact Submodule.subset_span ⟨e, h, rfl⟩
    · exact Submodule.zero_mem _
  exact hSA.coefIn_subst hcc hlow d

theorem isCenterOnModel_unique_isPoint_pullback_subset (L : AlgebraicLemmas vk) {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {s J : IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J)
    {w : GlobalPrincipalization.SeminormPoint vk K} (hw : w ∈ F.tube F.X) {R : Subalgebra vk.integer K} (hR : IsCenterOnModel F s w R) :
    (∀ R', IsCenterOnModel F s w R' → R' = R) ∧ IsPoint R ∧ pullback F.X F.π R ⊆ R ∧ pullback F.X J R ⊆ R := by
  have hW : F.IsAdmissibleBlowup (normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  obtain ⟨R1, -, hu⟩ := L.model.centre hW hw
  have huniq : ∀ R', IsCenterOnModel F s w R' → R' = R := fun R' h => (hu R' h).trans (hu R hR).symm
  have hdom : Dominates R R := ⟨le_rfl, subset_rfl⟩
  obtain ⟨hpt, -, hπ, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.NormalizedBlowupCharts.isPoint_and_pullback_boundary_of_dominates L.base L.normalizedBlowup_properties F hs hs hR.1 hR.1 hdom
  refine ⟨huniq, hpt, hπ, ?_⟩
  obtain ⟨R0, h0, d0⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.NormalizedBlowupCharts.exists_dominates_of_mem_normalizedBlowup hR.1
  rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.NormalizedBlowupCharts.pullback_eq_span_of_dominates L.base F.var h0 (L.base.pt hpt).1 d0 J]
  have hsub : J R0 ⊆ R0 := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties.apply_subset (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties.isOpenSubspace_self_of_isSeparatedVariety F.var) hJ.1 h0
  exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TruncatedSubstitution.span_subset_of_subset fun x hx => d0.1 (hsub hx)

def taylorCoeffsOfDegreeLE (τ : K → MvPowerSeries σ K) (I : Set K) (n : ℕ) : Set K :=
  {x | ∃ f ∈ I, ∃ d : σ →₀ ℕ, d.degree ≤ n ∧ x = coeff d (τ f)}

theorem taylorCoeffsOfDegreeLE_mono (τ : K → MvPowerSeries σ K) (I : Set K) : ∀ n m, n ≤ m → taylorCoeffsOfDegreeLE τ I n ⊆ taylorCoeffsOfDegreeLE τ I m := by
  rintro n m h x ⟨f, hf, d, hd, rfl⟩
  exact ⟨f, hf, d, hd.trans h, rfl⟩

theorem zero_mem_taylorCoeffsOfDegreeLE {R : Subalgebra vk.integer K} (τ : K →ₐ[k] MvPowerSeries σ K) (S : Set K) (n : ℕ) :
    (0 : K) ∈ taylorCoeffsOfDegreeLE (⇑τ) (span R S) n :=
  ⟨0, Submodule.zero_mem _, 0, by simp, by simp⟩

theorem taylorCoeffsOfDegreeLE_subset {R : Subalgebra vk.integer K} (τ : K → MvPowerSeries σ K) (hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f))
    {I : Set K} (hI : I ⊆ R) (n : ℕ) : taylorCoeffsOfDegreeLE τ I n ⊆ R := by
  rintro x ⟨f, hf, d, -, rfl⟩
  exact hk f (hI hf) d

end TaylorCoeffSpan
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
