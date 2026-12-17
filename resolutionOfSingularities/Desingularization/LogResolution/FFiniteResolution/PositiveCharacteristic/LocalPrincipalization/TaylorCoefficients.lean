import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.SpanNormBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

namespace TaylorCoeffSpans
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem coeff_subst_mem_spanIn_coeff_degree_le (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) {R : Subalgebra k K} {σ σ' : Type} [Finite σ]
    (cc : σ → MvPowerSeries σ' K) (hcc : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HasZeroConstantCoeffIn (R : Set K) cc) (F : MvPowerSeries σ K) (n : ℕ)
    (d : σ' →₀ ℕ) (hd : d.degree ≤ n) :
    coeff d (subst cc F) ∈ spanIn R {x | ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e F} := by
  rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.coeff_subst_eq_coeff_subst_trunc cc (fun i => (hcc i).2) n F d hd]
  have hlow : HasCoeffsIn (spanIn R {x | ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e F})
      (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.truncTotalDegree n F) := by
    intro e
    rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.coeff_trunc]
    split_ifs with h
    · exact Submodule.subset_span ⟨e, h, rfl⟩
    · exact Submodule.zero_mem _
  exact hSA.coefIn_subst hcc hlow d

theorem isCenterOnModel_unique_isPoint_pullback_subset (L : CommutativeAlgebraHypotheses k) {j : ℕ} (F : TorusVarietyWithBoundary k K j) {s J : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J)
    {w : GlobalPresentations.SeminormPoint k K} (hw : w ∈ F.tube F.X) {R : Subalgebra k K} (hR : IsCenterOnBlowup F s w R) :
    (∀ R', IsCenterOnBlowup F s w R' → R' = R) ∧ IsPoint R ∧ pullback F.X F.π R ⊆ R ∧ pullback F.X J R ⊆ R := by
  have hW : F.IsNormalizedBlowup (normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  obtain ⟨R1, -, hu⟩ := L.model.centre hW hw
  have huniq : ∀ R', IsCenterOnBlowup F s w R' → R' = R := fun R' h => (hu R' h).trans (hu R hR).symm
  have hdom : Dominates R R := ⟨le_rfl, subset_rfl⟩
  obtain ⟨hpt, -, hπ, -⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.NormalizedBlowupCharts.isPoint_and_pullback_boundaryIdeal_of_dominates L.base L.normalizedBlowup F hs hs hR.1 hR.1 hdom
  refine ⟨huniq, hpt, hπ, ?_⟩
  obtain ⟨R0, h0, d0⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.NormalizedBlowupCharts.exists_dominates_of_mem_normalizedBlowup hR.1
  rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.NormalizedBlowupCharts.pullback_eq_spanIn_of_dominates L.base F.var h0 (L.base.pt hpt).1 d0 J]
  have hsub : J R0 ⊆ R0 := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties.apply_subset_of_mem (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties.isOpenIn_self F.var) hJ.1 h0
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.spanIn_subset fun x hx => d0.1 (hsub hx)

def taylorCoeffsUpToDegree (τ : K → MvPowerSeries σ K) (I : Set K) (n : ℕ) : Set K :=
  {x | ∃ f ∈ I, ∃ d : σ →₀ ℕ, d.degree ≤ n ∧ x = coeff d (τ f)}

theorem taylorCoeffsUpToDegree_mono (τ : K → MvPowerSeries σ K) (I : Set K) : ∀ n m, n ≤ m → taylorCoeffsUpToDegree τ I n ⊆ taylorCoeffsUpToDegree τ I m := by
  rintro n m h x ⟨f, hf, d, hd, rfl⟩
  exact ⟨f, hf, d, hd.trans h, rfl⟩

theorem zero_mem_taylorCoeffsUpToDegree {R : Subalgebra k K} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (S : Set K) (n : ℕ) :
    (0 : K) ∈ taylorCoeffsUpToDegree (⇑τ) (spanIn R S) n :=
  ⟨0, Submodule.zero_mem _, 0, by simp, by simp⟩

theorem taylorCoeffsUpToDegree_subset {R : Subalgebra k K} (τ : K → MvPowerSeries σ K) (hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f))
    {I : Set K} (hI : I ⊆ R) (n : ℕ) : taylorCoeffsUpToDegree τ I n ⊆ R := by
  rintro x ⟨f, hf, d, -, rfl⟩
  exact hk f (hI hf) d

end TaylorCoeffSpans
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
