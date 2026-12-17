import Desingularization.SemistableReduction.SeriesFamilies.BlowupDomination
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.StableWallQuotientIdeal
namespace Desingularization.SemistableReduction.BallFamilies.WallQuotient
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open scoped Pointwise
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallQuotient.exists_mem_space_dominated_of_mem_blowup {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N)
    {Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K} {R' : Subalgebra k B.K} (hR' : R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space Ξ) :
    ∃ R ∈ A.space, Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ μ ∈ R' ∧ (∀ p ∈ powIdeal A.F.π N R, i p / μ ∈ R') ∧
      ∃ C, R' ∈ Desingularization.LogRegularModels.spec C := by
  obtain ⟨R1, hR1, j, _, _, C, _, hR'C, hd⟩ := hR'
  have h1 : R1 ∈ B.F.X := hR1
  rw [hc.X_eq] at h1
  obtain ⟨R, hR, hd1, hs⟩ := h1
  refine ⟨R, hR, dominates_trans hd hd1, hd.1 (mem_of_mem_spec_normalize_adjoin hs (Or.inl (Or.inr ⟨(), rfl⟩))),
    fun p hp => hd.1 (mem_of_mem_spec_normalize_adjoin hs (Or.inr (Set.mem_iUnion.mpr ⟨(), p, hp, rfl⟩))),
    C, hR'C⟩

end Desingularization.SemistableReduction.BallFamilies.WallQuotient
