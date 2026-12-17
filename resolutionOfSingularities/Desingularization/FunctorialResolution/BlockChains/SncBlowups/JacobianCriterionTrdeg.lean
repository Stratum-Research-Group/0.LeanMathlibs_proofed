import Desingularization.SemistableReduction.SncBlowups.JacobianCriterionTrdeg
import Desingularization.FunctorialResolution.BlockChains.Patching.NormalizedBlowupCenter
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GaussPointPrincipalizationDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSingularLocusIdeal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.exists_satisfiesJacobianCriterion_and_trdeg_eq_add (hS : SncLogCoordProperties k) (hJC : JacobianCriterionIffCut k) (hV : NormalVarietyProperties k) (hM : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.MonomialIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {ξ : Subalgebra k A.K}
    (hξX : ξ ∈ A.space) (h1 : (1 : A.K) ∈ A.F.π ξ) (hξt : ξ ≠ ⊤) :
    ∃ c : ℕ, 0 < c ∧ SatisfiesJacobianCriterion ξ (closureIdeal ξ ξ) c ∧ ∃ (K' : Type u) (_ : Field K') (_ : Algebra k K') (ρ : ξ →ₐ[k] K'),
      IsResidueMap ξ ρ ∧ Algebra.trdeg k A.K = (c : ℕ) + Algebra.trdeg k K' := by
  have hB := subalgebraSpectrumProperties k
  have hX := A.F.var
  have hξloc : IsLocalSubalgebra ξ := NormalizedClosureProperties.isLocalSubalgebra_of_mem hV hX hξX
  obtain ⟨affineChart, hA0, hξA0, -⟩ := hV.pt hX hξX
  have hess : IsEssentiallyFiniteType ξ := ⟨affineChart, hA0.1, hA0.2.1, hξA0⟩
  obtain ⟨C, hC⟩ := (hM A).2.2.2.2.2 ξ hξX h1
  have hr0 : C.r = 0 := JacobianCriterionIffCut.latticeRank_eq_zero_of_one_mem hB C hξloc h1
  have hmem := (hS.mem C hess hC).2.2.2.1
  have he : Set.range (fun i => (C.e i : A.K)) = ∅ := by
    rw [Set.range_eq_empty_iff]; rw [hr0]; infer_instance
  have hnon : Desingularization.LogRegularModels.nonUnits ξ = Desingularization.LogRegularModels.spanIn ξ (Set.range C.y) := by rw [hmem, he, Set.empty_union]
  have hcl : closureIdeal ξ ξ = Desingularization.LogRegularModels.nonUnits ξ := by
    ext f; exact ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩
  have hcut : IsCutOutByBoundary A.F.π ξ ξ 0 C.c := ⟨C, Function.Embedding.refl _, hC, hr0, by rw [hcl]; exact hmem⟩
  haveI : IsLocalRing ξ := hB.loc_iff.1 hξloc
  obtain ⟨K', _, _, ρ, hρ⟩ := JacobianCriterionIffCut.exists_isResidueMap hB (ξ := ξ)
  have hξs : ξ ∈ Desingularization.LogRegularModels.spec ξ := hB.self hξloc
  obtain ⟨ξ', hξ', hcl', -, -, htr⟩ := hS.face C hess hC ∅ Finset.univ
  have hcleq : closureIdeal ξ' ξ = closureIdeal ξ ξ := by
    rw [hcl', hcl, hnon]; simp
  have heq := ConsequencesOfCut.eq_of_closureIdeal_eq hξs hξ' hcleq
  subst heq
  have htr' : Algebra.trdeg k A.K = (C.c : ℕ) + Algebra.trdeg k K' := by
    rw [htr K' ρ hρ]; simp
  have hpos : 0 < C.c := by
    rcases Nat.eq_zero_or_pos C.c with h0 | h0
    · exfalso; apply hξt; rw [eq_top_iff]; intro x _
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA0.2.1 x
      have hA0ξ : affineChart ≤ ξ := ((hB.spec_iff.1 hξA0).2).1
      have hbU : Desingularization.LogRegularModels.IsUnitIn ξ b := by
        by_contra hn
        have hbn : b ∈ Desingularization.LogRegularModels.nonUnits ξ := ⟨hA0ξ hb, hn⟩
        rw [hnon] at hbn
        have hy : Set.range C.y = ∅ := by rw [Set.range_eq_empty_iff, h0]; infer_instance
        rw [hy] at hbn
        simp [Desingularization.LogRegularModels.spanIn] at hbn
        exact hb0 hbn
      rw [div_eq_mul_inv]; exact mul_mem (hA0ξ ha) hbU.2.2
    · exact h0
  exact ⟨C.c, hpos, (hJC A.F.π ξ ξ ρ C.c hess hξs hρ h1 (A.F.reg ξ hξX h1) htr').2 hcut, K', inferInstance,
    inferInstance, ρ, hρ, htr'⟩

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSingularLocusIdeal
