import Desingularization.SemistableReduction.LocalDominatingModels.HomogeneousMonomialLocalization
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.FamilyResults
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes.TorusWeightIsMonomial
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TorusWeightIsMonomial.IsLocalizationOfHomogeneousMonomials : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N →
  ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ u ∈ B.F.tube B.space, ∀ w, IsRestriction i u w → IsLogRegularAtCenterOnBlowup A.F s w → ∀ y' R',
  IsCenterOnNormalizedBlowup B.F (pullAlong i A.space s) u y' → IsLogBlowupPoint B.uniformizerIdeal y' R' →
  ∃ M : Set B.K, (∀ m ∈ M, m ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal R' ∧ ∃ g, ∃ n : ℤ, m = i g * μ ^ n) ∧
    BirationalAlgebra.IsLocalizationOf (Algebra.adjoin k ((Set.range i ∩ (R' : Set B.K)) ∪ M)) R' ∧ BirationalAlgebra.IsLocalSubalgebra R'

variable {k}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TorusWeightIsMonomial.pullback_boundaryIdeal_subset (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (R' : Subalgebra k K) :
    Desingularization.LogRegularModels.pullback F.X F.π R' ⊆ R' := by
  have hX : Desingularization.LogRegularModels.IsOpenSubspace F.X F.X := by
    refine ⟨subset_rfl, fun R hR => ?_⟩
    obtain ⟨s, -, -, hs, hXs⟩ := F.var.1
    rw [hXs] at hR
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
    refine ⟨A, hs A hA, hRA, ?_⟩
    rw [hXs]; exact Set.subset_biUnion_of_mem hA
  intro f hf
  change f ∈ Submodule.span R' _ at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨R, hR, hdom, hxR⟩ := hx
    exact hdom.1 ((L.idls.at_pt hX F.idl hR).1 hxR)
  | zero => exact R'.zero_mem
  | add x y _ _ hx hy => exact R'.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R'.mul_mem a.2 hx

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TorusWeightIsMonomial.torusWeightIsMonomial_of_isLocalizationOfHomogeneousMonomials (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TorusWeightIsMonomial.IsLocalizationOfHomogeneousMonomials k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TorusWeightIsMonomial k := by
  intro A B i μ N hc s hs u hu w hw hg y' R' hy' hLogBlowupPoint l
  obtain ⟨M, hM, hD, hloc⟩ := hL A B i μ N hc s hs u hu w hw hg y' R' hy' hLogBlowupPoint
  have hμ : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  exact isMonomialIdeal_weightIdeal hμ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TorusWeightIsMonomial.pullback_boundaryIdeal_subset L B.F R') (L.base.nonU_add hloc) hM hD l

end Desingularization.SemistableReduction.Cubes.TorusWeightIsMonomial
