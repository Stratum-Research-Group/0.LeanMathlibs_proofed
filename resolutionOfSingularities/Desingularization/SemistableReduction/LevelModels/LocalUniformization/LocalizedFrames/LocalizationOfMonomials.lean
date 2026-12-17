import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.MonomialWeightIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def LocalRingIsLocalizationOfMonomials : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ), IsCubeInOneVariable A B i μ N →
  ∀ s, A.F.IsAdmissibleIdeal A.variety s → ∀ u ∈ B.F.tube B.variety, ∀ w, IsRestriction i u w → HasLogCoordinatesAtCenter A.F s w → ∀ y' R',
  IsCenterOnModel B.F (pullbackIdeal i A.variety s) u y' → IsPointOfLogBlowup B.boundaryIdeal y' R' →
  ∃ M : Set B.K, (∀ m ∈ M, m ∈ monomials B.boundaryIdeal R' ∧ ∃ g, ∃ n : ℤ, m = i g * μ ^ n) ∧
    CommutativeAlgebra.IsLocalizationOf (Algebra.adjoin vk.integer ((Set.range i ∩ (R' : Set B.K)) ∪ M)) R' ∧ CommutativeAlgebra.IsLocalSubalgebra R'

variable {vk}

theorem pullback_subset (L : AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) (R' : Subalgebra vk.integer K) :
    pullback F.X F.π R' ⊆ R' := by
  have hX : IsOpenSubspace F.X F.X := by
    refine ⟨subset_rfl, fun R hR => ?_⟩
    obtain ⟨s, -, -, hs, hXs⟩ := F.var.1
    rw [hXs] at hR
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
    refine ⟨A, hs A hA, hRA, ?_⟩
    rw [hXs]
    exact Set.subset_biUnion_of_mem hA
  intro f hf
  change f ∈ Submodule.span R' _ at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨R, hR, hdom, hxR⟩ := hx
    exact hdom.1 ((L.idls.at_pt hX F.idl hR).1 hxR)
  | zero => exact R'.zero_mem
  | add x y _ _ hx hy => exact R'.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def]
    exact R'.mul_mem a.2 hx

theorem wallWeightIdealIsMonomial_of_localized (L : AlgebraicLemmas vk) (hL : LocalRingIsLocalizationOfMonomials vk) : WallWeightIdealIsMonomial vk := by
  intro A B i μ N hc s hs u hu w hw hg y' R' hy' hLogBlowupPoint l
  obtain ⟨M, hM, hD, hloc⟩ := hL A B i μ N hc s hs u hu w hw hg y' R' hy' hLogBlowupPoint
  have hμ : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  exact isMonomialIdeal_weightIdeal hμ (pullback_subset L B.F R') (L.base.nonU_add hloc) hM hD l

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
