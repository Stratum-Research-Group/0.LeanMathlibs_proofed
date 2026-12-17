import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.MonomialWeightIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def TorusLocalization : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ), IsCubeOneVariable A B i μ N →
  ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ u ∈ B.F.tube B.space, ∀ w, IsRestriction i u w → IsLogRegularAtCenter A.F s w → ∀ y' R',
  IsCenterOnBlowup B.F (pullbackIdeal i A.space s) u y' → IsLogBlowupPoint B.boundaryIdeal y' R' →
  ∃ M : Set B.K, (∀ m ∈ M, m ∈ monomials B.boundaryIdeal R' ∧ ∃ g, ∃ n : ℤ, m = i g * μ ^ n) ∧
    BirationalSubalgebras.IsLocalizationOf (Algebra.adjoin k ((Set.range i ∩ (R' : Set B.K)) ∪ M)) R' ∧ BirationalSubalgebras.IsLocalSubalgebra R'

variable {k}

theorem pullback_boundaryIdeal_subset (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) (R' : Subalgebra k K) :
    pullback F.X F.π R' ⊆ R' := by
  have hX : IsOpenIn F.X F.X := by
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

theorem cubeWeightIdealMonomial_of_torusLocalization (L : CommutativeAlgebraHypotheses k) (hL : TorusLocalization k) : CubeWeightIdealMonomial k := by
  intro A B i μ N hc s hs u hu w hw hg y' R' hy' hLogBlowupPoint l
  obtain ⟨M, hM, hD, hloc⟩ := hL A B i μ N hc s hs u hu w hw hg y' R' hy' hLogBlowupPoint
  have hμ : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  exact isMonomialIdeal_weightIdeal hμ (pullback_boundaryIdeal_subset L B.F R') (L.base.nonU_add hloc) hM hD l

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
