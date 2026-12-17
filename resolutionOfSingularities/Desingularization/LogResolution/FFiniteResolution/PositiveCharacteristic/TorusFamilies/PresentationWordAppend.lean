import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WordExpansionUnitMultiple
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem hasUnitCoeff_compExpansion {K : Type u} [Field K] [Algebra k K] {σ β : Type} {z : Subalgebra k K}
    (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries β K) (h0 : ∀ f, constantCoeff (τ₂ f) = f) (x : K)
    (h : HasUnitCoeff z (τ₁ x)) : HasUnitCoeff z (compExpansion τ₁ τ₂ x) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm (d, 0), ?_⟩
  rw [coeff_compExpansion, Equiv.apply_symm_apply, coeff_zero_eq_constantCoeff_apply, h0]
  exact hd

theorem renameEquiv_C_mul {K : Type u} [Field K] {σ σ' : Type} (e : σ ≃ σ') (c : K) (S : MvPowerSeries σ K) :
    renameEquiv K e (MvPowerSeries.C c * S) = MvPowerSeries.C c * renameEquiv K e S := by
  rw [map_mul, MvPowerSeries.c_eq_algebraMap, AlgEquiv.commutes, ← MvPowerSeries.c_eq_algebraMap]

theorem isPresentationWordAt_append (htor : TorusPresentationProperties k) {K : Type u} [Field K] [Algebra k K] {j : ℕ} {C : TorusVarietyWithBoundary k K j}
    {c c' : PresentationChain C C.X} {mb : PresentationFamily C.X} (hM : c'.M = c.M ++ [mb]) {z : Subalgebra k K} {l : List (LocalPresentation k K)}
    (hl : c.IsPresentationWordAt z l) {p : LocalPresentation k K} (hp : p ∈ mb.presentationsAt z) : c'.IsPresentationWordAt z (l ++ [p]) := by
  obtain ⟨l', rfl, h⟩ := hl
  refine ⟨l' ++ [p], by rw [htor.congr c'.isTor c.isTor]; rfl, ?_⟩
  rw [hM]
  exact List.rel_append h (List.Forall₂.cons hp List.Forall₂.nil)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
