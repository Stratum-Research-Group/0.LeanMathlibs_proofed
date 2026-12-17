import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PushedPoint
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PushedValuationIsInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

lemma coeff_compExpansion (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries σ' K) (f : K) (a : σ →₀ ℕ) (b : σ' →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) (compExpansion τ₁ τ₂ f) = coeff a (τ₁ (coeff b (τ₂ f))) := by
  simp [compExpansion, coeff_apply]

lemma sumFinsuppEquivProdFinsupp_symm_eq_zero_iff (a : σ →₀ ℕ) (b : σ' →₀ ℕ) : Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b) = 0 ↔ a = 0 ∧ b = 0 := by
  have h : (0 : σ ⊕ σ' →₀ ℕ) = Finsupp.sumFinsuppEquivProdFinsupp.symm (0, 0) := by
    ext (j | j) <;> simp
  rw [h, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

lemma sumFinsuppEquivProdFinsupp_symm_eq_single_inl_iff (a : σ →₀ ℕ) (b : σ' →₀ ℕ) (i : σ) :
    Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b) = Finsupp.single (Sum.inl i) 1 ↔ a = Finsupp.single i 1 ∧ b = 0 := by
  have h : (Finsupp.single (Sum.inl i) 1 : σ ⊕ σ' →₀ ℕ) =
      Finsupp.sumFinsuppEquivProdFinsupp.symm (Finsupp.single i 1, 0) := by
    ext (j | j) <;> simp [Finsupp.single_apply]
  rw [h, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

lemma sumFinsuppEquivProdFinsupp_symm_eq_single_inr_iff (a : σ →₀ ℕ) (b : σ' →₀ ℕ) (i : σ') :
    Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b) = Finsupp.single (Sum.inr i) 1 ↔ a = 0 ∧ b = Finsupp.single i 1 := by
  have h : (Finsupp.single (Sum.inr i) 1 : σ ⊕ σ' →₀ ℕ) =
      Finsupp.sumFinsuppEquivProdFinsupp.symm (0, Finsupp.single i 1) := by
    ext (j | j) <;> simp [Finsupp.single_apply]
  rw [h, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

lemma constantCoeff_subst_of_constantCoeff_eq_zero {τ' : Type} {c : σ → MvPowerSeries τ' K} (ha : HasSubst c) (hc : ∀ i, constantCoeff (c i) = 0)
    (F : MvPowerSeries σ K) : constantCoeff (subst c F) = constantCoeff F := by
  have e : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  rw [e, subst_add ha, subst_C, map_add, constantCoeff_subst_eq_zero ha hc (by simp)]
  simp

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PushedValuationIsInvariant
