import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LogCoordinateJacobian

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coeff_single_one_mul {σ : Type} (v : σ) (F G : MvPowerSeries σ K) :
    coeff (Finsupp.single v 1) (F * G) =
      constantCoeff F * coeff (Finsupp.single v 1) G + coeff (Finsupp.single v 1) F * constantCoeff G := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rw [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_zero, Finset.sum_map,
    Finset.sum_singleton]
  simp [coeff_zero_eq_constantCoeff_apply]

noncomputable def linearCoeffDerivation {R : Type*} [CommRing R] [Algebra R K] {σ : Type} (τ : K →ₐ[R] MvPowerSeries σ K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (v : σ) : Derivation R K K :=
  Derivation.mk' (((coeff (Finsupp.single v 1)).restrictScalars R).comp τ.toLinearMap) (by
    intro a b
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
      AlgHom.toLinearMap_apply, map_mul, coeff_single_one_mul, h0, smul_eq_mul]
    ring)

theorem linearCoeffDerivation_apply {R : Type*} [CommRing R] [Algebra R K] {σ : Type} (τ : K →ₐ[R] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f) (v : σ) (f : K) :
    linearCoeffDerivation τ h0 v f = coeff (Finsupp.single v 1) (τ f) := rfl

theorem coeff_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (d : σ₁ ⊕ σ₂ →₀ ℕ) : coeff d (compExpansion τ₁ τ₂ f) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) :=
  rfl

theorem sumFinsuppEquivProdFinsupp_single_inl {σ₁ σ₂ : Type} (v : σ₁) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inl v : σ₁ ⊕ σ₂) 1) = (Finsupp.single v 1, 0) := by
  classical
  ext x <;> simp [Finsupp.single_apply]

theorem sumFinsuppEquivProdFinsupp_single_inr {σ₁ σ₂ : Type} (v : σ₂) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inr v : σ₁ ⊕ σ₂) 1) = (0, Finsupp.single v 1) := by
  classical
  ext x <;> simp [Finsupp.single_apply]

theorem sumFinsuppEquivProdFinsupp_zero {σ₁ σ₂ : Type} :
    Finsupp.sumFinsuppEquivProdFinsupp (0 : σ₁ ⊕ σ₂ →₀ ℕ) = (0, 0) := by
  ext x <;> simp

theorem coeff_zero_wordExpansion_singleton (p : LocalPresentation k K) (f : K) : coeff 0 ((wordExpansion [p]).τ f) = f := by
  show coeff 0 (compExpansion p.τ (fun f => C f) f) = f
  rw [coeff_compExpansion, sumFinsuppEquivProdFinsupp_zero]
  simp [coeff_zero_eq_constantCoeff_apply, p.id0]

theorem coeff_single_inl_wordExpansion_pair (tor p : LocalPresentation k K) (v : Fin tor.N) (f : K) :
    coeff (Finsupp.single (Sum.inl v : Fin tor.N ⊕ (Fin p.N ⊕ Empty)) 1) ((wordExpansion [tor, p]).τ f) =
      linearCoeffDerivation tor.τ tor.id0 v f := by
  change coeff (Finsupp.single (Sum.inl v : Fin tor.N ⊕ (wordExpansion [p]).σ) 1) (compExpansion tor.τ (wordExpansion [p]).τ f) = _
  rw [coeff_compExpansion, sumFinsuppEquivProdFinsupp_single_inl, coeff_zero_wordExpansion_singleton, linearCoeffDerivation_apply]

theorem coeff_single_inr_wordExpansion_pair (tor p : LocalPresentation k K) (v : Fin p.N) (f : K) :
    coeff (Finsupp.single (Sum.inr (Sum.inl v) : Fin tor.N ⊕ (Fin p.N ⊕ Empty)) 1) ((wordExpansion [tor, p]).τ f) =
      linearCoeffDerivation p.τ p.id0 v f := by
  show coeff _ (compExpansion tor.τ (compExpansion p.τ (fun f => C f)) f) = _
  rw [coeff_compExpansion, sumFinsuppEquivProdFinsupp_single_inr, coeff_zero_eq_constantCoeff_apply, tor.id0, coeff_compExpansion, sumFinsuppEquivProdFinsupp_single_inl]
  simp [linearCoeffDerivation_apply]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LogCoordinateJacobian
