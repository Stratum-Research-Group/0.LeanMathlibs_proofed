import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SmoothPairIndependence.AgreementNearPoints
import Mathlib.RingTheory.MvPolynomial.Localization
namespace Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.JacobianClauses
universe u

section

noncomputable section

variable {B : Type u} [CommRing B]

abbrev _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.mvPolynomialAwayAlgebra {s : B} {r : ℕ} : Algebra (MvPolynomial (Fin r) B) (MvPolynomial (Fin r) (Localization.Away s)) :=
  MvPolynomial.algebraMvPolynomial

attribute [local instance] _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.mvPolynomialAwayAlgebra

instance _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.instIsLocalizationAwayMvPolynomialC (s : B) (r : ℕ) :
    IsLocalization.Away (MvPolynomial.C s : MvPolynomial (Fin r) B) (MvPolynomial (Fin r) (Localization.Away s)) := by
  have h := MvPolynomial.isLocalization (σ := Fin r) (Submonoid.powers s) (Localization.Away s)
  rw [Submonoid.map_powers] at h
  exact h

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap (s : B) (r : ℕ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField (Localization.Away s) r :=
  _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.fractionRingMap (MvPolynomial.C s : MvPolynomial (Fin r) B) (MvPolynomial (Fin r) (Localization.Away s))

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap_algebraMap_mvPolynomial (s : B) (r : ℕ) (x : MvPolynomial (Fin r) B) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap s r (algebraMap (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) x) =
      algebraMap (MvPolynomial (Fin r) (Localization.Away s)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField (Localization.Away s) r)
        (MvPolynomial.map (algebraMap B (Localization.Away s)) x) :=
  _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.fractionRingMap_algebraMap _ _ x

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.algebraMap_monomialFractionField_eq (r : ℕ) (x : B) :
    algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) x = algebraMap (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) (MvPolynomial.C x) := by
  rw [IsScalarTower.algebraMap_apply B (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r), MvPolynomial.algebraMap_eq]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap_algebraMap (s : B) (r : ℕ) (x : B) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap s r (algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) x) =
      algebraMap (Localization.Away s) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField (Localization.Away s) r) (algebraMap B (Localization.Away s) x) := by
  rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.algebraMap_monomialFractionField_eq, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap_algebraMap_mvPolynomial, MvPolynomial.map_C, ← _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.algebraMap_monomialFractionField_eq]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.exists_pow_smul_eq_zero_of_monomialFieldMap_eq_zero (s : B) (r : ℕ) (z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) (hz : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap s r z = 0) : ∃ n : ℕ, s ^ n • z = 0 := by
  have h := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.fractionRingMap_eq_zero (MvPolynomial.C s : MvPolynomial (Fin r) B) (MvPolynomial (Fin r) (Localization.Away s)) z hz
  refine h.elim fun n hn => ⟨n, ?_⟩
  rw [Algebra.smul_def, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.algebraMap_monomialFractionField_eq, ← Algebra.smul_def, MvPolynomial.C_pow]
  exact hn

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.normalizedClause_of_away (s : B) (r : ℕ) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (y : Ideal B) [y.IsPrime] (hs : s ∉ y)
    (φ₁ φ₂ : K →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)
    (h : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeNear C (y.map (algebraMap B (Localization.Away s))) ((_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap s r).comp φ₁) ((_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap s r).comp φ₂)) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeNear C y φ₁ φ₂ := by
  intro i i'
  refine _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.agreeNear_of_away_map s (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap s r) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap_algebraMap s r) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.exists_pow_smul_eq_zero_of_monomialFieldMap_eq_zero s r) hs
    (φ₁ '' (C.chartAlgebra i : Set K) ∪ φ₂ '' (C.chartAlgebra i' : Set K)) _ _ ((Set.finite_range _).image _)
    ((Set.finite_range _).image _) ?_
  rw [Set.image_union, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp]
  exact h i i'

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.jacobianClause_of_away (s : B) (r : ℕ) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (y : Ideal B) [y.IsPrime] (hs : s ∉ y)
    (φ₁ φ₂ : K →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)
    (h : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsAgreeNear C (y.map (algebraMap B (Localization.Away s))) ((_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap s r).comp φ₁) ((_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap s r).comp φ₂)) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsAgreeNear C y φ₁ φ₂ := by
  intro i l i' l'
  refine _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.agreeNear_of_away_map s (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap s r) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap_algebraMap s r) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.exists_pow_smul_eq_zero_of_monomialFieldMap_eq_zero s r) hs
    (φ₁ '' (C.secondChartAlgebra i l : Set K) ∪ φ₂ '' (C.secondChartAlgebra i' l' : Set K)) _ _ ((Set.finite_range _).image _)
    ((Set.finite_range _).image _) ?_
  rw [Set.image_union, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp]
  exact h i l i' l'

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.JacobianClauses
