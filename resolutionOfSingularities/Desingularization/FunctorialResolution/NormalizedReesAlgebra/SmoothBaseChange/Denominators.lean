import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IntegralityUnderBaseChange
import Desingularization.FunctorialResolution.NormalizationBaseChange.NormalizationUnderSmoothBaseChange
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.TensorLocalization
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.Denominators
universe u

open TensorProduct

section

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.algebraPolynomialMap (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (r : ℕ) :
    Algebra (MvPolynomial (Fin r) A) (MvPolynomial (Fin r) B) := (MvPolynomial.map (algebraMap A B)).toAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.algebraPolynomialMap

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.algebraMap_polynomial_eq_map (p : MvPolynomial (Fin r) A) :
    algebraMap (MvPolynomial (Fin r) A) (MvPolynomial (Fin r) B) p = MvPolynomial.map (algebraMap A B) p := rfl

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.smooth_polynomial_map [Algebra.Smooth A B] : Algebra.Smooth (MvPolynomial (Fin r) A) (MvPolynomial (Fin r) B) := by
  let e₀ : MvPolynomial (Fin r) A ⊗[A] B ≃+* MvPolynomial (Fin r) B :=
    (Algebra.TensorProduct.comm A (MvPolynomial (Fin r) A) B).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv A B).toRingEquiv
  have he : ∀ p, e₀ (algebraMap (MvPolynomial (Fin r) A) (MvPolynomial (Fin r) A ⊗[A] B) p) =
      algebraMap (MvPolynomial (Fin r) A) (MvPolynomial (Fin r) B) p := by
    intro p
    simp [e₀, Algebra.TensorProduct.algebraMap_apply, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.algebraMap_polynomial_eq_map]
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofRingEquiv (f := e₀) he)

variable (φK : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)
  (hφ : φK.comp (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) =
      (algebraMap (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)).comp (MvPolynomial.map (algebraMap A B)))
include hφ

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionHom_algebraMap (p : MvPolynomial (Fin r) A) :
    φK (algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) p) = algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) (MvPolynomial.map (algebraMap A B) p) :=
  congrArg (fun f => f p) hφ

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionHom_variable (D : Fin r) : φK (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionHom_algebraMap φK hφ, MvPolynomial.map_X]; rfl

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionPolynomialAlgHom : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →ₐ[MvPolynomial (Fin r) A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r :=
  { φK with
    commutes' := fun p => by
      show φK _ = _
      rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionHom_algebraMap φK hφ, IsScalarTower.algebraMap_apply (MvPolynomial (Fin r) A) (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)]
      rfl }

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionAlgHom : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r :=
  { φK with
    commutes' := fun a => by
      show φK _ = _
      rw [IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionHom_algebraMap φK hφ,
        IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)]
      simp [MvPolynomial.algebraMap_apply] }

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionAlgHom_apply (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionAlgHom φK hφ x = φK x := rfl

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom : B ⊗[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →ₐ[B] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r :=
  Algebra.TensorProduct.lift (Algebra.ofId B _) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionAlgHom φK hφ) (fun _ _ => Commute.all _ _)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom_tmul (b : B) (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom φK hφ (b ⊗ₜ x) = algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) b * φK x := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom, Algebra.TensorProduct.lift_tmul]; rfl

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom φK hφ) := by
  have key : ∀ t : B ⊗[A] MvPolynomial (Fin r) A, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom φK hφ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorLocalizationMap t) =
      algebraMap (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) (MvPolynomial.algebraTensorAlgEquiv A B t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul b p =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.coe_toAlgHom', _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom_tmul,
        _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionHom_algebraMap φK hφ, MvPolynomial.algebraTensorAlgEquiv_tmul, MvPolynomial.smul_eq_C_mul, map_mul,
        ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply B (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)]
  refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.injective_of_comp_tensorLocalizationMap (nonZeroDivisors (MvPolynomial (Fin r) A)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom φK hφ).toRingHom ?_
  intro s t h
  apply (MvPolynomial.algebraTensorAlgEquiv (σ := Fin r) A B).injective
  apply IsLocalization.injective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) (le_refl (nonZeroDivisors (MvPolynomial (Fin r) B)))
  rw [← key, ← key]
  exact h

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mem_range_tensorFractionHom [IsNoetherianRing A] [IsReduced A] [Algebra.Smooth A B] {y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r}
    (hy : IsIntegral (MvPolynomial (Fin r) B) y) : y ∈ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom φK hφ).range := by
  haveI := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.smooth_polynomial_map (A := A) (B := B) (r := r)
  obtain ⟨δ, hδ, e, he⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.exists_nonZeroDivisor_mul_mem_of_isIntegral (A := MvPolynomial (Fin r) A) (K := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
    (B := MvPolynomial (Fin r) B) (KB := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) _root_.Desingularization.FunctorialResolution.NormalizationBaseChange.normalization_smooth_base_change (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionPolynomialAlgHom φK hφ) hy
  have hu : IsUnit (algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) δ) := IsLocalization.map_units (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) ⟨δ, hδ⟩
  have hrangeP : ∀ q : MvPolynomial (Fin r) B, algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) q ∈ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom φK hφ).range := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C b =>
      refine ⟨b ⊗ₜ 1, ?_⟩
      show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom φK hφ _ = _
      rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom_tmul, map_one, mul_one, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply B (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)]
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p D hp =>
      rw [map_mul]
      refine mul_mem hp ⟨1 ⊗ₜ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D, ?_⟩
      show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom φK hφ _ = _
      rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom_tmul, map_one, one_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionHom_variable φK hφ]
      rfl
  have hy' : y = φK (↑hu.unit⁻¹) * algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) e := by
    rw [← he, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.algebraMap_polynomial_eq_map, ← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionHom_algebraMap φK hφ, ← mul_assoc, ← map_mul, IsUnit.val_inv_mul, map_one, one_mul]
  rw [hy']
  refine mul_mem ⟨1 ⊗ₜ ↑hu.unit⁻¹, ?_⟩ (hrangeP e)
  show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom φK hφ _ = _
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom_tmul, map_one, one_mul]

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.Denominators
