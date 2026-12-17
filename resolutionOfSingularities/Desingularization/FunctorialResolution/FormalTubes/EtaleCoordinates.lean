import Mathlib
import Desingularization.FunctorialResolution.FormalTubes.DilatationConditions
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

open KaehlerDifferential TensorProduct

theorem etale_of_differential_basis : EtaleOfDifferentialBasis.{u} := by
  intro R S _ _ _ r x hsm hb
  obtain ⟨b, hb⟩ := hb
  letI : Algebra (MvPolynomial (Fin r) R) S := (MvPolynomial.aeval x).toRingHom.toAlgebra
  haveI : IsScalarTower R (MvPolynomial (Fin r) R) S :=
    IsScalarTower.of_algebraMap_eq fun a => by
      change _ = MvPolynomial.aeval x (MvPolynomial.C a)
      simp
  let B : Module.Basis (Fin r) S (S ⊗[MvPolynomial (Fin r) R] Ω[MvPolynomial (Fin r) R⁄R]) :=
    Algebra.TensorProduct.basis S (mvPolynomialBasis R (Fin r))
  have hX : ∀ i, mvPolynomialBasis R (Fin r) i =
      D R (MvPolynomial (Fin r) R) (MvPolynomial.X i) := fun i =>
    (mvPolynomialBasis R (Fin r)).repr.injective
      (by rw [Module.Basis.repr_self, mvPolynomialBasis_repr_D_X])
  have hmap : mapBaseChange R (MvPolynomial (Fin r) R) S =
      (B.equiv b (Equiv.refl _)).toLinearMap := by
    refine B.ext fun i => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, hb i]
    simp only [B, Algebra.TensorProduct.basis_apply, mapBaseChange_tmul, one_smul, hX, map_D]
    congr 1
    change MvPolynomial.aeval x (MvPolynomial.X i) = x i
    simp
  have hbij : Function.Bijective (mapBaseChange R (MvPolynomial (Fin r) R) S) := by
    rw [hmap]
    exact (B.equiv b (Equiv.refl _)).bijective
  have hΩ : Subsingleton Ω[S⁄MvPolynomial (Fin r) R] := by
    refine ⟨fun y z => ?_⟩
    suffices h0 : ∀ w : Ω[S⁄MvPolynomial (Fin r) R], w = 0 by rw [h0 y, h0 z]
    intro w
    obtain ⟨ω, rfl⟩ := KaehlerDifferential.map_surjective R (MvPolynomial (Fin r) R) S w
    obtain ⟨t, rfl⟩ := hbij.2 ω
    exact (KaehlerDifferential.exact_mapBaseChange_map R (MvPolynomial (Fin r) R) S).apply_apply_eq_zero t
  haveI : Algebra.FormallyUnramified (MvPolynomial (Fin r) R) S :=
    ⟨hΩ⟩
  haveI : Subsingleton (Algebra.H1Cotangent (MvPolynomial (Fin r) R) S) := by
    refine ⟨fun y z => ?_⟩
    suffices h0 : ∀ w : Algebra.H1Cotangent (MvPolynomial (Fin r) R) S, w = 0 by
      rw [h0 y, h0 z]
    intro w
    have h1 : Algebra.H1Cotangent.δ R (MvPolynomial (Fin r) R) S w = 0 := by
      apply hbij.1
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange R _ S).apply_apply_eq_zero w
    obtain ⟨v, hv⟩ := ((Algebra.H1Cotangent.exact_map_δ R (MvPolynomial (Fin r) R) S) w).mp h1
    rw [← hv, Subsingleton.elim v 0, map_zero]
  haveI : Module.Free S Ω[S⁄MvPolynomial (Fin r) R] := Module.Free.of_subsingleton _ _
  haveI : Algebra.FormallySmooth (MvPolynomial (Fin r) R) S := ⟨inferInstance, inferInstance⟩
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin r) R) S :=
    Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth
  exact
    { formallyEtale := inferInstance
      finitePresentation :=
        Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R _ S }

end Desingularization.FunctorialResolution.FormalTubes
