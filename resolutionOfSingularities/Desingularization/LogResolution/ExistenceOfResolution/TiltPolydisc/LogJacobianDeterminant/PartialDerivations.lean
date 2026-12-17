import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryValuationConditions
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.LogPartialDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivative
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.PartialDerivations
section
open KaehlerDifferential
universe u

variable {n : ℕ} {S' : Type u} [CommRing S']

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.partialDerivation (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (l : Fin n) : Derivation ℤ S' S' :=
  Derivation.mk' (AddMonoidHom.mk' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_add C' l)).toIntLinearMap
    (fun a b => by
      change _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' l (a * b) = a * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' l b + b * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' l a
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_mul C' l a b)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.partialDerivation_apply (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (l : Fin n) (s : S') : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.partialDerivation C' l s = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' l s := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.derivation_eq_zero_of_coords (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') {M : Type u} [AddCommGroup M] [Module S' M]
    (d : Derivation ℤ S' M) (ht : ∀ k, d (C'.coord k) = 0) : d = 0 := by
  have hτ : ∀ x, d (C'.τ x) = 0 := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C a =>
      rw [eq_intCast MvPolynomial.C a, map_intCast]
      have := d.map_algebraMap a
      rwa [algebraMap_int_eq, eq_intCast] at this
    | add x y hx hy => rw [map_add, d.map_add, hx, hy, add_zero]
    | mul_X x m hx =>
      rw [map_mul, d.leibniz, hx]
      have : d (C'.τ (MvPolynomial.X m)) = 0 := ht m
      rw [this, smul_zero, smul_zero, add_zero]
  let : Algebra (MvPolynomial (Fin n) ℤ) S' := C'.τ.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S' := C'.etale
  let : Module (MvPolynomial (Fin n) ℤ) M := Module.compHom M C'.τ
  have : IsScalarTower (MvPolynomial (Fin n) ℤ) S' M :=
    ⟨fun r s m => by
      change (C'.τ r * s) • m = C'.τ r • (s • m)
      rw [mul_smul]⟩
  let d' : Derivation (MvPolynomial (Fin n) ℤ) S' M :=
    Derivation.mk'
      { toFun := d
        map_add' := d.map_add
        map_smul' := fun r s => by
          change d (C'.τ r * s) = C'.τ r • d s
          rw [d.leibniz, hτ, smul_zero, add_zero] }
      (fun a b => d.leibniz a b)
  ext s
  have h1 := Derivation.liftKaehlerDifferential_comp_D d' s
  show d s = 0
  change (Derivation.liftKaehlerDifferential d') (KaehlerDifferential.D _ S' s) = d s at h1
  rw [← h1, Subsingleton.elim (KaehlerDifferential.D (MvPolynomial (Fin n) ℤ) S' s) 0, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.kaehlerD_eq_sum_partialDeriv (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (s : S') :
    KaehlerDifferential.D ℤ S' s = ∑ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' k s • KaehlerDifferential.D ℤ S' (C'.coord k) := by
  classical
  let f : S' →ₗ[ℤ] Ω[S'⁄ℤ] := (KaehlerDifferential.D ℤ S' : S' →ₗ[ℤ] Ω[S'⁄ℤ]) -
    ∑ k, ((LinearMap.toSpanSingleton S' _ (KaehlerDifferential.D ℤ S' (C'.coord k))).restrictScalars ℤ).comp
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.partialDerivation C' k : S' →ₗ[ℤ] S')
  have hf : ∀ x, f x = KaehlerDifferential.D ℤ S' x - ∑ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' k x • KaehlerDifferential.D ℤ S' (C'.coord k) := by
    intro x
    simp [f, LinearMap.sum_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.partialDerivation_apply]
  let d : Derivation ℤ S' Ω[S'⁄ℤ] := Derivation.mk' f (fun a b => by
    rw [hf, hf, hf, Derivation.leibniz]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_mul, add_smul, Finset.sum_add_distrib, smul_sub, Finset.smul_sum, mul_smul]
    abel)
  have hd : d = 0 := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.derivation_eq_zero_of_coords C' d
    intro m
    change f (C'.coord m) = 0
    rw [hf, sub_eq_zero]
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_coord, ite_smul]
  have h := congrArg (fun g : Derivation ℤ S' Ω[S'⁄ℤ] => g s) hd
  change f s = 0 at h
  rwa [hf, sub_eq_zero] at h

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.PartialDerivations
