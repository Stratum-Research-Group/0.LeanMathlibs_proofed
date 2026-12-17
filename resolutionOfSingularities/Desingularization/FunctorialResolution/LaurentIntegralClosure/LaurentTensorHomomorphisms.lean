import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentIntegralClosure.InjectiveTensorMaps
namespace Desingularization.FunctorialResolution.LaurentIntegralClosure.LaurentTensorHomomorphisms
universe u

section

open TensorProduct

noncomputable section

variable {A : Type u} [CommRing A] {K : Type u} [Field K] [Algebra A K] [IsFractionRing A K]
  {K' : Type u} [Field K'] (φ : K →+* K') {A'' : Type u} [CommRing A''] [Algebra A A'']
  (j : A'' →+* K') (hj : ∀ a : A, φ (algebraMap A K a) = j (algebraMap A A'' a))

abbrev _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.algebraTargetField : Algebra A K' := (j.comp (algebraMap A A'')).toAlgebra

def _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom : K ⊗[A] A'' →+* K' :=
  letI := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.algebraTargetField (A := A) j
  (Algebra.TensorProduct.lift
    ({ toRingHom := φ, commutes' := fun a => hj a } : K →ₐ[A] K')
    ({ toRingHom := j, commutes' := fun _ => rfl } : A'' →ₐ[A] K') (fun _ _ => Commute.all _ _)).toRingHom

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom_tmul (x : K) (y : A'') : _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj (x ⊗ₜ y) = φ x * j y := by
  letI := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.algebraTargetField (A := A) j
  exact Algebra.TensorProduct.lift_tmul _ _ _ x y

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom_injective (hji : Function.Injective j) : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj) := by
  have key : ∀ w, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj w = _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.scalarTensorMap φ j hj w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom_tmul, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.scalarTensorMap_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  intro x y hxy
  exact _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.scalarTensorMap_injective φ j hj hji ((key x).symm.trans (hxy.trans (key y)))

variable (r : ℕ)

abbrev _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.algebraTargetLaurent : Algebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) := ((AddMonoidAlgebra.singleZeroRingHom.comp j).comp (algebraMap A A'')).toAlgebra

def _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r ⊗[A] A'' →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r :=
  letI := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.algebraTargetLaurent (A := A) j r
  (Algebra.TensorProduct.lift
    ({ toRingHom := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ
       commutes' := fun a => by
        show AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (AddMonoidAlgebra.single 0 (algebraMap A K a)) =
          AddMonoidAlgebra.single 0 (j (algebraMap A A'' a))
        rw [AddMonoidAlgebra.mapRingHom_single, hj] } : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →ₐ[A] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)
    ({ toRingHom := AddMonoidAlgebra.singleZeroRingHom.comp j, commutes' := fun _ => rfl } : A'' →ₐ[A] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)
    (fun _ _ => Commute.all _ _)).toRingHom

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom_tmul (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (y : A'') :
    _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom φ j hj r (f ⊗ₜ y) = AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ f * AddMonoidAlgebra.single 0 (j y) := by
  letI := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.algebraTargetLaurent (A := A) j r
  exact Algebra.TensorProduct.lift_tmul _ _ _ f y

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom_injective (hji : Function.Injective j) : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom φ j hj r) := by
  have key : ∀ w, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom φ j hj r w = _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorMap φ j r hj w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom_tmul, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorMap_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  intro x y hxy
  exact _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorMap_injective φ j r hj hji ((key x).symm.trans (hxy.trans (key y)))

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.single_mem_range_laurentTensorHom (n : Fin r → ℤ) (e : K ⊗[A] A'') :
    AddMonoidAlgebra.single n (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj e) ∈ (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom φ j hj r).range := by
  induction e using TensorProduct.induction_on with
  | zero => rw [map_zero, AddMonoidAlgebra.single_zero]; exact zero_mem _
  | tmul x y =>
    refine ⟨AddMonoidAlgebra.single n x ⊗ₜ y, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom_tmul, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom_tmul, AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.single_mul_single, add_zero]
  | add x y hx hy => rw [map_add, AddMonoidAlgebra.single_add]; exact add_mem hx hy

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mem_range_laurentTensorHom (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) (hz : ∀ n, z.coeff n ∈ (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj).range) :
    z ∈ (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom φ j hj r).range := by
  classical
  have hz' : z = ∑ n ∈ z.coeff.support, AddMonoidAlgebra.single n (z.coeff n) := by
    refine AddMonoidAlgebra.coeff_injective ?_
    rw [AddMonoidAlgebra.coeff_sum]
    simp only [AddMonoidAlgebra.coeff_single]
    exact (Finsupp.sum_single z.coeff).symm
  rw [hz']
  refine sum_mem fun n _ => ?_
  obtain ⟨e, he⟩ := hz n
  rw [← he]
  exact _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.single_mem_range_laurentTensorHom φ j hj r n e

end

end

end Desingularization.FunctorialResolution.LaurentIntegralClosure.LaurentTensorHomomorphisms
