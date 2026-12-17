import Mathlib

open scoped TensorProduct
namespace Desingularization.SemistableReduction.LevelSubrings.EtaleReduced

universe u

theorem isReduced_of_etale_of_isDomain (D T : Type u) [CommRing D] [IsDomain D] [CommRing T] [Algebra D T]
    [Algebra.Etale D T] : IsReduced T := by
  let F := FractionRing D
  have hU : IsReduced (F ⊗[D] T) := Algebra.FormallyUnramified.isReduced_of_field F (F ⊗[D] T)
  let f := (Algebra.TensorProduct.includeRight (R := D) (A := F) (B := T))
  have hinj : Function.Injective f := by
    have : ⇑f = (LinearMap.rTensor T (Algebra.ofId D F).toLinearMap).comp
        (TensorProduct.lid D T).symm.toLinearMap := by
      ext x; simp [f]
    rw [this, LinearMap.coe_comp]
    refine Function.Injective.comp ?_ (TensorProduct.lid D T).symm.injective
    exact Module.Flat.rTensor_preserves_injective_linearMap (Algebra.ofId D F).toLinearMap
      (by exact IsFractionRing.injective D F)
  exact isReduced_of_injective f hinj

theorem map_isRadical_of_etale {P A : Type u} [CommRing P] [CommRing A] [Algebra P A] [Algebra.Etale P A]
    (pF : Ideal P) [pF.IsPrime] : (pF.map (algebraMap P A)).IsRadical := by
  rw [Ideal.isRadical_iff_quotient_reduced]
  have h1 : IsReduced ((P ⧸ pF) ⊗[P] A) := isReduced_of_etale_of_isDomain (P ⧸ pF) ((P ⧸ pF) ⊗[P] A)
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A pF).toRingEquiv.trans
    (Algebra.TensorProduct.comm P A (P ⧸ pF)).toRingEquiv
  exact isReduced_of_injective e e.injective

end Desingularization.SemistableReduction.LevelSubrings.EtaleReduced
