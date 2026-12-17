import LargeCharacteristic.Stage.Points

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic

theorem ringKrullDim_affineOpen_le {X : Scheme.{u}} (U : X.affineOpens) :
    ringKrullDim Γ(X, U) ≤ topologicalKrullDim X := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  have := U.2.isOpenImmersion_fromSpec
  exact U.2.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le

theorem finiteType_affineOpen {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (hf : LocallyOfFiniteType f) (U : X.affineOpens) :
    letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
    Algebra.FiniteType k Γ(X, U) := by
  have := hf
  have h1 := Scheme.Hom.finiteType_appLE f (isAffineOpen_top (Spec (CommRingCat.of k))) U.2 le_top
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective
  exact h1.comp h2

end LargeCharacteristic

end
