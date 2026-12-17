import Mathlib
import Foliation.Compat.Algebra.LogCharts

namespace Foliation.Curves.GlobalStep

open KaehlerDifferential

universe u

theorem exists_kaehler_basis_of_formallyEtale (R S T : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T] {ι : Type*} (x : ι → S)
    (b : Module.Basis ι S Ω[S⁄R]) (hb : ∀ i, b i = D R S (x i)) :
    ∃ b' : Module.Basis ι T Ω[T⁄R], ∀ i, b' i = D R T (algebraMap S T (x i)) := by
  refine ⟨(Algebra.TensorProduct.basis T b).map (tensorKaehlerEquivOfFormallyEtale R S T), fun i => ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, hb i,
    ← tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearEquiv.apply_symm_apply]

theorem mvPolynomialBasis_eq_D_X (R : Type*) [CommRing R] (σ : Type*) (i : σ) :
    mvPolynomialBasis R σ i = D R (MvPolynomial σ R) (MvPolynomial.X i) := by
  apply (mvPolynomialBasis R σ).repr.injective
  rw [Module.Basis.repr_self, mvPolynomialBasis_repr_D_X]

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_kaehler_basis_of_etale_over_polynomial (P A : Subalgebra k K) (h : P ≤ A) (hE : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleInclusion P A h) {ι : Type}
    (v : ι → K) (hv : AlgebraicIndependent k v) (hP : P = Algebra.adjoin k (Set.range v)) :
    ∃ (x : ι → A) (b : Module.Basis ι A Ω[A⁄k]), (∀ i, (x i : K) = v i) ∧
      ∀ i, b i = D k A (x i) := by
  subst hP
  set P := Algebra.adjoin k (Set.range v)
  let e : MvPolynomial ι k ≃ₐ[k] P := hv.aevalEquiv

  let i1 : Algebra (MvPolynomial ι k) P := e.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) P :=
    IsScalarTower.of_algebraMap_eq (fun c => (e.commutes c).symm)
  let e' : MvPolynomial ι k ≃ₐ[MvPolynomial ι k] P :=
    { e.toRingEquiv with commutes' := fun _ => rfl }
  have : Algebra.FormallyEtale (MvPolynomial ι k) P := Algebra.FormallyEtale.of_equiv e'
  obtain ⟨b1, hb1⟩ := exists_kaehler_basis_of_formallyEtale k (MvPolynomial ι k) P (fun i => MvPolynomial.X i)
    (mvPolynomialBasis k ι) (fun i => mvPolynomialBasis_eq_D_X k ι i)

  let i2 : Algebra P A := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  have : Algebra.Etale P A := hE
  have : Algebra.FormallyEtale P A := Algebra.Etale.formallyEtale
  obtain ⟨b2, hb2⟩ := exists_kaehler_basis_of_formallyEtale k P A (fun i => algebraMap (MvPolynomial ι k) P (MvPolynomial.X i)) b1 hb1
  refine ⟨fun i => algebraMap P A (algebraMap (MvPolynomial ι k) P (MvPolynomial.X i)), b2, fun i => ?_, hb2⟩
  change ((e (MvPolynomial.X i) : P) : K) = v i
  simp [e, AlgebraicIndependent.aevalEquiv]

end
end Foliation.Curves.GlobalStep
