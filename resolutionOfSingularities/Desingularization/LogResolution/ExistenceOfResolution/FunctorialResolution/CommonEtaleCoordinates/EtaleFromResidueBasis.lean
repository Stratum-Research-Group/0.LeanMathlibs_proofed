import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.JacobianCriterion
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.EtaleFromResidueBasis
open TensorProduct

universe u

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.isEtaleAt_of_residue_basis [Algebra.Smooth A B] (q : Ideal B) [q.IsPrime] {n : ℕ}
    (β : Fin n → B)
    (hli : LinearIndependent (IsLocalRing.ResidueField (Localization.AtPrime q))
      (fun i => (1 : IsLocalRing.ResidueField (Localization.AtPrime q)) ⊗ₜ[Localization.AtPrime q]
        KaehlerDifferential.D A (Localization.AtPrime q) (algebraMap B _ (β i))))
    (hsp : Submodule.span (IsLocalRing.ResidueField (Localization.AtPrime q))
      (Set.range (fun i => (1 : IsLocalRing.ResidueField (Localization.AtPrime q)) ⊗ₜ[Localization.AtPrime q]
        KaehlerDifferential.D A (Localization.AtPrime q) (algebraMap B _ (β i)))) = ⊤) :
    letI := (MvPolynomial.aeval (R := A) β).toRingHom.toAlgebra
    Algebra.IsEtaleAt (MvPolynomial (Fin n) A) q := by
  let := (MvPolynomial.aeval (R := A) β).toRingHom.toAlgebra
  let R := Localization.AtPrime q
  have : IsScalarTower A (MvPolynomial (Fin n) A) B := IsScalarTower.of_algebraMap_eq
    (fun x => ((MvPolynomial.aeval (R := A) β).commutes x).symm)
  have : IsScalarTower A (MvPolynomial (Fin n) A) R := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) A) B R,
      ← IsScalarTower.algebraMap_apply A (MvPolynomial (Fin n) A) B,
      ← IsScalarTower.algebraMap_apply A B R])
  have : Algebra.EssFiniteType A R := Algebra.EssFiniteType.comp A B R
  have : Module.Flat R (Ω[R⁄A]) := inferInstance
  let v : Fin n → Ω[R⁄A] := fun i => KaehlerDifferential.D A R (algebraMap B R (β i))
  have hli' : LinearIndependent R v := Module.IsLocalRing.linearIndependent_of_flat v hli
  let bk := Module.Basis.mk hli hsp.ge
  have hsp' : Submodule.span R (Set.range v) = ⊤ :=
    IsLocalRing.span_eq_top_of_tmul_eq_basis v bk
      (fun i => by simp only [bk, Module.Basis.mk_apply]; rfl)
  let b : Module.Basis (Fin n) R (Ω[R⁄A]) := Module.Basis.mk hli' hsp'.ge
  have hb : ∀ i, b i = KaehlerDifferential.D A R (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.JacobianCriterion.coord A (Fin n) R i) := by
    intro i
    simp only [b, Module.Basis.mk_apply, v, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.JacobianCriterion.coord]
    congr 1
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) A) B R]
    congr 1
    exact (MvPolynomial.aeval_X (R := A) β i).symm
  exact _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.JacobianCriterion.formallyEtale_of_basis A (Fin n) R b hb

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.EtaleFromResidueBasis
