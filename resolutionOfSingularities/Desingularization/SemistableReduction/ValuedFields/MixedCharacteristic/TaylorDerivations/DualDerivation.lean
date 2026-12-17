import Mathlib
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra

open MvPolynomial KaehlerDifferential

theorem exists_dual_derivation {k L : Type*} [Field k] [Field L] [Algebra k L] [CharZero k] {n : ℕ}
    (s : Fin n → L) (hs : IsTranscendenceBasis k s) :
    ∃ δ : Fin n → Derivation k L L, ∀ j l, δ j (s l) = if j = l then 1 else 0 := by
  let : Algebra (MvPolynomial (Fin n) k) L :=
    (aeval s : MvPolynomial (Fin n) k →ₐ[k] L).toRingHom.toAlgebra
  have halg : ∀ p, algebraMap (MvPolynomial (Fin n) k) L p = aeval s p := fun _ => rfl
  have : IsScalarTower k (MvPolynomial (Fin n) k) L :=
    IsScalarTower.of_algebraMap_eq (fun c => ((aeval s).commutes c).symm)
  have : FaithfulSMul (MvPolynomial (Fin n) k) L :=
    (faithfulSMul_iff_algebraMap_injective _ L).2 hs.1
  let := FractionRing.liftAlgebra (MvPolynomial (Fin n) k) L
  have := FractionRing.isScalarTower_liftAlgebra (MvPolynomial (Fin n) k) L
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) k) L := ⟨fun x =>
    IsAlgebraic.of_ringHom_of_comp_eq (f := hs.1.aevalEquiv)
      (g := RingHom.id L) (hs.isAlgebraic.isAlgebraic x) hs.1.aevalEquiv.surjective
      Function.injective_id (RingHom.ext fun p => hs.1.algebraMap_aevalEquiv p)⟩
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin n) k)) L :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff (MvPolynomial (Fin n) k) _ L).1
      (Algebra.IsAlgebraic.isAlgebraic x)⟩
  have : CharZero (MvPolynomial (Fin n) k) :=
    charZero_of_injective_algebraMap (MvPolynomial.C_injective (Fin n) k)
  have : CharZero (FractionRing (MvPolynomial (Fin n) k)) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin n) k) _)
  have : Algebra.FormallyEtale (FractionRing (MvPolynomial (Fin n) k)) L := .of_isSeparable _ _
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) :=
    .of_isLocalization (nonZeroDivisors (MvPolynomial (Fin n) k))
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) L :=
    .comp _ (FractionRing (MvPolynomial (Fin n) k)) L
  let b : Module.Basis (Fin n) L Ω[L⁄k] := ((mvPolynomialBasis k (Fin n)).baseChange L).map
    (tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin n) k) L)
  have hb : ∀ l, b l = D k L (s l) := fun l => by
    simp only [b, Module.Basis.map_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply,
      tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D, halg, aeval_X]
  refine ⟨fun j => (b.coord j).compDer (D k L), fun j l => ?_⟩
  change b.coord j (D k L (s l)) = _
  rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra
