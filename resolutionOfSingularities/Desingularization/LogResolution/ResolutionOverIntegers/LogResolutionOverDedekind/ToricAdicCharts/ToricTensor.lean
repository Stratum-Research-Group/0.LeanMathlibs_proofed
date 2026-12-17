import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.RelationsCompatibilityCondition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.TensorSubalgebraMonomials
universe u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricTensorChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricBaseChange Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] {p : ℕ} {A : Subalgebra Λ K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) {Q' : AddSubmonoid (Fin r → ℤ)}
  (hQ : Q ≤ Q')

noncomputable def monomialHom : Multiplicative Q →* A where
  toFun q := ⟨unitMonomial e ((Multiplicative.toAdd q : Q) : Fin r → ℤ), T.emem _ (Multiplicative.toAdd q).2⟩
  map_one' := Subtype.ext (unitMonomial_zero e)
  map_mul' a b := Subtype.ext (by
    show unitMonomial e (((Multiplicative.toAdd a : Q) : Fin r → ℤ) + ((Multiplicative.toAdd b : Q) : Fin r → ℤ)) = _
    rw [unitMonomial_add]; rfl)

def ToricTensor : Type u :=
  @TensorProduct (AddMonoidAlgebra ULiftInt.{u} Q) _ (AddMonoidAlgebra ULiftInt.{u} Q') A _ _ (ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom (AddSubmonoid.inclusion hQ)).toModule
    (monoidAlgebraLift (monomialHom T)).toAlgebra.toModule

noncomputable def commRing : CommRing (ToricTensor T hQ) :=
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ); letI := (monoidAlgebraLift (monomialHom T)).toAlgebra
  Algebra.TensorProduct.instCommRing

noncomputable instance instCommRingToricTensor : CommRing (ToricTensor T hQ) := commRing T hQ

noncomputable def includeMonoidAlgebra : AddMonoidAlgebra ULiftInt.{u} Q' →+* ToricTensor T hQ :=
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ); letI := (monoidAlgebraLift (monomialHom T)).toAlgebra
  Algebra.TensorProduct.includeLeftRingHom

noncomputable def includeChart : A →+* ToricTensor T hQ :=
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ); letI := (monoidAlgebraLift (monomialHom T)).toAlgebra
  (Algebra.TensorProduct.includeRight (R := AddMonoidAlgebra ULiftInt.{u} Q) (A := AddMonoidAlgebra ULiftInt.{u} Q')).toRingHom

theorem includeMonoidAlgebra_single_inclusion (q : Q) : includeMonoidAlgebra T hQ (AddMonoidAlgebra.single (AddSubmonoid.inclusion hQ q) 1) = includeChart T hQ (monomialHom T (Multiplicative.ofAdd q)) := by
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ); letI := (monoidAlgebraLift (monomialHom T)).toAlgebra
  show AddMonoidAlgebra.single (AddSubmonoid.inclusion hQ q) 1 ⊗ₜ (1 : A) = (1 : AddMonoidAlgebra ULiftInt.{u} Q') ⊗ₜ monomialHom T (Multiplicative.ofAdd q)
  rw [← ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom_algebraMap_single (AddSubmonoid.inclusion hQ) q, ← monoidAlgebraLift_single (monomialHom T) q, Algebra.algebraMap_eq_smul_one,
    ← RingHom.algebraMap_toAlgebra (monoidAlgebraLift (monomialHom T)), Algebra.algebraMap_eq_smul_one (AddMonoidAlgebra.single q 1),
    ← TensorProduct.smul_tmul]

theorem toricTensor_induction_on {P : ToricTensor T hQ → Prop} (h0 : P 0) (hm : ∀ m a, P (includeMonoidAlgebra T hQ m * includeChart T hQ a))
    (hadd : ∀ x y, P x → P y → P (x + y)) (x : ToricTensor T hQ) : P x := by
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ); letI := (monoidAlgebraLift (monomialHom T)).toAlgebra
  induction x using TensorProduct.induction_on with
  | zero => exact h0
  | tmul m a =>
    have := hm m a
    have e : includeMonoidAlgebra T hQ m * includeChart T hQ a = m ⊗ₜ a := by
      have h2 := Algebra.TensorProduct.tmul_mul_tmul (R := AddMonoidAlgebra ULiftInt.{u} Q) m (1 : AddMonoidAlgebra ULiftInt.{u} Q')
        (1 : A) a
      rw [mul_one, one_mul] at h2
      exact h2
    rwa [e] at this
  | add x y hx hy => exact hadd x y hx hy

noncomputable def lift {Y : Type*} [CommRing Y] (f1 : AddMonoidAlgebra ULiftInt.{u} Q' →+* Y) (f2 : A →+* Y)
    (h : ∀ q : Q, f1 (AddMonoidAlgebra.single (AddSubmonoid.inclusion hQ q) 1) = f2 (monomialHom T (Multiplicative.ofAdd q))) : ToricTensor T hQ →+* Y :=
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ); letI := (monoidAlgebraLift (monomialHom T)).toAlgebra
  letI := (f2.comp (monoidAlgebraLift (monomialHom T))).toAlgebra
  have hc : f1.comp (algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) (AddMonoidAlgebra ULiftInt.{u} Q')) = f2.comp (monoidAlgebraLift (monomialHom T)) := by
    apply ToricCompletedBaseChange.addMonoidAlgebra_ringHom_ext
    intro q
    simp only [RingHom.comp_apply]
    rw [monoidAlgebraLift_single, ← h q]
    congr 1
    exact ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom_algebraMap_single (AddSubmonoid.inclusion hQ) q
  (Algebra.TensorProduct.lift
    ({ toRingHom := f1, commutes' := fun x => by
        show f1 (algebraMap _ _ x) = f2 (monoidAlgebraLift (monomialHom T) x)
        rw [← RingHom.comp_apply f2, ← hc]; rfl } : AddMonoidAlgebra ULiftInt.{u} Q' →ₐ[AddMonoidAlgebra ULiftInt.{u} Q] Y)
    ({ toRingHom := f2, commutes' := fun x => rfl } : A →ₐ[AddMonoidAlgebra ULiftInt.{u} Q] Y)
    (fun _ _ => Commute.all _ _)).toRingHom

theorem lift_includeMonoidAlgebra {Y : Type*} [CommRing Y] (f1 : AddMonoidAlgebra ULiftInt.{u} Q' →+* Y) (f2 : A →+* Y) (h) (m) :
    lift T hQ f1 f2 h (includeMonoidAlgebra T hQ m) = f1 m := by
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ); letI := (monoidAlgebraLift (monomialHom T)).toAlgebra
  letI := (f2.comp (monoidAlgebraLift (monomialHom T))).toAlgebra
  show (Algebra.TensorProduct.lift _ _ _) (m ⊗ₜ 1) = _
  rw [Algebra.TensorProduct.lift_tmul]; simp

theorem lift_includeChart {Y : Type*} [CommRing Y] (f1 : AddMonoidAlgebra ULiftInt.{u} Q' →+* Y) (f2 : A →+* Y) (h) (a) :
    lift T hQ f1 f2 h (includeChart T hQ a) = f2 a := by
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ); letI := (monoidAlgebraLift (monomialHom T)).toAlgebra
  letI := (f2.comp (monoidAlgebraLift (monomialHom T))).toAlgebra
  show (Algebra.TensorProduct.lift _ _ _) (1 ⊗ₜ a) = _
  rw [Algebra.TensorProduct.lift_tmul]; simp

theorem algebraMap_eq_includeMonoidAlgebra (x : AddMonoidAlgebra ULiftInt.{u} Q) :
    letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ)
    includeMonoidAlgebra T hQ (algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) (AddMonoidAlgebra ULiftInt.{u} Q') x) = includeChart T hQ (monoidAlgebraLift (monomialHom T) x) := by
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ); letI := (monoidAlgebraLift (monomialHom T)).toAlgebra
  show algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) (AddMonoidAlgebra ULiftInt.{u} Q') x ⊗ₜ (1 : A) =
    (1 : AddMonoidAlgebra ULiftInt.{u} Q') ⊗ₜ monoidAlgebraLift (monomialHom T) x
  rw [Algebra.algebraMap_eq_smul_one, ← RingHom.algebraMap_toAlgebra (monoidAlgebraLift (monomialHom T)),
    Algebra.algebraMap_eq_smul_one x, ← TensorProduct.smul_tmul]

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricTensorChart
