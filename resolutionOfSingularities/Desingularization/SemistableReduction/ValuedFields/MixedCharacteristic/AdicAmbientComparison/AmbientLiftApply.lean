import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.NewtonLifting.Defs
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift

theorem lift_apply (hLift : NewtonLifting.lift.{u, u, u, u}) (C : Type u) [Field C] (vC : Valuation C ℝ≥0) (V' R : Type u)
    [CommRing V'] [CommRing R] [Algebra vC.integer V'] [Algebra vC.integer R] [Module.Flat vC.integer V']
    [Module.Flat vC.integer R] {n : ℕ} (x : Fin n → V') (y : Fin n → R) (hx : AlgebraicIndependent vC.integer x)
    (ϖ π π' : vC.integer) (h0 : ϖ ≠ 0) (hπ : π = ϖ * π') (hlt : vC (π : C) < vC (ϖ : C) ^ 2)
    (hH : Subsingleton (Algebra.H1Cotangent (Algebra.adjoin vC.integer (Set.range x)) V'))
    (hK : ∀ z : Ω[V'⁄Algebra.adjoin vC.integer (Set.range x)], algebraMap vC.integer V' ϖ • z = 0)
    (hA : IsAdicComplete (Ideal.span {algebraMap vC.integer R π}) R)
    (f₀ : V' →ₐ[vC.integer] R ⧸ Ideal.span {algebraMap vC.integer R π})
    (hf : ∀ j, f₀ (x j) = Ideal.Quotient.mk _ (y j)) :
    ∃ F : V' →ₐ[vC.integer] R, (∀ j, F (x j) = y j) ∧ ∀ (v : V') (r : R),
      Ideal.Quotient.mk (Ideal.span {algebraMap vC.integer R π}) r = f₀ v →
        F v - r ∈ Ideal.span {algebraMap vC.integer R π'} := by
  let ev : Algebra.adjoin vC.integer (Set.range x) →ₐ[vC.integer] R :=
    (MvPolynomial.aeval y).comp hx.aevalEquiv.symm.toAlgHom
  let A2 : Algebra (Algebra.adjoin vC.integer (Set.range x)) R := ev.toRingHom.toAlgebra
  have hA2 : ∀ b, algebraMap (Algebra.adjoin vC.integer (Set.range x)) R b = ev b := fun _ => rfl
  have hev : ∀ P : MvPolynomial (Fin n) vC.integer, ev (hx.aevalEquiv P) = MvPolynomial.aeval y P := fun P => by
    change MvPolynomial.aeval y (hx.aevalEquiv.symm (hx.aevalEquiv P)) = _
    rw [AlgEquiv.symm_apply_apply]
  have T2 : IsScalarTower vC.integer (Algebra.adjoin vC.integer (Set.range x)) R :=
    IsScalarTower.of_algebraMap_eq fun c => by rw [hA2, ev.commutes]
  have F0 : Module.Flat vC.integer (Algebra.adjoin vC.integer (Set.range x)) :=
    Module.Flat.of_linearEquiv hx.aevalEquiv.symm.toLinearEquiv
  have hcomm : f₀.comp (MvPolynomial.aeval x) =
      (Ideal.Quotient.mkₐ vC.integer (Ideal.span {algebraMap vC.integer R π})).comp (MvPolynomial.aeval y) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, hf]
    rfl
  let f : V' →ₐ[Algebra.adjoin vC.integer (Set.range x)] R ⧸ Ideal.span {algebraMap vC.integer R π} :=
    { f₀.toRingHom with
      commutes' := fun b => by
        obtain ⟨P, rfl⟩ := hx.aevalEquiv.surjective b
        have h1 := congrArg (fun h : MvPolynomial (Fin n) vC.integer →ₐ[vC.integer] _ => h P) hcomm
        simp only [AlgHom.comp_apply] at h1
        change f₀ (algebraMap _ _ (hx.aevalEquiv P)) = Ideal.Quotient.mk _ (ev (hx.aevalEquiv P))
        rw [hx.algebraMap_aevalEquiv, hev]
        exact h1 }
  obtain ⟨F, hF, -⟩ := hLift C vC (Algebra.adjoin vC.integer (Set.range x)) V' R ϖ π π' h0 hπ hlt hH hK hA f
  refine ⟨F.restrictScalars vC.integer, fun j => ?_, fun v r h => hF v r h⟩
  have h1 := F.commutes (hx.aevalEquiv (MvPolynomial.X j))
  rw [hx.algebraMap_aevalEquiv, hA2, hev, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at h1
  exact h1

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift
