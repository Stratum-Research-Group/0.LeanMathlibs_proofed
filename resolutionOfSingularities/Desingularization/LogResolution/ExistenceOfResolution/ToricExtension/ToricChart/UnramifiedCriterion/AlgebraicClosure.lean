import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.MonoidAlgebraDegree
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.AlgebraicClosure
section
open Polynomial
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.isDomain_and_trdeg_toricPolynomialRing_le (k : Type u) [CommRing k] [IsDomain k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (hQ : Q.FG)
    (c : ℕ) : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) ∧ Algebra.trdeg k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) ≤ ((r + c : ℕ) : Cardinal.{u}) := by
  obtain ⟨hD, hle⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.isDomain_and_trdeg_addMonoidAlgebra_le k Q hQ
  refine ⟨inferInstance, ?_⟩
  have : FaithfulSMul k (AddMonoidAlgebra k Q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.algebraMap_addMonoidAlgebra_injective k Q)
  have : FaithfulSMul (AddMonoidAlgebra k Q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (MvPolynomial.C_injective _ _)
  have e := trdeg_add_eq k (AddMonoidAlgebra k Q) (A := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c)
  have e2 : Algebra.trdeg (AddMonoidAlgebra k Q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) = c := by
    have := MvPolynomial.trdeg_of_isDomain (S := AddMonoidAlgebra k Q) (ι := Fin c)
    simpa using this
  rw [← e, e2]
  push_cast
  exact add_le_add hle le_rfl

variable {R T : Type u} [CommRing R] [IsDomain R] [CommRing T] [IsDomain T] [Algebra R T]

set_option backward.isDefEq.respectTransparency false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.mem_algebraicClosure_of_standardEtalePair (Pe : StandardEtalePair R) (φ : Pe.Ring →ₐ[R] T) (x : Pe.Ring) :
    φ x ∈ Subalgebra.algebraicClosure R T := by
  set Cl := Subalgebra.algebraicClosure R T
  have hmk : aeval (R := R) Pe.X = (Ideal.Quotient.mkₐ R _).comp Polynomial.CAlgHom := by
    ext; simp [StandardEtalePair.Ring, StandardEtalePair.X]
  set ψ := φ.comp (Ideal.Quotient.mkₐ R (Ideal.span {C Pe.f, X * C Pe.g - 1}))
  have hX : φ Pe.X ∈ Cl := by
    have hi : IsIntegral R Pe.X := ⟨Pe.f, Pe.monic_f, by
      rw [← Polynomial.aeval_def]; exact StandardEtalePair.hasMap_X.1⟩
    exact (hi.map φ).isAlgebraic
  have hA : ∀ a : R[X], aeval (φ Pe.X) a ∈ Cl := by
    intro a
    induction a using Polynomial.induction_on with
    | C r => rw [aeval_C]; exact Cl.algebraMap_mem r
    | add p q hp hq => rw [map_add]; exact Cl.add_mem hp hq
    | monomial n r _ =>
      rw [map_mul, map_pow, aeval_C, aeval_X]
      exact Cl.mul_mem (Cl.algebraMap_mem r) (Cl.pow_mem hX _)
  have hC : ∀ a : R[X], ψ (C a) ∈ Cl := by
    intro a
    have : ψ (C a) = φ (aeval Pe.X a) := by
      rw [hmk]; rfl
    rw [this, ← Polynomial.aeval_algHom_apply]
    exact hA a
  have hY : ψ X ∈ Cl := by
    have e1 : φ (aeval Pe.X Pe.g) * ψ X = 1 := by
      have h := congrArg φ Pe.aeval_X_g_mul_mk_X
      rw [map_mul, map_one] at h
      exact h
    have hy : φ (aeval Pe.X Pe.g) ∈ Cl := by
      have : ψ (C Pe.g) = φ (aeval Pe.X Pe.g) := by rw [hmk]; rfl
      rw [← this]; exact hC _
    have hne : φ (aeval Pe.X Pe.g) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at e1; exact zero_ne_one e1
    refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hne) hy ?_
    rw [e1]; exact isAlgebraic_one
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
  change ψ F ∈ Cl
  induction F using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add]; exact Cl.add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul]
    exact Cl.mul_mem ih hY

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.mem_algebraicClosure_of_isLocalization {S S' : Type u} [CommRing S] [CommRing S'] [Algebra S S'] (M : Submonoid S) [IsLocalization M S']
    (f : S' →+* T) (h : ∀ s : S, f (algebraMap S S' s) ∈ Subalgebra.algebraicClosure R T) (x : S') :
    f x ∈ Subalgebra.algebraicClosure R T := by
  obtain ⟨⟨s, m⟩, rfl⟩ := IsLocalization.mk'_surjective M x
  have e : f (algebraMap S S' m) * f (IsLocalization.mk' S' s m) = f (algebraMap S S' s) := by
    rw [← map_mul, mul_comm, IsLocalization.mk'_spec]
  have hu : IsUnit (f (algebraMap S S' m)) := (IsLocalization.map_units S' m).map f
  refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hu.ne_zero) (h m) ?_
  rw [e]; exact h s

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.AlgebraicClosure
