import Mathlib
namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CharpolyRingHom

open Polynomial TensorProduct

theorem exists_ringHom_eq_of_isRoot_charpoly {A E F : Type*} [CommRing A] [CommRing E] [Algebra A E]
    [Module.Free A E] [Module.Finite A E] [Field F] [IsAlgClosed F]
    (π₀ : A →+* F) (Δ : E) (μ : F)
    (hμ : ((Algebra.lmul A E Δ : E →ₗ[A] E).charpoly.map π₀).IsRoot μ) :
    ∃ χ : E →+* F, χ.comp (algebraMap A E) = π₀ ∧ χ Δ = μ := by
  let _ : Algebra A F := π₀.toAlgebra
  set f : E →ₗ[A] E := Algebra.lmul A E Δ
  have hroot : (f.baseChange F).charpoly.IsRoot μ := by
    rw [LinearMap.charpoly_baseChange]; exact hμ
  rw [← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hroot
  obtain ⟨w, hw⟩ := hroot.exists_hasEigenvector
  have hw0 : w ≠ 0 := hw.2
  have hmul : ∀ z : F ⊗[A] E, f.baseChange F z = ((1 : F) ⊗ₜ[A] Δ) * z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a e => simp [f, LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => rw [map_add, hx, hy, mul_add]
  set x : F ⊗[A] E := (1 : F) ⊗ₜ[A] Δ - algebraMap F (F ⊗[A] E) μ with hxdef
  have hxw : x * w = 0 := by
    have := hw.apply_eq_smul
    rw [hmul] at this
    rw [hxdef, sub_mul, this, Algebra.smul_def, sub_self]
  have hnu : ¬ IsUnit x := fun hu => hw0 (hu.mul_right_eq_zero.mp hxw)
  obtain ⟨m, hm, hxm⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  let _ : Field (F ⊗[A] E ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite F (F ⊗[A] E ⧸ m) := inferInstance
  have : Algebra.IsAlgebraic F (F ⊗[A] E ⧸ m) := inferInstance
  let g : F ⊗[A] E →ₐ[F] F :=
    (IsAlgClosed.lift : (F ⊗[A] E ⧸ m) →ₐ[F] F).comp (Ideal.Quotient.mkₐ F m)
  have hgx : g x = 0 := by
    have : x ∈ m := hxm (Ideal.subset_span rfl)
    simp [g, Ideal.Quotient.eq_zero_iff_mem.mpr this]
  refine ⟨g.toRingHom.comp
    (Algebra.TensorProduct.includeRight : E →ₐ[A] F ⊗[A] E).toRingHom, ?_, ?_⟩
  · ext a
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom]
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A F (F ⊗[A] E), AlgHom.commutes]
    rfl
  · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, Algebra.TensorProduct.includeRight_apply]
    rw [hxdef, map_sub, AlgHom.commutes, sub_eq_zero] at hgx
    exact hgx

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CharpolyRingHom
