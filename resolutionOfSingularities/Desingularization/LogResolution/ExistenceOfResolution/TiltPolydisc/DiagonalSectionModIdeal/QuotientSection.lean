import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityAndEtaleConditions
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.QuotientSection
open scoped TensorProduct
section
universe u
section

variable {Λ B : Type u} [CommRing Λ] [CommRing B] [Algebra Λ B] (I : Ideal Λ) (σ : B →ₐ[Λ] Λ ⧸ I)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.map_le_ker_section : Ideal.map (algebraMap Λ B) I ≤ RingHom.ker σ := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes, Ideal.Quotient.algebraMap_eq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.quotientSection : (B ⧸ Ideal.map (algebraMap Λ B) I) →ₐ[Λ] Λ ⧸ I :=
  Ideal.Quotient.liftₐ _ σ (fun _ ha => (RingHom.mem_ker).mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.map_le_ker_section I σ ha))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.quotientAlgebraMap : (Λ ⧸ I) →ₐ[Λ] B ⧸ Ideal.map (algebraMap Λ B) I :=
  Ideal.quotientMapₐ _ (Algebra.ofId Λ B) Ideal.le_comap_map

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.tensorLift : B ⊗[Λ] B →ₐ[Λ] B ⧸ Ideal.map (algebraMap Λ B) I :=
  Algebra.TensorProduct.lift ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.quotientAlgebraMap I).comp σ) (Ideal.Quotient.mkₐ Λ _) (fun _ _ => Commute.all _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.quotientSection_quotientAlgebraMap (x : Λ ⧸ I) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.quotientSection I σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.quotientAlgebraMap (B := B) I x) = x := by
  obtain ⟨l, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.quotientSection, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.quotientAlgebraMap, Ideal.quotientMapₐ, Ideal.Quotient.liftₐ, Ideal.quotientMap_mk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.quotientSection_tensorLift (t : B ⊗[Λ] B) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.quotientSection I σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.tensorLift I σ t) = σ (Algebra.TensorProduct.lmul' Λ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.tensorLift, Algebra.TensorProduct.lift_tmul, AlgHom.coe_comp, Function.comp_apply, map_mul,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.quotientSection_quotientAlgebraMap, Algebra.TensorProduct.lmul'_apply_tmul]
    rfl
  | add x y hx hy => simp [map_add, hx, hy]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.QuotientSection
