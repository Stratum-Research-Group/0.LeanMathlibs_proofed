import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomology.CotangentHomologyVanishing
import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
open Algebra MvPolynomial
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology

variable (O : Type u) [CommRing O] (r : ℕ) (π : O)

noncomputable abbrev chartEquation : MvPolynomial (Fin (r + 1)) O := (∏ i : Fin (r + 1), (X i : MvPolynomial (Fin (r + 1)) O)) - C π

theorem aeval_mk : (aeval fun i : Fin (r + 1) => (Ideal.Quotient.mk (Ideal.span {chartEquation O r π}) (X i) : Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r π)) =
    Ideal.Quotient.mkₐ O (Ideal.span {chartEquation O r π}) := by
  ext i; simp

noncomputable def generator : Generators O (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r π) (Fin (r + 1)) :=
  Generators.ofSurjective (fun i => Ideal.Quotient.mk _ (X i)) (by
    rw [aeval_mk]; exact Ideal.Quotient.mkₐ_surjective O _)

theorem pderiv_equation : pderiv 0 (chartEquation O r π) = ∏ i : Fin r, (X i.succ : MvPolynomial (Fin (r + 1)) O) := by
  have h : pderiv (0 : Fin (r + 1)) (∏ i : Fin r, (X i.succ : MvPolynomial (Fin (r + 1)) O)) = 0 := by
    refine Finset.prod_induction (fun i : Fin r => (X i.succ : MvPolynomial (Fin (r + 1)) O))
      (fun q => pderiv (0 : Fin (r + 1)) q = 0) (fun a b ha hb => ?_) ?_ (fun i _ => ?_)
    · rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · exact pderiv_X_of_ne (Fin.succ_ne_zero i)
  rw [chartEquation, map_sub, pderiv_C, sub_zero, Fin.prod_univ_succ, Derivation.leibniz, h, pderiv_X_self]
  simp

theorem firstCotangentHomology_standardSemistableRing [IsDomain (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r π)] (hπ : algebraMap O (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r π) π ≠ 0) :
    Subsingleton (H1Cotangent O (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r π)) := by
  refine firstCotangentHomology_subsingleton_hypersurface (generator O r π) (chartEquation O r π) ?_ 0 ?_
  · change RingHom.ker (aeval fun i : Fin (r + 1) => (Ideal.Quotient.mk (Ideal.span {chartEquation O r π}) (X i) : Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r π)) = _
    rw [aeval_mk]
    exact Ideal.mk_ker
  · change aeval (fun i : Fin (r + 1) => (Ideal.Quotient.mk (Ideal.span {chartEquation O r π}) (X i) : Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r π)) _ ≠ 0
    rw [aeval_mk, pderiv_equation]
    intro h0
    apply hπ
    have h1 : Ideal.Quotient.mk (Ideal.span {chartEquation O r π}) (∏ i : Fin (r + 1), X i) = Ideal.Quotient.mk _ (C π) :=
      Ideal.Quotient.eq.2 (Ideal.subset_span rfl)
    have h2 : Ideal.Quotient.mk (Ideal.span {chartEquation O r π}) (∏ i : Fin r, X i.succ) = 0 := h0
    rw [Fin.prod_univ_succ, map_mul, h2, mul_zero] at h1
    exact h1.symm

theorem firstCotangentHomology_semistablePolynomialRing (c s : ℕ) [IsDomain (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r π)] (hπ : algebraMap O (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r π) π ≠ 0) :
    Subsingleton (H1Cotangent O (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r c s π)) :=
  firstCotangentHomology_subsingleton_comp_of_flat O (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r π) (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r c s π) (firstCotangentHomology_standardSemistableRing O r π hπ) inferInstance

variable {O}

theorem firstCotangentHomology_subsingleton_of_etale {T E : Type u} [CommRing T] [CommRing E] [Algebra O T] [Algebra O E] (f : T →ₐ[O] E)
    (hf : f.toRingHom.Etale) (h : Subsingleton (H1Cotangent O T)) : Subsingleton (H1Cotangent O E) := by
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower O T E := .of_algebraMap_eq fun a => (f.commutes a).symm
  have : Algebra.Etale T E := hf
  exact firstCotangentHomology_subsingleton_comp_of_flat O T E h inferInstance

theorem isDomain_of_injective {r c s : ℕ} {π : O} {Ω : Type*} [Field Ω] [Algebra O Ω] (f : Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r c s π →ₐ[O] Ω)
    (hf : Function.Injective f) (hπ : algebraMap O Ω π ≠ 0) :
    IsDomain (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r π) ∧ algebraMap O (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r π) π ≠ 0 := by
  have hC : Function.Injective (C : Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r π →+* Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r c s π) := C_injective _ _
  refine ⟨(hf.comp hC).isDomain (f.toRingHom.comp C), fun h0 => hπ ?_⟩
  have h1 : f (algebraMap O (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r c s π) π) = algebraMap O Ω π := f.commutes π
  rw [← h1, IsScalarTower.algebraMap_apply O (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r π) (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r c s π), h0, map_zero, map_zero]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology
