import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.TaylorExpansionConditions
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CoordinateExchange.ChartSubring
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {ι : Type}
  {l : IntermediateField k Ω}

noncomputable def chartCoordinateMap (sl : ι → l) (θl : l) : (MvPolynomial ι (valuationRing k w))[X] →+* l :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom ((algebraMap k l).comp (valuationRing k w).subtype) sl) θl

theorem algebraMap_eval_eq (a : valuationRing k w) : algebraMap (valuationRing k w) Ω a = algebraMap k Ω (a : k) := rfl

theorem coe_eval (sl : ι → l) (θl : l) (H : (MvPolynomial ι (valuationRing k w))[X]) :
    ((chartCoordinateMap (w := w) sl θl H : l) : Ω) = (H.map (MvPolynomial.aeval (fun j => (sl j : Ω))).toRingHom).eval (θl : Ω) := by
  have h1 : (algebraMap l Ω).comp (MvPolynomial.eval₂Hom ((algebraMap k l).comp (valuationRing k w).subtype) sl) =
      (MvPolynomial.aeval (R := valuationRing k w) (fun j => (sl j : Ω))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C]
      rfl
    · intro j
      simp
  change algebraMap l Ω (chartCoordinateMap (w := w) sl θl H) = _
  simp only [chartCoordinateMap, Polynomial.coe_eval₂RingHom, Polynomial.eval_map]
  rw [Polynomial.hom_eval₂, h1]
  rfl

theorem exists_chain_three (D : Derivation k l Ω) (sl : ι → l) (θl : l) (φ : ι → MvPolynomial (Fin 3) Ω)
    (y : Fin 3 → Ω) (c : Fin 3 → Ω) (hy : ∀ j, MvPolynomial.eval y (φ j) = sl j) (hy1 : y 1 = θl)
    (hc1 : c 1 = D θl)
    (hD : ∀ j, D (sl j) = ∑ n, MvPolynomial.eval y (MvPolynomial.pderiv n (φ j)) * c n)
    (H : (MvPolynomial ι (valuationRing k w))[X]) :
    D (chartCoordinateMap (w := w) sl θl H) = ∑ n, MvPolynomial.eval y (MvPolynomial.pderiv n (chartSubring (R := valuationRing k w) φ (MvPolynomial.X 1) H)) * c n := by
  have hE : ∀ H, MvPolynomial.eval y (chartSubring (R := valuationRing k w) φ (MvPolynomial.X 1) H) = (chartCoordinateMap (w := w) sl θl H : Ω) := by
    intro H
    have hf : (fun j => MvPolynomial.eval y (φ j)) = (fun j => (sl j : Ω)) := funext hy
    rw [eval_sub_eq, coe_eval, MvPolynomial.eval_X, hy1, hf]
  let Pr : (MvPolynomial ι (valuationRing k w))[X] → Prop := fun H => D (chartCoordinateMap (w := w) sl θl H) =
    ∑ n, MvPolynomial.eval y (MvPolynomial.pderiv n (chartSubring (R := valuationRing k w) φ (MvPolynomial.X 1) H)) * c n
  have hmul : ∀ A B, Pr A → Pr B → Pr (A * B) := by
    intro A B hA hB
    simp only [Pr, Fin.sum_univ_three, map_mul, Derivation.leibniz, smul_eq_mul, Algebra.smul_def,
      IntermediateField.algebraMap_apply, MvPolynomial.eval_mul, map_add] at *
    rw [hA, hB, ← hE A, ← hE B]
    ring
  have hadd : ∀ A B, Pr A → Pr B → Pr (A + B) := by
    intro A B hA hB
    simp only [Pr, Fin.sum_univ_three, map_add, MvPolynomial.eval_add] at *
    rw [hA, hB]
    ring
  have hC : ∀ a : MvPolynomial ι (valuationRing k w), Pr (Polynomial.C a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C a =>
      simp only [Pr]
      have h1 : chartSubring (R := valuationRing k w) φ (MvPolynomial.X 1) (Polynomial.C (MvPolynomial.C a)) =
          MvPolynomial.C (algebraMap (valuationRing k w) Ω a) := by simp [chartSubring]
      have h2 : chartCoordinateMap (w := w) sl θl (Polynomial.C (MvPolynomial.C a)) = algebraMap k l (a : k) := by
        simp [chartCoordinateMap]
      rw [h1, h2, Derivation.map_algebraMap]
      simp
    | add p q hp hq =>
      rw [Polynomial.C_add]
      exact hadd _ _ hp hq
    | mul_X p j hp =>
      rw [Polynomial.C_mul]
      refine hmul _ _ hp ?_
      simp only [Pr]
      have h1 : chartSubring (R := valuationRing k w) φ (MvPolynomial.X 1) (Polynomial.C (MvPolynomial.X j)) = φ j := by
        simp [chartSubring]
      have h2 : chartCoordinateMap (w := w) sl θl (Polynomial.C (MvPolynomial.X j)) = sl j := by simp [chartCoordinateMap]
      rw [h1, h2, hD j]
  have hX : Pr Polynomial.X := by
    simp only [Pr]
    have h1 : chartSubring (R := valuationRing k w) φ (MvPolynomial.X 1) (Polynomial.X : (MvPolynomial ι (valuationRing k w))[X]) =
        MvPolynomial.X 1 := by simp [chartSubring]
    have h2 : chartCoordinateMap (w := w) sl θl Polynomial.X = θl := by simp [chartCoordinateMap]
    rw [h1, h2, Fin.sum_univ_three]
    simp [MvPolynomial.pderiv_X, hc1]
  induction H using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => exact hadd _ _ hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    exact hmul _ _ ih hX

theorem derivative_prod (D : Derivation k l Ω) {α : Type*} (s : Finset α) (f : α → l) (h : ∀ j ∈ s, D (f j) = 0) :
    D (∏ j ∈ s, f j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, h a (Finset.mem_insert_self a s),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]
    simp

end
end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange
