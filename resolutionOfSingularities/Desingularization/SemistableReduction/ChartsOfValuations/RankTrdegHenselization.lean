import Desingularization.SemistableReduction.ChartsOfValuations.ProductCharts
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence
import Desingularization.SemistableReduction.ChartsOfValuations.NewtonIteration
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

namespace TranscendenceDegreeBounds
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem trdeg_sup_adjoin_eq_of_isIntegral {l : IntermediateField k Ω} {T : Ω} (hint : IsIntegral l T) :
    Algebra.trdeg k (l ⊔ k⟮T⟯ : IntermediateField k Ω) = Algebra.trdeg k l := by
  have e : (l⟮T⟯.restrictScalars k) = l ⊔ k⟮T⟯ := restrictScalars_adjoin_eq_sup (K := l) (S := {T})
  have := isAlgebraic_adjoin_simple hint
  have : FaithfulSMul l l⟮T⟯ :=
    (faithfulSMul_iff_algebraMap_injective l l⟮T⟯).mpr (algebraMap l l⟮T⟯).injective
  have : FaithfulSMul k l := (faithfulSMul_iff_algebraMap_injective k l).mpr (algebraMap k l).injective
  have h1 := trdeg_add_eq (A := l⟮T⟯) k l
  rw [trdeg_eq_zero (R := l) (A := l⟮T⟯), add_zero] at h1
  rw [h1, ← e]
  rfl

theorem trdeg_sup_adjoin_le_add_one (l : IntermediateField k Ω) (T : Ω) :
    Algebra.trdeg k (l ⊔ k⟮T⟯ : IntermediateField k Ω) ≤ Algebra.trdeg k l + 1 := by
  by_cases h : Transcendental l T
  · rw [trdeg_sup_adjoin_of_transcendental h]
  · rw [Transcendental, not_not] at h
    rw [trdeg_sup_adjoin_eq_of_isIntegral h.isIntegral]; exact le_self_add

theorem card_le_trdeg_of_algebraicIndependent {ι : Type} [Fintype ι] {f : ι → Ω} {L : IntermediateField k Ω} (hf : ∀ i, f i ∈ L)
    (h : AlgebraicIndependent k f) : (Fintype.card ι : Cardinal.{u}) ≤ Algebra.trdeg k L := by
  have h' : AlgebraicIndependent k (fun i => (⟨f i, hf i⟩ : L)) :=
    AlgebraicIndependent.of_comp L.val (by exact h)
  have := h'.lift_cardinalMk_le_trdeg
  simpa using this

theorem prod_zpow_eq_zpow_sum {ι : Type} (s : Finset ι) {a : ℝ≥0} (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, zpow_add₀ ha]

theorem card_le_of_valuation_eq_prod_zpow {r r' : ℕ} {y : Fin r → Ω} (hy : Desingularization.MultiplicativelyIndependentValues w y) {x : Fin r' → Ω} (hx : ∀ j, x j ≠ 0)
    (M : Fin r → Fin r' → ℤ) (hM : ∀ i, w (y i) = ∏ j, w (x j) ^ M i j) : r ≤ r' := by
  let L : (Fin r → ℤ) →ₗ[ℤ] (Fin r' → ℤ) :=
    { toFun := fun c j => ∑ i, c i * M i j
      map_add' := by intro a b; ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro t a; ext j; simp [Finset.mul_sum, mul_assoc] }
  have hx0 : ∀ j, w (x j) ≠ 0 := fun j => (Valuation.ne_zero_iff w).2 (hx j)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hc' : ∀ j, ∑ i, c i * M i j = 0 := fun j => congrFun hc j
    apply hy.2 c
    calc ∏ i, w (y i) ^ c i = ∏ i, ∏ j, w (x j) ^ (c i * M i j) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hM i, ← Finset.prod_zpow]; refine Finset.prod_congr rfl fun j _ => ?_
          rw [← zpow_mul, mul_comm]
      _ = ∏ j, w (x j) ^ (∑ i, c i * M i j) := by
          rw [Finset.prod_comm]; exact Finset.prod_congr rfl fun j _ => prod_zpow_eq_zpow_sum _ (hx0 j) _
      _ = 1 := by simp [hc']
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

end TranscendenceDegreeBounds
end Desingularization.SemistableReduction.Charts
