import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.PolynomialProjection
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.MonomialBasis
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]
variable {L : IntermediateField k Ω} {n : ℕ} {τb : Fin n → tiltIntegers p w} {E : ℝ≥0} {Es : ℕ → ℝ≥0}
  {d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)} {γ π : tiltIntegers p w}

theorem prime_pow_injective {M : ℕ} {x y : tiltMaximalIdeal p w} (h : x ^ p ^ M = y ^ p ^ M) : x = y :=
  (iterateFrobeniusEquiv (tiltMaximalIdeal p w) p M).injective (by rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, h])

theorem Tower.mem_limitModule_of_frobenius (T : Tower L τb E Es d) {M : ℕ} {x : tiltMaximalIdeal p w} (hx : x ∈ fractionTower p w k (valuationBoundMonomial L τb M)) :
    initialForm L τb M x := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := (mem_fractionSubring_iff _ (openBall_le_closedBall _) x).1 hx
  rw [initialForm, div_pow]
  exact div_mem (T.mem_limitModule_map ha) (T.mem_limitModule_map hb)

namespace DerivationData
variable (H : DerivationData L τb E Es d γ π)

theorem coe_fieldMonomial {q : ℕ} (a : Fin n → Fin q) : ((monomial H.linearTerm a : lattice L τb) : tiltMaximalIdeal p w) = inclusionMap p w (∏ i, τb i ^ (a i : ℕ)) :=
  H.coe_natMonomial _

theorem sum_pow_eq (M : ℕ) (c : (Fin n → Fin (p ^ M)) → lattice L τb) :
    (∑ a, (c a : tiltMaximalIdeal p w) * monomialBound τb M a) ^ p ^ M =
      ((∑ a, c a ^ p ^ M * monomial H.linearTerm a : lattice L τb) : tiltMaximalIdeal p w) := by
  rw [sum_pow_char_pow, IntermediateField.coe_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [mul_pow, boundedMonomial_pow, IntermediateField.coe_mul, IntermediateField.coe_pow, H.coe_fieldMonomial]

variable [IsAlgClosed k]

include H in
theorem monomials_span (M : ℕ) {x : tiltMaximalIdeal p w} (hx : initialForm L τb M x) :
    ∃ c : (Fin n → Fin (p ^ M)) → tiltMaximalIdeal p w, (∀ a, c a ∈ lattice L τb) ∧ x = ∑ a, c a * monomialBound τb M a := by
  obtain ⟨c, hc⟩ := polynomialGenerators.span_monomials_eq_top p H.adjoin_prime_eq_top M ⟨x ^ p ^ M, hx⟩
  refine ⟨fun a => c a, fun a => (c a).2, prime_pow_injective (M := M) ?_⟩
  rw [H.sum_pow_eq M c, ← hc]

include H in
theorem linearIndependent_monomials (M : ℕ) (c : (Fin n → Fin (p ^ M)) → tiltMaximalIdeal p w) (hc : ∀ a, c a ∈ lattice L τb)
    (h : ∑ a, c a * monomialBound τb M a = 0) : c = 0 := by
  have h1 := H.sum_pow_eq M (fun a => ⟨c a, hc a⟩)
  simp only at h1
  rw [h, zero_pow (p_pow_ne_zero M)] at h1
  have h2 := H.logDeriv.linearIndependent_monomials p H.adjoin_prime_eq_top M (fun a => ⟨c a, hc a⟩) (Subtype.ext h1.symm)
  funext a
  exact congrArg Subtype.val (congrFun h2 a)

end DerivationData

theorem exists_semistable_extension_of_tower [IsAlgClosed k] (T : Tower L τb E Es d) : ProjectiveDenseGenerators L τb E := by
  obtain ⟨ϖc, -, -, -, hϖC, hϖ⟩ := exists_sqrt_uniformizer (p := p) (k := k) (w := w)
  have hϖ0 : ϖc ≠ 0 := fun h => by rw [h, map_zero] at hϖ; exact sqrtNormP_pos.ne hϖ
  obtain ⟨γ, G, hγ0, -⟩ := T.exists_coefficient
  have H : DerivationData L τb E Es d γ ϖc := ⟨T, G, hγ0, hϖC, hϖ0, by rw [hϖ]; exact sqrtNormP_lt_one⟩
  exact ⟨fun a ha h1 => T.surjective_iSup ha h1, T.exists_root, fun z hz ε hε => T.dense_iSup hz hε,
    fun M x hx => H.monomials_span M (T.mem_limitModule_of_frobenius hx), H.linearIndependent_monomials, H.projection_idempotent⟩

theorem semistable_of_tower_extension : valuationRingDataOfSemistable.{u} := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T => ⟨exists_tower T, exists_semistable_extension T, exists_semistable_extension_of_tower T⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower
