import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.ValuationLattice
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ChartRefinement.DenseValueGroup
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]

variable (p w) in
def idealRho : Ideal (integers w) where
  carrier := {x | w (x : Ω) ≤ tiltToQuotient p w}
  add_mem' := fun {a b} ha hb => (w.map_add _ _).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    change w ((c : Ω) * (x : Ω)) ≤ tiltToQuotient p w
    rw [map_mul]; exact (mul_le_of_le_one_left zero_le c.2).trans hx

theorem mem_ideal_iff {x : integers w} : x ∈ idealRho p w ↔ w (x : Ω) ≤ tiltToQuotient p w := Iff.rfl

theorem span_prime_le_ideal : Ideal.span {(p : integers w)} ≤ idealRho p w := by
  rw [Ideal.span_singleton_le_iff_mem, mem_ideal_iff]
  simpa using norm_p_le_sqrtNormP (p := p) (w := w)

noncomputable def reduction (N : ℕ) : tiltIntegers p w →+* integers w ⧸ idealRho p w :=
  (Ideal.Quotient.factor span_prime_le_ideal).comp (PreTilt.coeff N)

theorem reduction_apply (N : ℕ) (z : tiltIntegers p w) : reduction N z = Ideal.Quotient.mk _ (pthRoot N z) := by
  rw [reduction, RingHom.comp_apply, ← mk_root, Ideal.Quotient.factor_mk]

theorem reduction_eq_mk_iff (N : ℕ) (z : tiltIntegers p w) (a : integers w) :
    reduction N z = Ideal.Quotient.mk _ a ↔ w ((pthRoot N z : Ω) - a) ≤ tiltToQuotient p w := by
  rw [reduction_apply, Ideal.Quotient.eq, mem_ideal_iff]; rfl

theorem reduction_eq_zero_iff (N : ℕ) (z : tiltIntegers p w) : reduction N z = 0 ↔ w (pthRoot N z : Ω) ≤ tiltToQuotient p w := by
  rw [reduction_apply, Ideal.Quotient.eq_zero_iff_mem, mem_ideal_iff]

noncomputable def monomialIntegral {n q : ℕ} (τb : Fin n → tiltIntegers p w) (a : Fin n → Fin q) : tiltIntegers p w := ∏ i, τb i ^ (a i : ℕ)

theorem map_monomial {n q : ℕ} (τb : Fin n → tiltIntegers p w) (a : Fin n → Fin q) : inclusionMap p w (monomialIntegral τb a) = monomialBound τb 0 a := by
  simp [monomialIntegral, monomialBound]

variable {L : IntermediateField k Ω} {n : ℕ} {τb : Fin n → tiltIntegers p w} {E : ℝ≥0} {Es : ℕ → ℝ≥0}
  {d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)}

theorem Tower.monomial_mem (T : Tower L τb E Es d) {q : ℕ} (a : Fin n → Fin q) : monomialIntegral τb a ∈ valuationBound L τb :=
  prod_mem fun i _ => pow_mem (T.generator_mem i) _

theorem Tower.exists_succ (T : Tower L τb E Es d) {γ ϖc : tiltIntegers p w} {c : k} (hγ : untilt p w γ = algebraMap k Ω c)
    (hγV : γ ∈ valuationBound L τb) (hc : w (algebraMap k Ω c) ^ p * E ^ linearConstant p n ≤ 1) (hϖV : ϖc ∈ valuationBound L τb)
    (hϖ : tiltValuation p w ϖc = tiltToQuotient p w) {z : tiltIntegers p w} (hz : z ∈ valuationBound L τb) :
    ∃ u : (Fin n → Fin p) → tiltIntegers p w, (∀ a, u a ∈ valuationBound L τb) ∧ ∃ z₁ ∈ valuationBound L τb,
      γ ^ p * z = ∑ a, u a ^ p * monomialIntegral τb a + ϖc * z₁ := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨a₀, ha₀, h0⟩ := hz 0
  have ha1 : w a₀ ≤ 1 := valuation_le_one_of_half (norm_root_le_one 0 z) h0
  obtain ⟨x, -, hx, hy⟩ := (T.existsSemistableGlobally 0).2.2.2.2.2.2 a₀ ha₀ ha1
  have hg1 : ∀ a, w (algebraMap k Ω c * (x a : Ω)) ≤ 1 := fun a => by
    have : w (algebraMap k Ω c * (x a : Ω)) ^ p ≤ 1 := by
      rw [map_mul, mul_pow]
      exact le_trans (mul_le_mul' le_rfl (by rw [← T.E0]; exact hx a)) hc
    exact (pow_le_one_iff_of_nonneg zero_le hp0).1 this
  have hu : ∀ a, ∃ u ∈ valuationBound L τb, w ((pthRoot 0 u : Ω) - algebraMap k Ω c * (x a : Ω)) ≤ tiltToQuotient p w := fun a =>
    T.surjective 0 (mul_mem ((level L τb 0).algebraMap_mem c) (x a).2) (hg1 a)
  choose u huV hu using hu
  have hc1 : w (algebraMap k Ω c) ≤ 1 := by rw [← hγ]; exact valuation_untilt_le_one p w γ
  let c' : integers w := ⟨algebraMap k Ω c, hc1⟩
  let A₀ : integers w := ⟨a₀, ha1⟩
  let G : (Fin n → Fin p) → integers w := fun a => ⟨algebraMap k Ω c * (x a : Ω), hg1 a⟩
  have hrV : γ ^ p * z - ∑ a, u a ^ p * monomialIntegral τb a ∈ valuationBound L τb :=
    sub_mem (mul_mem (pow_mem hγV p) hz) (sum_mem fun a _ => mul_mem (pow_mem (huV a) p) (T.monomial_mem a))
  have hr : reduction 0 (γ ^ p * z - ∑ a, u a ^ p * monomialIntegral τb a) = 0 := by
    have e1 : reduction 0 γ = Ideal.Quotient.mk (idealRho p w) c' := by
      rw [reduction_eq_mk_iff]
      have : (pthRoot 0 γ : Ω) = algebraMap k Ω c := hγ
      rw [this]; simp [c']
    have e2 : reduction 0 z = Ideal.Quotient.mk (idealRho p w) A₀ := (reduction_eq_mk_iff 0 z A₀).2 h0
    have e3 : ∀ a, reduction 0 (u a) = Ideal.Quotient.mk (idealRho p w) (G a) := fun a => (reduction_eq_mk_iff 0 (u a) (G a)).2 (hu a)
    simp only [map_sub, map_mul, map_pow, map_sum, monomialIntegral, map_prod, e1, e2, e3, reduction_apply 0 (τb _)]
    simp only [← map_pow, ← map_prod, ← map_mul, ← map_sum, ← map_sub]
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_ideal_iff]
    have e4 : ((c' ^ p * A₀ - ∑ a, G a ^ p * ∏ i, pthRoot 0 (τb i) ^ (a i : ℕ) : integers w) : Ω) =
        algebraMap k Ω c ^ p * (a₀ - yCoord (tauPow τb 0) x) := by
      refine (Subring.subtype_apply _).symm.trans ?_
      simp only [map_sub, map_mul, map_pow, map_sum, map_prod, Subring.subtype_apply, c', A₀, G, yCoord, Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis.monomial, tauPow,
        mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e4, map_mul, map_pow]
    refine (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hc1)).trans ?_
    rw [Valuation.map_sub_swap]; exact hy
  rw [reduction_eq_zero_iff] at hr
  obtain ⟨z₁, hz₁, h⟩ := T.isValuationRing hrV hϖV (by rw [hϖ, ← valuation_untilt]; exact hr)
  exact ⟨u, huV, z₁, hz₁, by rw [← h]; ring⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower
