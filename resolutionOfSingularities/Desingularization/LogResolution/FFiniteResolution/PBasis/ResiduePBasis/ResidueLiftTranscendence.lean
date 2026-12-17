import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.PIndependentCardinality
open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange IntermediateField

universe u

namespace ResidueTranscendenceDegree

section

theorem trdeg_adjoin_range_le {K L : Type u} [Field K] [Field L] [Algebra K L] {m : ℕ} (t : Fin m → L) :
    Algebra.trdeg K (adjoin K (Set.range t)) ≤ m := by
  set K0 := adjoin K (Set.range t) with hK0
  let t' : Fin m → K0 := fun i => ⟨t i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hE : adjoin K (Set.range t') = ⊤ := by
    apply IntermediateField.map_injective K0.val
    rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val, ← Set.range_comp]
    exact hK0.symm
  have : Algebra.IsAlgebraic (adjoin K (Set.range t')) K0 := ⟨fun x => by
    have hx : x ∈ adjoin K (Set.range t') := hE ▸ trivial
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : adjoin K (Set.range t'))⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range t')) K0 :=
    isAlgebraic_adjoin_iff_top.1 inferInstance
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range t')).trans ?_
  have := Cardinal.mk_range_le_lift (f := t')
  simpa [Cardinal.lift_uzero] using this

theorem trdeg_adjoin_eq_of_isIntegral {K L : Type u} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L)
    (S : Set L) (hS : ∀ x ∈ S, IsIntegral E x) : Algebra.trdeg K (adjoin E S) = Algebra.trdeg K E := by
  have : FaithfulSMul K E := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap K E).injective
  have : FaithfulSMul E (adjoin E S) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap E (adjoin E S)).injective
  have h3 : Algebra.trdeg K E + Algebra.trdeg E (adjoin E S) = Algebra.trdeg K (adjoin E S) :=
    trdeg_add_eq K E
  have h4 : Algebra.trdeg E (adjoin E S) = 0 := by
    have := isAlgebraic_adjoin hS
    exact trdeg_eq_zero_iff.2 inferInstance
  rw [← h3, h4, add_zero]

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_eval_lt_one {σ : Type*} (P : MvPolynomial σ Ω) (x : σ → Ω) (hx : ∀ i, w (x i) ≤ 1)
    (hP : ∀ m, w (P.coeff m) < 1) : w (MvPolynomial.eval x P) < 1 := by
  rw [MvPolynomial.eval_eq]
  apply Valuation.map_sum_lt w one_ne_zero
  intro m _
  rw [map_mul, map_prod]
  have hprod : ∏ i ∈ m.support, w (x i ^ m i) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => by positivity) fun i _ => by
      rw [map_pow]; exact pow_le_one₀ (by positivity) (hx i)
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hprod) (hP m)

theorem valuation_eval_sub_eval_lt_one {σ : Type*} (P Q : MvPolynomial σ Ω) (x : σ → Ω) (hx : ∀ i, w (x i) ≤ 1)
    (hPQ : ∀ m, w (P.coeff m - Q.coeff m) < 1) : w (MvPolynomial.eval x P - MvPolynomial.eval x Q) < 1 := by
  rw [← map_sub]
  exact valuation_eval_lt_one w _ x hx fun m => by rw [MvPolynomial.coeff_sub]; exact hPQ m

open Classical in
theorem coeff_sum_monomial_support {σ R R' : Type*} [CommSemiring R] [CommSemiring R'] (Q : MvPolynomial σ R') (g : R' → R)
    (m : σ →₀ ℕ) : (∑ n ∈ Q.support, MvPolynomial.monomial n (g (Q.coeff n))).coeff m =
      if m ∈ Q.support then g (Q.coeff m) else 0 := by
  rw [MvPolynomial.coeff_sum]; simp

variable (A : Subring Ω) (κ' : Subfield Ω) (ι₀ : A →+* κ')

theorem exists_lift_coeff_sub_lt_one (hsurj : Function.Surjective ι₀) (hmove : ∀ y, w (((ι₀ y : κ') : Ω) - y) < 1)
    (hκ' : ∀ z : κ', z ≠ 0 → w (z : Ω) = 1) {σ : Type*} (Q : MvPolynomial σ κ') :
    ∃ P : MvPolynomial σ Ω, (∀ m, P.coeff m ∈ A) ∧ (Q ≠ 0 → ∃ m, w (P.coeff m) = 1) ∧
      ∀ m, w (P.coeff m - (Q.map (algebraMap κ' Ω)).coeff m) < 1 := by
  let g : κ' → Ω := fun c => ((Function.surjInv hsurj c : A) : Ω)
  have hg : ∀ c, w (g c - (c : Ω)) < 1 := fun c => by
    have := hmove (Function.surjInv hsurj c)
    rw [Function.surjInv_eq hsurj c, Valuation.map_sub_swap] at this
    exact this
  refine ⟨∑ n ∈ Q.support, MvPolynomial.monomial n (g (Q.coeff n)), fun m => ?_, fun hQ => ?_, fun m => ?_⟩
  · rw [coeff_sum_monomial_support]; split_ifs
    · exact (Function.surjInv hsurj _).2
    · exact A.zero_mem
  · obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hQ
    refine ⟨m, ?_⟩
    rw [coeff_sum_monomial_support, if_pos (MvPolynomial.mem_support_iff.2 hm)]
    have h1 := hκ' _ hm
    rw [← h1]
    exact Valuation.map_eq_of_sub_lt w (by rw [h1]; exact hg _)
  · rw [coeff_sum_monomial_support, MvPolynomial.coeff_map]
    split_ifs with h
    · exact hg _
    · rw [MvPolynomial.notMem_support_iff.1 h]; simp

theorem exists_ne_zero_coeff_sub_lt_one (hmove : ∀ y, w (((ι₀ y : κ') : Ω) - y) < 1) {σ : Type*} (P : MvPolynomial σ Ω)
    (hPA : ∀ m, P.coeff m ∈ A) (hP1 : ∃ m, w (P.coeff m) = 1) :
    ∃ Q : MvPolynomial σ κ', Q ≠ 0 ∧ ∀ m, w (P.coeff m - (Q.map (algebraMap κ' Ω)).coeff m) < 1 := by
  classical
  let g : Ω → κ' := fun x => if h : x ∈ A then ι₀ ⟨x, h⟩ else 0
  have hg : ∀ x ∈ A, w (x - (g x : Ω)) < 1 := fun x hx => by
    simp only [g, dif_pos hx]
    rw [Valuation.map_sub_swap]; exact hmove _
  refine ⟨∑ n ∈ P.support, MvPolynomial.monomial n (g (P.coeff n)), ?_, fun m => ?_⟩
  · obtain ⟨m, hm⟩ := hP1
    intro h0
    have hc := congrArg (MvPolynomial.coeff m) h0
    have hne : P.coeff m ≠ 0 := fun h => by rw [h, map_zero] at hm; exact zero_ne_one hm
    rw [coeff_sum_monomial_support, if_pos (MvPolynomial.mem_support_iff.2 hne), MvPolynomial.coeff_zero_apply] at hc
    have := hg _ (hPA m)
    rw [hc, ZeroMemClass.coe_zero, sub_zero, hm] at this
    exact lt_irrefl _ this
  · rw [MvPolynomial.coeff_map, coeff_sum_monomial_support]
    split_ifs with h
    · exact hg _ (hPA m)
    · rw [MvPolynomial.notMem_support_iff.1 h]; simp

end

end ResidueTranscendenceDegree

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange
