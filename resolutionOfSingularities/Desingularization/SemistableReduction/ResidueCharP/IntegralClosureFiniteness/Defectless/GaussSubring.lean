import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.Defectless.IntegralityCriterion
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness.GaussValuation

theorem isUnitIn_one {K : Type*} [Field K] (O : Subring K) : IsUnitIn O (1 : K) := ⟨O.one_mem, by rw [inv_one]; exact O.one_mem, one_ne_zero⟩

theorem isUnitIn_mul {K : Type*} [Field K] {O : Subring K} {a b : K} (ha : IsUnitIn O a) (hb : IsUnitIn O b) : IsUnitIn O (a * b) :=
  ⟨O.mul_mem ha.1 hb.1, by rw [mul_inv]; exact O.mul_mem ha.2.1 hb.2.1, mul_ne_zero ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {K : Type*} [Field K] {O : Subring K} {a : K} (ha : IsUnitIn O a) : IsUnitIn O a⁻¹ :=
  ⟨ha.2.1, by rw [inv_inv]; exact ha.1, inv_ne_zero ha.2.2⟩

theorem isUnit_of_isUnitIn {K : Type*} [Field K] {O : Subring K} (a : O) (h : IsUnitIn O (a : K)) : IsUnit a :=
  isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, h.2.1⟩, Subtype.ext (mul_inv_cancel₀ h.2.2)⟩

section
variable {C : Type u} [Field C] (vC : Valuation C ℝ≥0)

def integerMaximalIdeal : Ideal vC.integer where
  carrier := {a | vC (a : C) < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (vC.map_add _ _) (max_lt ha hb)
  zero_mem' := by
    show vC ((0 : vC.integer) : C) < 1
    simp
  smul_mem' := fun c y hy => by
    show vC ((c * y : vC.integer) : C) < 1
    rw [MulMemClass.coe_mul, map_mul, mul_comm]
    exact mul_lt_one_of_lt_of_le hy c.2

instance instIsPrimeIntegerMaximalIdeal : (integerMaximalIdeal vC).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro h
    have h0 : (1 : vC.integer) ∈ integerMaximalIdeal vC := h ▸ Submodule.mem_top
    have h1 : vC ((1 : vC.integer) : C) < 1 := h0
    simp at h1
  · intro x y hxy
    by_contra hcon
    push Not at hcon
    have hx : 1 ≤ vC (x : C) := not_lt.mp hcon.1
    have hy : 1 ≤ vC (y : C) := not_lt.mp hcon.2
    have h1 : vC ((x * y : vC.integer) : C) < 1 := hxy
    rw [MulMemClass.coe_mul, map_mul] at h1
    exact absurd (one_le_mul hx hy) (not_le.mpr h1)

noncomputable def reductionModMaximalIdeal (n : ℕ) : MvPolynomial (Fin n) vC.integer →+* MvPolynomial (Fin n) (vC.integer ⧸ integerMaximalIdeal vC) :=
  MvPolynomial.map (Ideal.Quotient.mk (integerMaximalIdeal vC))

def IsPrimitive {n : ℕ} (Q : MvPolynomial (Fin n) vC.integer) : Prop := reductionModMaximalIdeal vC n Q ≠ 0

theorem isPrimitive_iff_exists_valuation_coeff_eq_one {n : ℕ} (Q : MvPolynomial (Fin n) vC.integer) : IsPrimitive vC Q ↔ ∃ d, vC ((Q.coeff d : vC.integer) : C) = 1 := by
  unfold IsPrimitive reductionModMaximalIdeal
  rw [MvPolynomial.ne_zero_iff]
  refine exists_congr fun d => ?_
  rw [MvPolynomial.coeff_map, Ne, Ideal.Quotient.eq_zero_iff_mem]
  show ¬ (vC ((Q.coeff d : vC.integer) : C) < 1) ↔ _
  rw [not_lt]
  exact ⟨fun h => le_antisymm (Q.coeff d).2 h, fun h => h.ge⟩

theorem isPrimitive_mul {n : ℕ} {Q1 Q2 : MvPolynomial (Fin n) vC.integer} (h1 : IsPrimitive vC Q1) (h2 : IsPrimitive vC Q2) :
    IsPrimitive vC (Q1 * Q2) := by
  unfold IsPrimitive at *
  rw [map_mul]
  exact mul_ne_zero h1 h2

theorem isPrimitive_one {n : ℕ} : IsPrimitive vC (1 : MvPolynomial (Fin n) vC.integer) := by
  unfold IsPrimitive
  rw [map_one]
  exact one_ne_zero

theorem ne_zero_of_isPrimitive {n : ℕ} {Q : MvPolynomial (Fin n) vC.integer} (h : IsPrimitive vC Q) : Q ≠ 0 := by
  rintro rfl
  exact h (map_zero _)

theorem exists_map_eq_of_valuation_coeff_le_one {n : ℕ} (P : MvPolynomial (Fin n) C) (h : ∀ d, vC (P.coeff d) ≤ 1) :
    ∃ P' : MvPolynomial (Fin n) vC.integer, MvPolynomial.map (algebraMap vC.integer C) P' = P := by
  have h1 : P ∈ Set.range (MvPolynomial.map (algebraMap vC.integer C)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨d, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp (Finset.mem_coe.mp hc)
    exact ⟨⟨_, h d⟩, rfl⟩
  exact h1

theorem exists_eq_C_mul_map_of_isPrimitive {n : ℕ} (P : MvPolynomial (Fin n) C) (hP : P ≠ 0) :
    ∃ c : C, c ≠ 0 ∧ ∃ Q' : MvPolynomial (Fin n) vC.integer, IsPrimitive vC Q' ∧
      P = MvPolynomial.C c * MvPolynomial.map (algebraMap vC.integer C) Q' := by
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image P.support (fun d => vC (P.coeff d))
    (MvPolynomial.support_nonempty.mpr hP)
  obtain ⟨c, hcd⟩ : ∃ c, c = P.coeff d := ⟨_, rfl⟩
  have hc : c ≠ 0 := hcd ▸ MvPolynomial.mem_support_iff.mp hd
  have hall : ∀ e, vC (P.coeff e) ≤ vC c := by
    intro e
    by_cases he : e ∈ P.support
    · rw [hcd]; exact hmax e he
    · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]; exact zero_le
  obtain ⟨Q', hQ'⟩ := exists_map_eq_of_valuation_coeff_le_one vC (MvPolynomial.C c⁻¹ * P) (fun e => by
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hall e) zero_le)
  refine ⟨c, hc, Q', (isPrimitive_iff_exists_valuation_coeff_eq_one _ _).mpr ⟨d, ?_⟩, ?_⟩
  · have h1 : ((Q'.coeff d : vC.integer) : C) = c⁻¹ * c := by
      have h2 := congrArg (MvPolynomial.coeff d) hQ'
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, ← hcd] at h2
      exact h2
    rw [h1, inv_mul_cancel₀ hc, map_one]
  · rw [hQ', ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]

end

section
variable {C : Type u} [Field C] (vC : Valuation C ℝ≥0) {K : Type u} [Field K] [Algebra C K] {n : ℕ} (t : Fin n → K)

noncomputable abbrev gaussSubring : Subring K := (gaussRing vC t).toSubring

theorem aeval_map_algebraMap_integer (P' : MvPolynomial (Fin n) vC.integer) :
    MvPolynomial.aeval t (MvPolynomial.map (algebraMap vC.integer C) P') = MvPolynomial.aeval t P' :=
  MvPolynomial.aeval_map_algebraMap C t P'

theorem aeval_mem_gaussRing (P' : MvPolynomial (Fin n) vC.integer) : MvPolynomial.aeval t P' ∈ gaussRing vC t := by
  have h1 : MvPolynomial.aeval t P' ∈ Algebra.adjoin vC.integer (Set.range t) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P', rfl⟩
  exact Algebra.adjoin_mono Set.subset_union_left h1

theorem hasGaussNormOne_map_of_isPrimitive (Q' : MvPolynomial (Fin n) vC.integer) (h : IsPrimitive vC Q') :
    HasGaussNormOne vC (MvPolynomial.map (algebraMap vC.integer C) Q') := by
  refine ⟨fun d => by rw [MvPolynomial.coeff_map]; exact (Q'.coeff d).2, ?_⟩
  obtain ⟨d, hd⟩ := (isPrimitive_iff_exists_valuation_coeff_eq_one vC Q').mp h
  exact ⟨d, by rw [MvPolynomial.coeff_map]; exact hd⟩

theorem inv_aeval_mem_gaussRing_of_isPrimitive (Q' : MvPolynomial (Fin n) vC.integer) (h : IsPrimitive vC Q') :
    (MvPolynomial.aeval t Q' : K)⁻¹ ∈ gaussRing vC t :=
  Algebra.subset_adjoin (Or.inr ⟨_, hasGaussNormOne_map_of_isPrimitive vC Q' h, by rw [aeval_map_algebraMap_integer]⟩)

variable {t}

theorem aeval_ne_zero_of_ne_zero (ht : AlgebraicIndependent C t) (Q' : MvPolynomial (Fin n) vC.integer) (h : Q' ≠ 0) :
    (MvPolynomial.aeval t Q' : K) ≠ 0 := by
  rw [← aeval_map_algebraMap_integer]
  intro h0
  have h1 := ht.eq_zero_of_aeval_eq_zero _ h0
  exact h (MvPolynomial.map_injective _ (fun a b hab => Subtype.ext hab) (by rw [h1, map_zero]))

theorem isUnitIn_aeval_of_isPrimitive (ht : AlgebraicIndependent C t) (Q' : MvPolynomial (Fin n) vC.integer) (h : IsPrimitive vC Q') :
    IsUnitIn (gaussSubring vC t) (MvPolynomial.aeval t Q' : K) :=
  ⟨aeval_mem_gaussRing vC t Q', inv_aeval_mem_gaussRing_of_isPrimitive vC t Q' h, aeval_ne_zero_of_ne_zero vC ht Q' (ne_zero_of_isPrimitive vC h)⟩

theorem exists_eq_aeval_div_aeval_of_mem_gaussRing (ht : AlgebraicIndependent C t) (y : K) (hy : y ∈ gaussRing vC t) :
    ∃ P Q : MvPolynomial (Fin n) vC.integer, IsPrimitive vC Q ∧ y = MvPolynomial.aeval t P / MvPolynomial.aeval t Q := by
  unfold gaussRing at hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩ | ⟨Q, hQ, rfl⟩
    · exact ⟨MvPolynomial.X i, 1, isPrimitive_one vC, by simp⟩
    · obtain ⟨Q', rfl⟩ := exists_map_eq_of_valuation_coeff_le_one vC Q hQ.1
      refine ⟨1, Q', ?_, by rw [aeval_map_algebraMap_integer, map_one, one_div]⟩
      obtain ⟨d, hd⟩ := hQ.2
      rw [MvPolynomial.coeff_map] at hd
      exact (isPrimitive_iff_exists_valuation_coeff_eq_one vC Q').mpr ⟨d, hd⟩
  | algebraMap r => exact ⟨MvPolynomial.C r, 1, isPrimitive_one vC, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨P1, Q1, h1, rfl⟩ := hy
    obtain ⟨P2, Q2, h2, rfl⟩ := hz
    refine ⟨P1 * Q2 + P2 * Q1, Q1 * Q2, isPrimitive_mul vC h1 h2, ?_⟩
    have e1 := aeval_ne_zero_of_ne_zero vC ht Q1 (ne_zero_of_isPrimitive vC h1)
    have e2 := aeval_ne_zero_of_ne_zero vC ht Q2 (ne_zero_of_isPrimitive vC h2)
    simp only [map_add, map_mul]
    field_simp
  | mul y z _ _ hy hz =>
    obtain ⟨P1, Q1, h1, rfl⟩ := hy
    obtain ⟨P2, Q2, h2, rfl⟩ := hz
    exact ⟨P1 * P2, Q1 * Q2, isPrimitive_mul vC h1 h2, by simp only [map_mul]; rw [div_mul_div_comm]⟩

theorem algebraMap_mem_gaussRing_of_valuation_le_one (c : C) (h : vC c ≤ 1) : algebraMap C K c ∈ gaussRing vC t :=
  (gaussRing vC t).algebraMap_mem (⟨c, h⟩ : vC.integer)

theorem valuation_le_one_of_algebraMap_mem_gaussRing (ht : AlgebraicIndependent C t) (c : C) (hc : algebraMap C K c ∈ gaussRing vC t) : vC c ≤ 1 := by
  obtain ⟨P, Q, hQ, h⟩ := exists_eq_aeval_div_aeval_of_mem_gaussRing vC ht _ hc
  have hQ0 := aeval_ne_zero_of_ne_zero vC ht Q (ne_zero_of_isPrimitive vC hQ)
  have h1 : MvPolynomial.aeval t (MvPolynomial.C c * MvPolynomial.map (algebraMap vC.integer C) Q) =
      MvPolynomial.aeval t (MvPolynomial.map (algebraMap vC.integer C) P) := by
    rw [map_mul, MvPolynomial.aeval_C, aeval_map_algebraMap_integer, aeval_map_algebraMap_integer, h]
    field_simp
  have h2 := ht h1
  obtain ⟨d, hd⟩ := (isPrimitive_iff_exists_valuation_coeff_eq_one vC Q).mp hQ
  have h3 : c * ((Q.coeff d : vC.integer) : C) = ((P.coeff d : vC.integer) : C) := by
    have h4 := congrArg (MvPolynomial.coeff d) h2
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_map] at h4
    exact h4
  have h5 : vC c = vC ((P.coeff d : vC.integer) : C) := by rw [← h3, map_mul, hd, mul_one]
  rw [h5]
  exact (P.coeff d).2

theorem exists_aeval_eq_algebraMap_mul_isUnitIn (ht : AlgebraicIndependent C t) (P : MvPolynomial (Fin n) C) :
    ∃ c : C, ∃ u : K, IsUnitIn (gaussSubring vC t) u ∧ MvPolynomial.aeval t P = algebraMap C K c * u := by
  by_cases hP : P = 0
  · exact ⟨0, 1, isUnitIn_one _, by simp [hP]⟩
  · obtain ⟨c, _, Q', hQ, rfl⟩ := exists_eq_C_mul_map_of_isPrimitive vC P hP
    exact ⟨c, MvPolynomial.aeval t Q', isUnitIn_aeval_of_isPrimitive vC ht Q' hQ, by rw [map_mul, MvPolynomial.aeval_C, aeval_map_algebraMap_integer]⟩

theorem exists_aeval_div_aeval_eq_algebraMap_mul_isUnitIn (ht : AlgebraicIndependent C t) (P Q : MvPolynomial (Fin n) C) :
    ∃ c : C, ∃ u : K, IsUnitIn (gaussSubring vC t) u ∧ MvPolynomial.aeval t P / MvPolynomial.aeval t Q = algebraMap C K c * u := by
  obtain ⟨c1, u1, hu1, h1⟩ := exists_aeval_eq_algebraMap_mul_isUnitIn vC ht P
  obtain ⟨c2, u2, hu2, h2⟩ := exists_aeval_eq_algebraMap_mul_isUnitIn vC ht Q
  exact ⟨c1 / c2, u1 * u2⁻¹, isUnitIn_mul hu1 (isUnitIn_inv hu2), by
    rw [h1, h2, map_div₀, mul_div_mul_comm, div_eq_mul_inv u1]⟩

theorem exists_eq_algebraMap_mul_isUnitIn_of_mem_gaussRing (ht : AlgebraicIndependent C t) (y : K) (hy : y ∈ gaussRing vC t) :
    ∃ c : C, ∃ u : K, IsUnitIn (gaussSubring vC t) u ∧ y = algebraMap C K c * u := by
  obtain ⟨P, Q, _, rfl⟩ := exists_eq_aeval_div_aeval_of_mem_gaussRing vC ht y hy
  rw [← aeval_map_algebraMap_integer, ← aeval_map_algebraMap_integer vC t Q]
  exact exists_aeval_div_aeval_eq_algebraMap_mul_isUnitIn vC ht _ _

theorem gaussSubring_isLocalRing (ht : AlgebraicIndependent C t) : IsLocalRing (gaussSubring vC t) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  obtain ⟨P, Q, hQ, h⟩ := exists_eq_aeval_div_aeval_of_mem_gaussRing vC ht a.1 a.2
  have hQ0 := aeval_ne_zero_of_ne_zero vC ht Q (ne_zero_of_isPrimitive vC hQ)
  by_cases hP : IsPrimitive vC P
  · left
    apply isUnit_of_isUnitIn
    rw [h, div_eq_mul_inv]
    exact isUnitIn_mul (isUnitIn_aeval_of_isPrimitive vC ht P hP) (isUnitIn_inv (isUnitIn_aeval_of_isPrimitive vC ht Q hQ))
  · right
    have hPQ : IsPrimitive vC (Q - P) := by
      unfold IsPrimitive at *
      push Not at hP
      rw [map_sub, hP, sub_zero]
      exact hQ
    apply isUnit_of_isUnitIn
    have h1 : ((1 - a : gaussSubring vC t) : K) = MvPolynomial.aeval t (Q - P) * (MvPolynomial.aeval t Q : K)⁻¹ := by
      rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one, h, map_sub]
      field_simp
    rw [h1]
    exact isUnitIn_mul (isUnitIn_aeval_of_isPrimitive vC ht _ hPQ) (isUnitIn_inv (isUnitIn_aeval_of_isPrimitive vC ht Q hQ))

theorem gaussSubring_hasUnitLinearRelation (ht : IsTranscendenceBasis C t) (hK : Algebra.EssFiniteType C K) : ∃ N, HasUnitLinearRelation (gaussSubring vC t) N := by
  classical
  let F := IntermediateField.adjoin C (Set.range t)
  have i1 : Algebra.IsAlgebraic F K := ht.isAlgebraic_field
  have i2 : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp C F K
  have i3 : Module.Finite F K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  refine ⟨Module.finrank F K, fun e => ?_⟩
  have hdep : ¬ LinearIndependent F e := fun h => by
    have h1 := h.fintype_card_le_finrank
    simp at h1
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨gg, hsum, i0, hi0⟩ := hdep
  have hcu : ∀ i, ∃ c : C, ∃ u : K, IsUnitIn (gaussSubring vC t) u ∧ ((gg i : F) : K) = algebraMap C K c * u := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff C t _).mp (gg i).2
    rw [hrs]
    exact exists_aeval_div_aeval_eq_algebraMap_mul_isUnitIn vC ht.1 r s
  choose c u hu hcu using hcu
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => vC (c i)) ⟨i0, Finset.mem_univ _⟩
  have hci0 : c i0 ≠ 0 := by
    intro h
    apply hi0
    have h1 := hcu i0
    rw [h, map_zero, zero_mul] at h1
    exact Subtype.ext h1
  have hcj : c j ≠ 0 := by
    intro h
    have h1 := hj i0 (Finset.mem_univ _)
    simp only [h, map_zero] at h1
    exact hci0 (vC.zero_iff.mp (le_antisymm h1 zero_le))
  refine ⟨fun i => algebraMap C K (c i / c j) * u i, ?_, ⟨j, ?_⟩, ?_⟩
  · intro i
    refine (gaussSubring vC t).mul_mem (algebraMap_mem_gaussRing_of_valuation_le_one vC _ ?_) (hu i).1
    rw [map_div₀]
    exact div_le_one_of_le₀ (hj i (Finset.mem_univ _)) zero_le
  · simp only [div_self hcj, map_one, one_mul]
    exact hu j
  · have h1 : ∑ i, algebraMap C K (c i / c j) * u i * e i = (algebraMap C K (c j))⁻¹ * ∑ i, gg i • e i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hcu i, map_div₀]
      ring
    rw [h1, hsum, mul_zero]

end

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness.GaussValuation
