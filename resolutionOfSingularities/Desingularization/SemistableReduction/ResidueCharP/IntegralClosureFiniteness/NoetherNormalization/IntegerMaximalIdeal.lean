import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

def integerMaximalIdeal {C : Type u} [Field C] (vC : Valuation C ℝ≥0) : Ideal vC.integer where
  carrier := {x | vC (x : C) < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (vC.map_add _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    change vC ((c : C) * (x : C)) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul' c.2 le_rfl) (by rw [one_mul]; exact hx)

theorem mem_integerMaximalIdeal_iff {C : Type u} [Field C] (vC : Valuation C ℝ≥0) (x : vC.integer) :
    x ∈ integerMaximalIdeal vC ↔ vC (x : C) < 1 := Iff.rfl

theorem integerMaximalIdeal_isMaximal {C : Type u} [Field C] (vC : Valuation C ℝ≥0) : (integerMaximalIdeal vC).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x _ hx hxJ => ?_⟩
  · have h' : vC ((1 : vC.integer) : C) < 1 := h
    simp at h'
  · have h1 : vC (x : C) = 1 := le_antisymm x.2 (not_lt.mp hx)
    have hinv : vC (x : C)⁻¹ ≤ 1 := by rw [map_inv₀, h1, inv_one]
    have hx0 : (x : C) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have e : (1 : vC.integer) = ⟨(x : C)⁻¹, hinv⟩ * x := Subtype.ext (by simp [hx0])
    rw [e]; exact J.mul_mem_left _ hxJ

theorem isIntegral_integer_subalgebra_of_isIntegralElem {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K]
    {R : Type*} [CommRing R] (h : R →+* K) (S : Subalgebra vC.integer K) (hS : ∀ r, h r ∈ S) {x : K}
    (hx : h.IsIntegralElem x) : IsIntegral S x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (h.codRestrict S hS), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem isIntegral_of_le {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K]
    {S T : Subalgebra vC.integer K} (h : S ≤ T) {x : K} (hx : IsIntegral S x) : IsIntegral T x :=
  isIntegral_integer_subalgebra_of_isIntegralElem (algebraMap S K) T (fun r => h r.2) hx

theorem coe_aeval_eq_aeval_map_subtype {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K]
    (A : Subalgebra vC.integer K) {n : ℕ} (t : Fin n → A) (Q : MvPolynomial (Fin n) vC.integer) :
    ((MvPolynomial.aeval t Q : A) : K)
      = MvPolynomial.aeval (fun i => (t i : K)) (MvPolynomial.map vC.integer.subtype Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, MvPolynomial.map_C]; rfl
  | add p q hp hq => simp only [map_add, Subalgebra.coe_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, Subalgebra.coe_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X]

theorem coe_aeval_mem_polynomialRing {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K]
    (A : Subalgebra vC.integer K) {n : ℕ} (t : Fin n → A) (Q : MvPolynomial (Fin n) vC.integer) :
    ((MvPolynomial.aeval t Q : A) : K) ∈ polynomialRing vC (fun i => (t i : K)) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; exact (polynomialRing vC (fun i => (t i : K))).algebraMap_mem a
  | add p q hp hq => simp only [map_add, Subalgebra.coe_add]; exact add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul, Subalgebra.coe_mul, MvPolynomial.aeval_X]
    exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem algebraicIndependent_of_coeff_mem_integerMaximalIdeal {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K]
    (A : Subalgebra vC.integer K) {n : ℕ} (t : Fin n → A)
    (h : ∀ Q : MvPolynomial (Fin n) vC.integer,
      MvPolynomial.aeval t Q ∈ (integerMaximalIdeal vC).map (algebraMap vC.integer A) → ∀ d, Q.coeff d ∈ integerMaximalIdeal vC) :
    AlgebraicIndependent C (fun i => (t i : K)) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hp0
  have hne : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he; exact hp0 (MvPolynomial.support_eq_empty.mp he)
  obtain ⟨d0, hd0, hmax⟩ := Finset.exists_max_image p.support (fun d => vC (p.coeff d)) hne
  have hc : p.coeff d0 ≠ 0 := MvPolynomial.mem_support_iff.mp hd0
  have hvc : vC (p.coeff d0) ≠ 0 := (Valuation.ne_zero_iff vC).mpr hc
  have hle : ∀ d, vC ((p.coeff d0)⁻¹ * p.coeff d) ≤ 1 := by
    intro d
    rw [map_mul, map_inv₀]
    by_cases hd : d ∈ p.support
    · rw [inv_mul_le_iff₀ (zero_lt_iff.mpr hvc), mul_one]; exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, mul_zero]; exact zero_le'
  obtain ⟨Q, hQ⟩ : MvPolynomial.C (p.coeff d0)⁻¹ * p ∈
      Set.range (MvPolynomial.map (σ := Fin n) vC.integer.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hcm
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hcm
    rw [MvPolynomial.coeff_C_mul]
    exact ⟨⟨_, hle d⟩, rfl⟩
  have h0 : MvPolynomial.aeval t Q = 0 := by
    apply Subtype.ext
    rw [coe_aeval_eq_aeval_map_subtype, hQ, map_mul, hp, mul_zero]; rfl
  have h1 := h Q (by rw [h0]; exact zero_mem _) d0
  rw [mem_integerMaximalIdeal_iff] at h1
  have h2 : ((Q.coeff d0 : vC.integer) : C) = 1 := by
    have := congrArg (MvPolynomial.coeff d0) hQ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc] at this
    exact this
  rw [h2, map_one] at h1
  exact lt_irrefl _ h1

theorem exists_mul_mem_of_mem_adjoin_field {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K]
    (A : Subalgebra vC.integer K) (y : K) (hy : y ∈ Algebra.adjoin C (A : Set K)) :
    ∃ c : vC.integer, c ≠ 0 ∧ algebraMap vC.integer K c * y ∈ A := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact hx⟩
  | algebraMap r =>
    by_cases hr : vC r ≤ 1
    · exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact A.algebraMap_mem ⟨r, hr⟩⟩
    · have hr0 : r ≠ 0 := by
        intro h0; apply hr; rw [h0, map_zero]; exact zero_le'
      have hinv : vC r⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.mp hr).le
      refine ⟨⟨r⁻¹, hinv⟩, fun h0 => inv_ne_zero hr0 (congrArg Subtype.val h0), ?_⟩
      have : algebraMap vC.integer K ⟨r⁻¹, hinv⟩ * algebraMap C K r = 1 := by
        change algebraMap C K r⁻¹ * algebraMap C K r = 1
        rw [← map_mul, inv_mul_cancel₀ hr0, map_one]
      rw [this]; exact one_mem _
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have : algebraMap vC.integer K (c * d) * (x + y)
        = algebraMap vC.integer K d * (algebraMap vC.integer K c * x)
          + algebraMap vC.integer K c * (algebraMap vC.integer K d * y) := by
      rw [map_mul]; ring
    rw [this]
    exact add_mem (mul_mem (A.algebraMap_mem d) hcx) (mul_mem (A.algebraMap_mem c) hdy)
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have : algebraMap vC.integer K (c * d) * (x * y)
        = (algebraMap vC.integer K c * x) * (algebraMap vC.integer K d * y) := by
      rw [map_mul]; ring
    rw [this]
    exact mul_mem hcx hdy

theorem map_integerMaximalIdeal_le_of_mem {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K]
    (A : Subalgebra vC.integer K) (P : Ideal A) (hP : P.IsPrime) (c : vC.integer) (hc : c ≠ 0)
    (hcp : algebraMap vC.integer A c ∈ P) : (integerMaximalIdeal vC).map (algebraMap vC.integer A) ≤ P := by
  rw [Ideal.map_le_iff_le_comap]
  intro d hd
  rw [mem_integerMaximalIdeal_iff] at hd
  have hc' : (c : C) ≠ 0 := fun h0 => hc (Subtype.ext h0)
  have hc0 : 0 < vC (c : C) := zero_lt_iff.mpr ((Valuation.ne_zero_iff vC).mpr hc')
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hc0 hd
  have he : vC ((d : C) ^ n / (c : C)) ≤ 1 := by
    rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hn.le zero_le'
  have e1 : d ^ n = c * ⟨(d : C) ^ n / (c : C), he⟩ := Subtype.ext (by
    change (d : C) ^ n = (c : C) * ((d : C) ^ n / (c : C))
    field_simp)
  have h2 : algebraMap vC.integer A (d ^ n) ∈ P := by
    rw [e1, map_mul]; exact P.mul_mem_right _ hcp
  rw [map_pow] at h2
  exact hP.mem_of_pow_mem n h2

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
