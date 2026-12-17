import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.PBasisSpanAdjoin
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.LaurentMonomialUnits
open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem mem_of_isAffineModel {k : Type u} [Field k] [Algebra k Ω] {L : IntermediateField k Ω} {A : Subalgebra k Ω}
    (hA : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L A) {f : Ω} (hf : f ∈ A) : f ∈ L :=
  (hA.2.2 f).2 ⟨f, hf, 1, A.one_mem, by simp⟩

theorem valuation_le_one_of_mem_centerLocalization_of_le_one {k : Type u} [Field k] [Algebra k Ω] (A : Subalgebra k Ω) (hA : ∀ f ∈ A, w f ≤ 1) :
    ∀ f ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A, w f ≤ 1 := by
  rintro f ⟨g, hg, h, hh, hw, rfl⟩
  rw [map_div₀, hw, div_one]
  exact hA g hg

theorem mem_valuationClosure_of_forall_eq_add_pow_mul {X Y : Set Ω} (hY : ∀ y ∈ Y, w y ≤ 1) {ζ a : Ω} (hζ : w ζ < 1)
    (h : ∀ n : ℕ, ∃ c ∈ X, ∃ d ∈ valuationClosure w Y, a = c + ζ ^ n * d) : a ∈ valuationClosure w X := by
  apply mem_valuationClosure_of_forall_pow_approx w hζ
  intro n
  obtain ⟨c, hc, d, hd, rfl⟩ := h n
  refine ⟨c, hc, ?_⟩
  rw [add_sub_cancel_left, map_mul, map_pow]
  exact mul_le_of_le_one_right zero_le (valuation_le_one_of_mem_valuationClosure_of_le_one w hY hd)

theorem inv_mem_map_of_valuation_eq_one {κ : Subfield Ω} (L : IntermediateField κ Ω) (R : Subalgebra κ L) [IsLocalRing R]
    (hmax : ∀ x : R, x ∈ maximalIdeal R ↔ Desingularization.restrict w L x < 1) :
    ∀ a ∈ R.map L.val, w a = 1 → a⁻¹ ∈ R.map L.val := by
  intro a ha h1
  obtain ⟨r, hr, hra⟩ := ha
  have hn : (⟨r, hr⟩ : R) ∉ maximalIdeal R := by
    rw [hmax]
    simp only [not_lt]
    show 1 ≤ w (r : Ω)
    have : (r : Ω) = a := hra
    rw [this, h1]
  obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hn
  have hmul : ((((u : R) : L) : Ω)) * ((((u⁻¹ : Rˣ) : R) : L) : Ω) = 1 := by
    have h0 : ((u : R) * ((u⁻¹ : Rˣ) : R)) = 1 := Units.mul_inv u
    have h2 := congrArg (fun t : R => ((t : L) : Ω)) h0
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one] using h2
  have hu' : (((u : R) : L) : Ω) = a := by
    rw [hu]
    exact hra
  rw [hu'] at hmul
  rw [← eq_inv_of_mul_eq_one_right hmul]
  exact ⟨(((u⁻¹ : Rˣ) : R) : L), (((u⁻¹ : Rˣ) : R)).2, rfl⟩

end

section
variable {Ω : Type u} [Field Ω] {κ : Subfield Ω} (S : Subalgebra κ Ω) {r : ℕ} (X : Fin r → Ω)

def monomialSubmonoid (hX : ∀ i, X i ≠ 0) : Submonoid Ω where
  carrier := {b | b ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X b}
  mul_mem' := fun ha hb => ⟨mul_ne_zero ha.1 hb.1, isUnitMulLaurentMonomial_mul S X hX ha.2 hb.2⟩
  one_mem' := ⟨one_ne_zero, isUnitMulLaurentMonomial_one S X⟩

theorem isUnitMulLaurentMonomial_of_mem_submonoidClosure (hX : ∀ i, X i ≠ 0) {T : Set Ω} (hT : ∀ t ∈ T, t ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X t) {J : Ω}
    (hJ : J ∈ Submonoid.closure T) : J ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X J :=
  (Submonoid.closure_le (S := monomialSubmonoid S X hX)).2 hT hJ

theorem mem_of_mem_submonoidClosure {k' : Type u} [Field k'] [Algebra k' Ω] (P : Subalgebra k' Ω) {T : Set Ω} (hT : T ⊆ P) {J : Ω}
    (hJ : J ∈ Submonoid.closure T) : J ∈ P :=
  (Submonoid.closure_le (S := P.toSubmonoid)).2 hT hJ

theorem isUnitMulLaurentMonomial_prod (hX : ∀ i, X i ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → Ω)
    (hf : ∀ i ∈ s, f i ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X (f i)) : (∏ i ∈ s, f i) ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X (∏ i ∈ s, f i) :=
  (monomialSubmonoid S X hX).prod_mem hf

def HasMonomialDenominators (baseRing : Set Ω) (P : Set Ω) : Prop :=
  ∀ f ∈ P, ∃ b ∈ baseRing, b ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X b ∧ f * b ∈ baseRing

theorem hasMonomialDenominators_sup_adjoin (hX : ∀ i, X i ≠ 0) {k' : Type u} [Field k'] [Algebra k' Ω] (baseRing : Subalgebra k' Ω)
    {k : Type u} [Field k] [Algebra k Ω] (P : Subalgebra k Ω) (hP : HasMonomialDenominators S X baseRing P) (Q : Finset Ω) (e : Ω → Ω)
    (he : ∀ q ∈ Q, e q ∈ P ∧ e q * q ∈ P ∧ e q ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X (e q)) :
    HasMonomialDenominators S X baseRing (P ⊔ Algebra.adjoin k (Q : Set Ω) : Subalgebra k Ω) := by
  intro f hf
  obtain ⟨n, hn⟩ := exists_pow_prod_mul_mem_of_mem_sup_adjoin P Q e (fun q hq => ⟨(he q hq).1, (he q hq).2.1⟩) f hf
  have hE := isUnitMulLaurentMonomial_prod S X hX Q e (fun q hq => ⟨(he q hq).2.2.1, (he q hq).2.2.2⟩)
  have hEn : (∏ q ∈ Q, e q) ^ n ∈ P := P.pow_mem (P.prod_mem fun q hq => (he q hq).1) n
  obtain ⟨b₁, hb₁, hb₁0, hb₁m, hfb₁⟩ := hP _ hn
  obtain ⟨b₂, hb₂, hb₂0, hb₂m, hEb₂⟩ := hP _ hEn
  refine ⟨(∏ q ∈ Q, e q) ^ n * b₂ * b₁, baseRing.mul_mem hEb₂ hb₁, ?_, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hE.1) hb₂0) hb₁0
  · exact isUnitMulLaurentMonomial_mul S X hX (isUnitMulLaurentMonomial_mul S X hX (isUnitMulLaurentMonomial_pow S X hX hE.2 n) hb₂m) hb₁m
  · have : f * ((∏ q ∈ Q, e q) ^ n * b₂ * b₁) = ((∏ q ∈ Q, e q) ^ n * f * b₁) * b₂ := by ring
    rw [this]
    exact baseRing.mul_mem hfb₁ hb₂

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
