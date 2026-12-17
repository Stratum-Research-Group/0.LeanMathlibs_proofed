import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.GaussRings.IntegralityAndSpans
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.GaussRings.GaussRing
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
open MvPolynomial
open IntermediateField.algebraAdjoinAdjoin

section
variable {C : Type u} [Field C] (vC : Valuation C ℝ≥0) {n : ℕ} {K : Type u} [Field K] [Algebra C K] (t : Fin n → K)

noncomputable def gaussRingToAdjoin : gaussRing vC t →+* IntermediateField.adjoin C (Set.range t) :=
  (algebraMap (gaussRing vC t) K).codRestrict (IntermediateField.adjoin C (Set.range t)) (fun x => mem_fieldAdjoin_of_mem_gaussRing t x.2)

@[reducible] noncomputable def gaussRingAlgebraAdjoin : Algebra (gaussRing vC t) (IntermediateField.adjoin C (Set.range t)) :=
  (gaussRingToAdjoin vC t).toAlgebra

attribute [local instance] gaussRingAlgebraAdjoin

theorem isScalarTower_gaussRing_fieldAdjoin : IsScalarTower (gaussRing vC t) (IntermediateField.adjoin C (Set.range t)) K :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem faithfulSMul_gaussRing_fieldAdjoin : FaithfulSMul (gaussRing vC t) (IntermediateField.adjoin C (Set.range t)) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2
    (fun _ _ h => Subtype.ext (congrArg (fun z : IntermediateField.adjoin C (Set.range t) => (z : K)) h))

theorem isFractionRing_gaussRing_fieldAdjoin : IsFractionRing (gaussRing vC t) (IntermediateField.adjoin C (Set.range t)) := by
  have := faithfulSMul_gaussRing_fieldAdjoin vC t
  refine IsFractionRing.of_field _ _ (fun z => ?_)
  rcases mem_gaussRing_or_inv_mem_of_mem_fieldAdjoin (vC := vC) t z.2 with h | h
  · exact ⟨⟨z, h⟩, 1, by rw [map_one, div_one]; rfl⟩
  · refine ⟨1, ⟨(z : K)⁻¹, h⟩, ?_⟩
    have h1 : algebraMap (gaussRing vC t) (IntermediateField.adjoin C (Set.range t)) ⟨(z : K)⁻¹, h⟩ = z⁻¹ :=
      Subtype.ext rfl
    rw [map_one, h1, one_div, inv_inv]

theorem valuationRing_gaussRing : ValuationRing (gaussRing vC t) := by
  have := isFractionRing_gaussRing_fieldAdjoin vC t
  refine (ValuationRing.iff_isInteger_or_isInteger (gaussRing vC t) (IntermediateField.adjoin C (Set.range t))).2 (fun z => ?_)
  rcases mem_gaussRing_or_inv_mem_of_mem_fieldAdjoin (vC := vC) t z.2 with h | h
  · exact Or.inl ⟨⟨z, h⟩, rfl⟩
  · exact Or.inr ⟨⟨(z : K)⁻¹, h⟩, Subtype.ext rfl⟩

theorem isIntegrallyClosed_gaussRing : IsIntegrallyClosed (gaussRing vC t) := by
  have := valuationRing_gaussRing vC t
  have := isFractionRing_gaussRing_fieldAdjoin vC t
  exact isIntegrallyClosed_of_valuationRing (gaussRing vC t) (IntermediateField.adjoin C (Set.range t))

theorem isIntegrallyClosed_algebraAdjoin_of_algebraicIndependent (ht : AlgebraicIndependent C t) : IsIntegrallyClosed (Algebra.adjoin C (Set.range t)) :=
  IsIntegrallyClosed.of_equiv ht.aevalEquiv.toRingEquiv

theorem mem_algebraAdjoin_iff_exists_aeval (x : K) : x ∈ Algebra.adjoin C (Set.range t) ↔ ∃ Y : MvPolynomial (Fin n) C, aeval t Y = x := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  rfl

theorem mem_algebraAdjoin_of_mem_polynomialRing {x : K} (hx : x ∈ polynomialRing vC t) : x ∈ Algebra.adjoin C (Set.range t) := by
  obtain ⟨Q, rfl⟩ := (mem_polynomialRing_iff_exists_aeval t x).1 hx
  exact (mem_algebraAdjoin_iff_exists_aeval t _).2 ⟨mapIntegerToField vC n Q, aeval_mapIntegerToField t Q⟩

theorem isIntegral_polynomialRing_of_isIntegral_algebraAdjoin (ht : AlgebraicIndependent C t) {x : K}
    (h1 : IsIntegral (Algebra.adjoin C (Set.range t)) x) (h2 : IsIntegral (gaussRing vC t) x) :
    IsIntegral (polynomialRing vC t) x := by
  have i1 := isIntegrallyClosed_algebraAdjoin_of_algebraicIndependent t ht
  have i2 := isIntegrallyClosed_gaussRing vC t
  have i3 := isFractionRing_gaussRing_fieldAdjoin vC t
  have i4 := isScalarTower_gaussRing_fieldAdjoin vC t
  apply isIntegral_of_minpoly_coeff_mem (F := IntermediateField.adjoin C (Set.range t)) (polynomialRing vC t) h1.tower_top
  intro i
  obtain ⟨a, ha⟩ := exists_algebraMap_eq_minpoly_coeff_of_isIntegral (F := IntermediateField.adjoin C (Set.range t)) h1 i
  obtain ⟨b, hb⟩ := exists_algebraMap_eq_minpoly_coeff_of_isIntegral (F := IntermediateField.adjoin C (Set.range t)) h2 i
  obtain ⟨Y, hY⟩ := (mem_algebraAdjoin_iff_exists_aeval t _).1 a.2
  rw [← hb]
  exact mem_polynomialRing_of_mem_gaussRing_of_aeval_eq t ht b.2 Y (hY.trans (ha.trans hb.symm))

theorem isIntegral_algebraAdjoin_of_isIntegral_polynomialRing {x : K} (h : IsIntegral (polynomialRing vC t) x) : IsIntegral (Algebra.adjoin C (Set.range t)) x :=
  isIntegral_mono_subalgebra _ _ (fun _ hy => mem_algebraAdjoin_of_mem_polynomialRing vC t hy) h

theorem isIntegral_gaussRing_of_isIntegral_polynomialRing {x : K} (h : IsIntegral (polynomialRing vC t) x) : IsIntegral (gaussRing vC t) x :=
  isIntegral_mono_subalgebra _ _ (fun _ hy => polynomialRing_le_gaussRing t hy) h

theorem linearIndependent_fieldAdjoin_of_gaussRing (b : Finset K) (hli : ∀ g : K → gaussRing vC t, ∑ m ∈ b, g m • m = 0 → ∀ m ∈ b, g m = 0) :
    ∀ g : K → IntermediateField.adjoin C (Set.range t), ∑ m ∈ b, g m • m = 0 → ∀ m ∈ b, g m = 0 := by
  have i3 := isFractionRing_gaussRing_fieldAdjoin vC t
  have i4 := isScalarTower_gaussRing_fieldAdjoin vC t
  have h1 : LinearIndepOn (gaussRing vC t) (id : K → K) (b : Set K) := linearIndepOn_finset_iff.2 hli
  have h2 : LinearIndepOn (IntermediateField.adjoin C (Set.range t)) (id : K → K) (b : Set K) :=
    (LinearIndependent.iff_fractionRing (gaussRing vC t) (IntermediateField.adjoin C (Set.range t))).1 h1
  exact linearIndepOn_finset_iff.1 h2

theorem mul_mem_span_of_mem_subalgebra {O : Type*} [CommRing O] [Algebra O K] (A : Subalgebra O K) (s : Set K) {p w : K} (hp : p ∈ A)
    (hw : w ∈ Submodule.span A s) : p * w ∈ Submodule.span A s :=
  Submodule.smul_mem _ (⟨p, hp⟩ : A) hw

theorem aeval_ne_zero_of_mapIntegerToResidueField_ne_zero (ht : AlgebraicIndependent C t) (q : MvPolynomial (Fin n) vC.integer) (hq : mapIntegerToResidueField vC n q ≠ 0) :
    aeval t q ≠ 0 := by
  intro h
  rw [← aeval_mapIntegerToField] at h
  have h0 : mapIntegerToField vC n q = 0 := ht (by rw [h, map_zero])
  obtain ⟨d, hd⟩ := (mapIntegerToResidueField_ne_zero_iff q).1 hq
  rw [← coeff_mapIntegerToField, h0] at hd
  simp at hd

theorem exists_aeval_mul_mem_span_polynomialRing (s : Set K) {w : K} (hw : w ∈ Submodule.span (gaussRing vC t) s) :
    ∃ q : MvPolynomial (Fin n) vC.integer, mapIntegerToResidueField vC n q ≠ 0 ∧ aeval t q * w ∈ Submodule.span (polynomialRing vC t) s := by
  induction hw using Submodule.span_induction with
  | mem x h => exact ⟨1, by simp, by simpa using Submodule.subset_span h⟩
  | zero => exact ⟨1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨q₁, h₁, e₁⟩ := hx
    obtain ⟨q₂, h₂, e₂⟩ := hy
    refine ⟨q₁ * q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    have : aeval t (q₁ * q₂) * (x + y) = aeval t q₂ * (aeval t q₁ * x) + aeval t q₁ * (aeval t q₂ * y) := by
      rw [map_mul]; ring
    rw [this]
    exact add_mem (mul_mem_span_of_mem_subalgebra _ _ ((mem_polynomialRing_iff_exists_aeval t _).2 ⟨q₂, rfl⟩) e₁)
      (mul_mem_span_of_mem_subalgebra _ _ ((mem_polynomialRing_iff_exists_aeval t _).2 ⟨q₁, rfl⟩) e₂)
  | smul a x _ hx =>
    obtain ⟨q, h, e⟩ := hx
    obtain ⟨p', q', h', e'⟩ := exists_mul_aeval_eq_aeval_of_mem_gaussRing t a.2
    refine ⟨q' * q, by rw [map_mul]; exact mul_ne_zero h' h, ?_⟩
    have : aeval t (q' * q) * (a • x) = aeval t p' * (aeval t q * x) := by
      rw [map_mul, ← e', Subalgebra.smul_def, smul_eq_mul]; ring
    rw [this]
    exact mul_mem_span_of_mem_subalgebra _ _ ((mem_polynomialRing_iff_exists_aeval t _).2 ⟨p', rfl⟩) e

theorem mem_span_algebraAdjoin_of_mem_span_polynomialRing (s : Set K) {w : K} (hw : w ∈ Submodule.span (polynomialRing vC t) s) :
    w ∈ Submodule.span (Algebra.adjoin C (Set.range t)) s :=
  mem_span_of_forall_smul_eq_smul (fun r => ⟨⟨r, mem_algebraAdjoin_of_mem_polynomialRing vC t r.2⟩, fun _ => rfl⟩) s hw

theorem exists_aeval_mul_mem_span_algebraAdjoin_of_isIntegral (ht : AlgebraicIndependent C t) (s : Set K)
    (hs : ∀ x : K, IsIntegral (gaussRing vC t) x → x ∈ Submodule.span (gaussRing vC t) s) {z : K}
    (hz : IsIntegral (Algebra.adjoin C (Set.range t)) z) :
    ∃ G : MvPolynomial (Fin n) vC.integer, mapIntegerToResidueField vC n G ≠ 0 ∧
      aeval t G * z ∈ Submodule.span (Algebra.adjoin C (Set.range t)) s := by
  have i3 := isFractionRing_gaussRing_fieldAdjoin vC t
  have i4 := isScalarTower_gaussRing_fieldAdjoin vC t
  have a1 : IsAlgebraic (IntermediateField.adjoin C (Set.range t)) z := hz.tower_top.isAlgebraic
  have a2 : IsAlgebraic (gaussRing vC t) z :=
    (IsFractionRing.isAlgebraic_iff (gaussRing vC t) (IntermediateField.adjoin C (Set.range t)) K).2 a1
  obtain ⟨y, hy0, hy⟩ := a2.exists_integral_multiple
  obtain ⟨q, hq, e⟩ := exists_aeval_mul_mem_span_polynomialRing vC t s (hs _ hy)
  obtain ⟨p₀, q₀, hq₀, e₀⟩ := exists_mul_aeval_eq_aeval_of_mem_gaussRing t y.2
  have hy0' : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have e1 : aeval t (q * p₀) * z = aeval t q₀ * (aeval t q * (y • z)) := by
    rw [map_mul, ← e₀, Subalgebra.smul_def, smul_eq_mul]; ring
  have m1 : aeval t (q * p₀) * z ∈ Submodule.span (polynomialRing vC t) s := by
    rw [e1]; exact mul_mem_span_of_mem_subalgebra _ _ ((mem_polynomialRing_iff_exists_aeval t _).2 ⟨q₀, rfl⟩) e
  have hne : aeval t (q * p₀) ≠ 0 := by
    rw [map_mul, ← e₀]
    exact mul_ne_zero (aeval_ne_zero_of_mapIntegerToResidueField_ne_zero vC t ht q hq) (mul_ne_zero hy0' (aeval_ne_zero_of_mapIntegerToResidueField_ne_zero vC t ht q₀ hq₀))
  have hne' : mapIntegerToField vC n (q * p₀) ≠ 0 := by
    intro h; apply hne; rw [← aeval_mapIntegerToField, h, map_zero]
  obtain ⟨γ, G, hγ, hG, eG⟩ := exists_eq_C_mul_mapIntegerToField (vC := vC) _ hne'
  refine ⟨G, hG, ?_⟩
  have e2 : aeval t G * z = algebraMap C K γ⁻¹ * (aeval t (q * p₀) * z) := by
    rw [← aeval_mapIntegerToField t (q * p₀), eG, map_mul, MvPolynomial.aeval_C, aeval_mapIntegerToField, map_inv₀]
    have : algebraMap C K γ ≠ 0 := by simpa using hγ
    field_simp
  rw [e2]
  exact mul_mem_span_of_mem_subalgebra _ _ (Subalgebra.algebraMap_mem _ _) (mem_span_algebraAdjoin_of_mem_span_polynomialRing vC t s m1)

end

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
