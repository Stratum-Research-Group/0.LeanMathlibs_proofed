import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.NoetherNormalizationLift
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.IntegralityAfterScaling
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.IntegerMaximalIdeal
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.AdjoinFractionField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

theorem isIntegralElem_comp_apply {R A K : Type*} [CommRing R] [CommRing A] [CommRing K] (φ : R →+* A) (g : A →+* K) {y : A}
    (hy : φ.IsIntegralElem y) : (g.comp φ).IsIntegralElem (g y) := by
  obtain ⟨p, hp, hpy⟩ := hy
  exact ⟨p, hp, by rw [← Polynomial.hom_eval₂, hpy, map_zero]⟩

theorem exists_finset_denominator_not_mem_of_map_le {C : Type u} [Field C] {vC : Valuation C ℝ≥0} (hN : PolynomialRingIntegralClosureFinite vC) {K : Type u} [Field K] [Algebra C K]
    (A : Subalgebra vC.integer K) (hA : A.FG) (hf : GeneratesFractionField A) (hess : Algebra.EssFiniteType C K) :
    ∃ bN : Finset K, (∀ β ∈ bN, IsIntegral A β) ∧ ∀ T : Subalgebra vC.integer K, A ≤ T → (bN : Set K) ⊆ T →
      ∀ P : Ideal A, P.IsPrime → (integerMaximalIdeal vC).map (algebraMap vC.integer A) ≤ P →
        ∀ x, IsIntegral A x → ∃ s : A, s ∉ P ∧ (s : K) * x ∈ T := by
  classical
  by_cases hne : (integerMaximalIdeal vC).map (algebraMap vC.integer A) = ⊤
  · refine ⟨∅, by simp, fun T _ _ P hP hle => ?_⟩
    exact absurd (top_le_iff.mp (hne ▸ hle)) hP.ne_top
  have hmax := integerMaximalIdeal_isMaximal vC
  have hft : Algebra.FiniteType vC.integer A := (Subalgebra.fg_iff_finiteType A).mp hA
  obtain ⟨n, t, h1, h2⟩ := exists_lift_noether_normalization (integerMaximalIdeal vC) hne
  have hind := algebraicIndependent_of_coeff_mem_integerMaximalIdeal A t h1
  have hrangeC : ∀ Q, ((algebraMap A K).comp (MvPolynomial.aeval t : MvPolynomial (Fin n) vC.integer →ₐ[vC.integer] A).toRingHom) Q
      ∈ Algebra.adjoin C (Set.range (fun i => (t i : K))) := by
    intro Q
    change ((MvPolynomial.aeval t Q : A) : K) ∈ _
    rw [coe_aeval_eq_aeval_map_subtype, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin C (Set.range (fun i => (t i : K)))) K := by
    obtain ⟨P, hPmax, hP⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨r, hr, hri, hrx⟩ := h2 P hPmax.isPrime hP
    have hr0 : (r : K) ≠ 0 := by
      intro h0
      apply hr
      have : r = 0 := Subtype.ext h0
      rw [this]; exact zero_mem _
    have hint : ∀ y : A, (MvPolynomial.aeval t : MvPolynomial (Fin n) vC.integer →ₐ[vC.integer] A).toRingHom.IsIntegralElem y →
        IsAlgebraic (Algebra.adjoin C (Set.range (fun i => (t i : K)))) (y : K) := fun y hy =>
      (isIntegral_of_isIntegralElem_of_map_mem _ _ hrangeC (isIntegralElem_comp_apply _ (algebraMap A K) hy)).isAlgebraic
    have hAalg : ∀ a : A, IsAlgebraic (Algebra.adjoin C (Set.range (fun i => (t i : K)))) (a : K) := by
      intro a
      obtain ⟨k, hk⟩ := hrx a
      have h3 := hint _ hk
      refine IsAlgebraic.of_mul (y := (r : K) ^ k) (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hr0))
        ((hint r hri).pow k) ?_
      simpa using h3
    constructor
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hf x
    rw [div_eq_mul_inv]
    exact (hAalg ⟨a, ha⟩).mul (IsAlgebraic.inv_iff.mpr (hAalg ⟨b, hb⟩))
  have htb : IsTranscendenceBasis C (fun i => (t i : K)) :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, halg⟩
  obtain ⟨bN, hbN⟩ := hN K n (fun i => (t i : K)) htb hess
  have hPA : polynomialRing vC (fun i => (t i : K)) ≤ A := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩; exact (t i).2)
  refine ⟨bN, fun β hβ => isIntegral_of_le hPA ((hbN β).mpr (Submodule.subset_span hβ)), ?_⟩
  intro T hAT hbT P hP hle x hx
  obtain ⟨r, hr, hri, hrx⟩ := h2 P hP hle
  obtain ⟨k, hk⟩ := exists_pow_mul_isIntegralElem_comp _ (algebraMap A K) r hri hrx x hx
  refine ⟨r ^ k, fun h => hr (hP.mem_of_pow_mem k h), ?_⟩
  have h4 : IsIntegral (polynomialRing vC (fun i => (t i : K))) (algebraMap A K (r ^ k) * x) :=
    isIntegral_integer_subalgebra_of_isIntegralElem _ _ (fun Q => coe_aeval_mem_polynomialRing A t Q) hk
  have h5 := (hbN _).mp h4
  have h6 : ∀ z ∈ Submodule.span (polynomialRing vC (fun i => (t i : K))) (bN : Set K), z ∈ T := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem β hβ => exact hbT hβ
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def]
      exact mul_mem (hAT (hPA a.2)) hx
  exact h6 _ h5

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
