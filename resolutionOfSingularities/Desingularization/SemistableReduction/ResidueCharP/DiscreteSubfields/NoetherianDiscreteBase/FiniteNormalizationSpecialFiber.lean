import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.NoetherNormalizationLift
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.IntegralityAfterScaling
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.FiniteNormalization.IntegralClosureFG

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem aeval_injective_of_forall_coeff_mem_maximalIdeal {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [FaithfulSMul O K] (A : Subalgebra O K) {n : ℕ} (t : Fin n → A)
    (h1 : ∀ Q : MvPolynomial (Fin n) O, MvPolynomial.aeval t Q ∈ (IsLocalRing.maximalIdeal O).map (algebraMap O A) →
      ∀ d, Q.coeff d ∈ IsLocalRing.maximalIdeal O) :
    Function.Injective (MvPolynomial.aeval t : MvPolynomial (Fin n) O →ₐ[O] A) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hm : IsLocalRing.maximalIdeal O = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have key : ∀ k : ℕ, ∀ Q : MvPolynomial (Fin n) O, MvPolynomial.aeval t Q = 0 →
      ∀ d, Q.coeff d ∈ (IsLocalRing.maximalIdeal O) ^ k := by
    intro k
    induction k with
    | zero => intro Q _ d; simp
    | succ k ih =>
      intro Q hQ d
      have h2 : ∀ d, ϖ ∣ Q.coeff d := fun d => by
        have := h1 Q (by rw [hQ]; exact zero_mem _) d
        rwa [hm, Ideal.mem_span_singleton] at this
      obtain ⟨Q', rfl⟩ := (MvPolynomial.C_dvd_iff_dvd_coeff ϖ Q).mpr h2
      have h3 : MvPolynomial.aeval t Q' = 0 := by
        rw [map_mul, MvPolynomial.aeval_C] at hQ
        rcases mul_eq_zero.mp hQ with h | h
        · exfalso
          have h4 : algebraMap O K ϖ = 0 := congrArg Subtype.val h
          exact hϖ.ne_zero (FaithfulSMul.algebraMap_injective O K (by rw [h4, map_zero]))
        · exact h
      rw [MvPolynomial.coeff_C_mul, pow_succ']
      exact Ideal.mul_mem_mul (hm ▸ Ideal.mem_span_singleton_self ϖ) (ih Q' h3 d)
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  ext d
  have h5 : Q.coeff d ∈ (⨅ k : ℕ, IsLocalRing.maximalIdeal O ^ k : Ideal O) :=
    (Submodule.mem_iInf _).mpr fun k => key k Q hQ d
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal O).ne_top] at h5
  simpa using h5

theorem exists_finset_mul_mem_span_of_isIntegral_of_maximalIdeal_map_le {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [CharZero K]
    [Algebra O K] [FaithfulSMul O K]
    (A : Subalgebra O K) (hA : A.FG) (hf : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) :
    ∃ b2 : Finset K, ∀ P : Ideal A, P.IsPrime → (IsLocalRing.maximalIdeal O).map (algebraMap O A) ≤ P →
      ∀ x, IsIntegral A x → ∃ s : A, s ∉ P ∧ (s : K) * x ∈ Submodule.span A (b2 : Set K) := by
  classical
  by_cases hne : (IsLocalRing.maximalIdeal O).map (algebraMap O A) = ⊤
  · exact ⟨∅, fun P hP hle => absurd (top_le_iff.mp (hne ▸ hle)) hP.ne_top⟩
  have hft : Algebra.FiniteType O A := (Subalgebra.fg_iff_finiteType A).mp hA
  obtain ⟨n, t, h1, h2⟩ := GaussRingFiniteness.exists_lift_noether_normalization (IsLocalRing.maximalIdeal O) hne
  have hinj := aeval_injective_of_forall_coeff_mem_maximalIdeal A t h1
  letI : Algebra (MvPolynomial (Fin n) O) A :=
    (MvPolynomial.aeval t : MvPolynomial (Fin n) O →ₐ[O] A).toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) O) K :=
    ((algebraMap A K).comp (MvPolynomial.aeval t : MvPolynomial (Fin n) O →ₐ[O] A).toRingHom).toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin n) O) A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower O (MvPolynomial (Fin n) O) K := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap O K c = (((MvPolynomial.aeval t : MvPolynomial (Fin n) O →ₐ[O] A) (algebraMap O _ c) : A) : K)
    rw [AlgHom.commutes]; rfl
  haveI : FaithfulSMul (MvPolynomial (Fin n) O) K :=
    (faithfulSMul_iff_algebraMap_injective _ K).2 (Subtype.val_injective.comp hinj)
  haveI : Algebra.EssFiniteType O K := by
    obtain ⟨s, hs⟩ := hA
    rw [Algebra.essFiniteType_iff]
    refine ⟨s, fun x => ?_⟩
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hf x
    exact ⟨b, hs ▸ hb, isUnit_iff_ne_zero.mpr hb0, by
      rw [div_mul_cancel₀ _ hb0]; exact hs ▸ ha⟩
  haveI : Algebra.EssFiniteType (MvPolynomial (Fin n) O) K := Algebra.EssFiniteType.of_comp O _ K
  haveI : Algebra.IsAlgebraic (MvPolynomial (Fin n) O) K := by
    obtain ⟨P, hPmax, hP⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨r, hr, hri, hrx⟩ := h2 P hPmax.isPrime hP
    have hr0 : (r : K) ≠ 0 := by
      intro h0
      apply hr
      have : r = 0 := Subtype.ext h0
      rw [this]; exact zero_mem _
    have hint : ∀ y : A, (MvPolynomial.aeval t : MvPolynomial (Fin n) O →ₐ[O] A).toRingHom.IsIntegralElem y →
        IsAlgebraic (MvPolynomial (Fin n) O) (y : K) := fun y hy =>
      ((show IsIntegral (MvPolynomial (Fin n) O) y from hy).algebraMap (B := K)).isAlgebraic
    have hAalg : ∀ a : A, IsAlgebraic (MvPolynomial (Fin n) O) (a : K) := by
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
  have hN := GaussRingFiniteness.isNoetherian_integralClosure_of_isAlgebraic (MvPolynomial (Fin n) O) K
  have hfg : (Subalgebra.toSubmodule (integralClosure (MvPolynomial (Fin n) O) K)).FG :=
    Module.Finite.iff_fg.mp (inferInstanceAs (Module.Finite (MvPolynomial (Fin n) O) (integralClosure (MvPolynomial (Fin n) O) K)))
  obtain ⟨b2, hb2⟩ := hfg
  refine ⟨b2, fun P hP hle x hx => ?_⟩
  obtain ⟨r, hr, hri, hrx⟩ := h2 P hP hle
  obtain ⟨k, hk⟩ := GaussRingFiniteness.exists_pow_mul_isIntegralElem_comp _ (algebraMap A K) r hri hrx x hx
  refine ⟨r ^ k, fun h => hr (hP.mem_of_pow_mem k h), ?_⟩
  have h4 : IsIntegral (MvPolynomial (Fin n) O) (algebraMap A K (r ^ k) * x) := hk
  have h5 : algebraMap A K (r ^ k) * x ∈ Subalgebra.toSubmodule (integralClosure (MvPolynomial (Fin n) O) K) := h4
  rw [← hb2] at h5
  exact Submodule.span_subset_span (MvPolynomial (Fin n) O) A _ h5

end Desingularization.SemistableReduction.LevelIdeals
