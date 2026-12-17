import Mathlib

open scoped NNReal WithZero
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing

universe u
namespace Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations

theorem isDiscreteValuationRing_of_height_eq_one {B : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
    (q : Ideal B) [hq : q.IsPrime] (hh : q.height = 1) (R : Type u) [CommRing R] [IsDomain R] [Algebra B R]
    [IsLocalization.AtPrime R q] : IsDiscreteValuationRing R := by
  haveI : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R q
  haveI : IsNoetherianRing R := IsLocalization.isNoetherianRing q.primeCompl R inferInstance
  haveI : IsIntegrallyClosed R :=
    isIntegrallyClosed_of_isLocalization R q.primeCompl q.primeCompl_le_nonZeroDivisors
  have hdim := IsLocalization.AtPrime.ringKrullDim_eq_height q R
  haveI : Ring.KrullDimLE 1 R := by
    rw [Ring.krullDimLE_iff, hdim, hh]; rfl
  have hnf : ¬ IsField R := by
    intro h
    have := ringKrullDim_eq_zero_of_isField h
    rw [hdim, hh] at this
    exact absurd this (by norm_num)
  have hm0 : maximalIdeal R ≠ ⊥ := fun e => hnf (isField_iff_maximalIdeal_eq.2 e)
  have key : IsIntegrallyClosed R ∧ ∃! Q : Ideal R, Q ≠ ⊥ ∧ Q.IsPrime := by
    refine ⟨inferInstance, maximalIdeal _, ⟨hm0, inferInstance⟩, fun Q hQ => ?_⟩
    exact eq_maximalIdeal (Ring.krullDimLE_one_iff_of_isPrime_bot.1 inferInstance Q hQ.1 hQ.2)
  exact ((IsDiscreteValuationRing.TFAE R hnf).out 1 4).2 key

theorem exists_one_lt_zpow_eq (r : ℝ≥0) (h0 : 0 < r) (h1 : r < 1) (m : ℤ) (hm : m < 0) :
    ∃ e : ℝ≥0, 1 < e ∧ e ^ m = r := by
  have hmR : (m : ℝ) < 0 := by exact_mod_cast hm
  refine ⟨r ^ ((1 : ℝ) / m),
    NNReal.one_lt_rpow_of_pos_of_lt_one_of_neg h0 h1 (div_neg_of_pos_of_neg one_pos hmR), ?_⟩
  rw [← NNReal.rpow_intCast, ← NNReal.rpow_mul, one_div, inv_mul_cancel₀ hmR.ne, NNReal.rpow_one]

theorem exists_valuation_of_height_eq_one {B F : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
    [Field F] [Algebra B F]
    [IsFractionRing B F] (q : Ideal B) [hq : q.IsPrime] (hh : q.height = 1) (t : B) (ht : t ∈ q)
    (ht0 : t ≠ 0)
    (r : ℝ≥0) (h0 : 0 < r) (h1 : r < 1) :
    ∃ v : Valuation F ℝ≥0, (∀ b : B, v (algebraMap B F b) ≤ 1) ∧
      (∀ b : B, v (algebraMap B F b) < 1 ↔ b ∈ q) ∧
      v (algebraMap B F t) = r ∧
      ∀ x : F, v x ≤ 1 → ∃ a b : B, b ∉ q ∧ x * algebraMap B F b = algebraMap B F a := by
  let R := Localization.subalgebra.ofField F q.primeCompl q.primeCompl_le_nonZeroDivisors
  haveI : IsLocalization.AtPrime R q := Localization.subalgebra.isLocalization_ofField F q.primeCompl _
  haveI : IsDiscreteValuationRing R := isDiscreteValuationRing_of_height_eq_one q hh R
  let v₀ : Valuation F ℤᵐ⁰ := (IsDiscreteValuationRing.maximalIdeal R).valuation F
  have hmem : ∀ b : B, v₀ (algebraMap B F b) < 1 ↔ b ∈ q := fun b => by
    rw [IsScalarTower.algebraMap_apply B R F]
    rw [HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff R q b
  have hle : ∀ b : B, v₀ (algebraMap B F b) ≤ 1 := fun b => by
    rw [IsScalarTower.algebraMap_apply B R F]
    exact HeightOneSpectrum.valuation_le_one _ _
  have htF : algebraMap B F t ≠ 0 := fun e =>
    ht0 ((IsFractionRing.injective B F) (by rw [e, map_zero]))
  have hvt0 : v₀ (algebraMap B F t) ≠ 0 := (Valuation.ne_zero_iff _).2 htF
  have hvt1 : v₀ (algebraMap B F t) < 1 := (hmem t).2 ht
  have hm : (WithZero.unzero hvt0).toAdd < 0 := by
    rw [← WithZero.coe_unzero hvt0, ← WithZero.coe_one, WithZero.coe_lt_coe] at hvt1
    exact hvt1
  obtain ⟨e, he1, he⟩ := exists_one_lt_zpow_eq r h0 h1 _ hm
  have hmono := WithZeroMulInt.toNNReal_strictMono he1
  refine ⟨v₀.map ⟨WithZeroMulInt.toNNReal (ne_zero_of_lt he1), hmono.monotone⟩, fun b => ?_,
    fun b => ?_, ?_, fun x hx => ?_⟩
  · have := hmono.monotone (hle b)
    rwa [map_one] at this
  · rw [← hmem b]
    show WithZeroMulInt.toNNReal (ne_zero_of_lt he1) _ < 1 ↔ _
    exact WithZeroMulInt.toNNReal_lt_one_iff he1
  · change WithZeroMulInt.toNNReal (ne_zero_of_lt he1) (v₀ (algebraMap B F t)) = r
    simpa only [← WithZero.toAdd_unzero_eq_log hvt0, he] using (WithZeroMulInt.toNNReal_neg_apply (ne_zero_of_lt he1) hvt0)
  · have hx' : v₀ x ≤ 1 := by
      have h : WithZeroMulInt.toNNReal (ne_zero_of_lt he1) (v₀ x) ≤
          WithZeroMulInt.toNNReal (ne_zero_of_lt he1) 1 := by
        rw [map_one]; exact hx
      exact hmono.le_iff_le.1 h
    obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hx'
    obtain ⟨a', s, hs, e'⟩ : ∃ (a' s : B) (_ : s ∈ q.primeCompl),
        (a : F) = algebraMap B F a' * (algebraMap B F s)⁻¹ := a.2
    have hs0 : algebraMap B F s ≠ 0 := fun e0 => hs (by
      have : s = 0 := (IsFractionRing.injective B F) (by rw [e0, map_zero])
      rw [this]; exact q.zero_mem)
    refine ⟨a', s, hs, ?_⟩
    rw [← ha]
    show (a : F) * _ = _
    rw [e', inv_mul_cancel_right₀ hs0]

end Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations
