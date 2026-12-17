import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentIndependenceCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.DvrValuationOfNotIntegralOverIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FrobeniusSecondOrderVanishing

open NNReal IsLocalRing IsDedekindDomain

theorem one_lt_two_nnreal : (1 : ℝ≥0) < 2 := one_lt_two

theorem exists_le_one_eq_zero_iff_lt_one_iff_isLocalRing (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (hne : maximalIdeal R ≠ ⊥) :
    ∃ w : R → ℝ≥0, IsMulUltrametricSeminorm w ∧ (∀ x, w x ≤ 1) ∧ (∀ x, w x = 0 ↔ x = 0) ∧
      (∀ x, w x < 1 ↔ x ∈ maximalIdeal R) := by
  classical
  have hni : ¬ Desingularization.LogResolution.ExistenceOfResolution.IsIntegralOverIdeal (⊥ : Ideal R) 1 := by
    rintro ⟨n, c, hc, he⟩
    have h0 : ∀ j ∈ Finset.range n, c j * 1 ^ j = 0 := fun j hj => by
      have h1 := hc j (Finset.mem_range.1 hj)
      rw [Ideal.bot_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hj)), Ideal.mem_bot] at h1
      rw [h1, zero_mul]
    rw [Finset.sum_eq_zero h0, one_pow] at he
    exact one_ne_zero he
  have hb : ∀ b ∈ maximalIdeal R, IsUnit (1 - b) := fun b hb' =>
    isUnit_one_sub_self_of_mem_nonunits b hb'
  obtain ⟨V, hdvr, hRV, hmV, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.IntegralOverIdealValuation.exists_dvr_valuation_lt_of_not_isIntegralOverIdeal (R := R) (⊥ : Ideal R) 1 one_ne_zero hni (maximalIdeal R) hb (Or.inr hne)
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  let g : R →+* V := (algebraMap R (FractionRing R)).codRestrict V.toSubring hRV
  let vH := (IsDiscreteValuationRing.maximalIdeal V).valuation (FractionRing R)
  let w : R → ℝ≥0 := fun x =>
    WithZeroMulInt.toNNReal (ne_zero_of_lt one_lt_two_nnreal) (vH (algebraMap R (FractionRing R) x))
  have hmono := WithZeroMulInt.toNNReal_strictMono one_lt_two_nnreal
  have e0 : ∀ x, w x = WithZeroMulInt.toNNReal (ne_zero_of_lt one_lt_two_nnreal)
      (vH (algebraMap R (FractionRing R) x)) := fun x => rfl
  have hle : ∀ x, vH (algebraMap R (FractionRing R) x) ≤ 1 := fun x =>
    (IsDiscreteValuationRing.maximalIdeal V).valuation_le_one (K := FractionRing R) (g x)
  have hlt : ∀ x, vH (algebraMap R (FractionRing R) x) < 1 ↔ g x ∈ maximalIdeal V := fun x =>
    (IsDiscreteValuationRing.maximalIdeal V).valuation_lt_one_iff_mem (K := FractionRing R) (g x)
  have hgm : ∀ x, g x ∈ maximalIdeal V ↔ x ∈ maximalIdeal R := by
    intro x
    constructor
    · intro h
      by_contra hx
      have hu : IsUnit x := by
        by_contra hu'; exact hx ((IsLocalRing.mem_maximalIdeal x).2 hu')
      exact (IsLocalRing.mem_maximalIdeal (g x)).1 h (hu.map g)
    · intro hx
      exact (ValuationSubring.valuation_lt_one_iff V (g x)).2 (hmV x hx)
  refine ⟨w, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [e0]; simp
  · rw [e0]; simp
  · intro x y; rw [e0, e0, e0, map_mul, map_mul, map_mul]
  · intro x y
    rw [e0, e0, e0, map_add]
    have h := Valuation.map_add vH (algebraMap R (FractionRing R) x) (algebraMap R (FractionRing R) y)
    rcases le_total (vH (algebraMap R (FractionRing R) x)) (vH (algebraMap R (FractionRing R) y))
      with h' | h'
    · rw [max_eq_right h'] at h
      exact (hmono.monotone h).trans (le_max_right _ _)
    · rw [max_eq_left h'] at h
      exact (hmono.monotone h).trans (le_max_left _ _)
  · intro x
    rw [e0]
    have h1 := hmono.monotone (hle x)
    rwa [map_one] at h1
  · intro x
    rw [e0, map_eq_zero, Valuation.zero_iff, map_eq_zero_iff _ hinj]
  · intro x
    rw [e0]
    have h1 := hmono.lt_iff_lt (a := vH (algebraMap R (FractionRing R) x)) (b := 1)
    rw [map_one] at h1
    rw [h1, hlt, hgm]

variable {N : ℕ}

theorem exists_le_one_eq_zero_iff_lt_one_iff_of_le (u z : Ideal (IntMvPolynomial N)) [u.IsPrime] [z.IsPrime] (huz : u ≤ z)
    (x0 : IntMvPolynomial N) (hx0z : x0 ∈ z) (hx0u : x0 ∉ u) :
    ∃ w : IntMvPolynomial N → ℝ≥0, IsMulUltrametricSeminorm w ∧ (∀ x, w x ≤ 1) ∧ (∀ x, w x = 0 ↔ x ∈ u) ∧
      (∀ x, w x < 1 ↔ x ∈ z) := by
  classical
  let P : Ideal (IntMvPolynomial N ⧸ u) := z.map (Ideal.Quotient.mk u)
  have hP : P.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact huz)
  have memP : ∀ x, Ideal.Quotient.mk u x ∈ P ↔ x ∈ z := fun x => by
    constructor
    · intro h
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h
      obtain ⟨y, hy, hxy⟩ := h
      have h1 : y - x ∈ u := Ideal.Quotient.eq.1 hxy
      have h2 := z.sub_mem hy (huz h1)
      simpa using h2
    · exact Ideal.mem_map_of_mem _
  have hinj : Function.Injective (algebraMap (IntMvPolynomial N ⧸ u) (Localization.AtPrime P)) :=
    IsLocalization.injective (Localization.AtPrime P) (Ideal.primeCompl_le_nonZeroDivisors P)
  have hm : ∀ x, algebraMap (IntMvPolynomial N ⧸ u) (Localization.AtPrime P) (Ideal.Quotient.mk u x) ∈
      maximalIdeal (Localization.AtPrime P) ↔ x ∈ z := fun x => by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ P, memP]
  have hne : maximalIdeal (Localization.AtPrime P) ≠ ⊥ := by
    intro h
    have h1 := (hm x0).2 hx0z
    rw [h, Ideal.mem_bot, ← map_zero (algebraMap (IntMvPolynomial N ⧸ u) (Localization.AtPrime P))] at h1
    have h2 := hinj h1
    rw [Ideal.Quotient.eq_zero_iff_mem] at h2
    exact hx0u h2
  obtain ⟨w, ⟨w0, w1, wm, wa⟩, wle, wz, wlt⟩ := exists_le_one_eq_zero_iff_lt_one_iff_isLocalRing (Localization.AtPrime P) hne
  let f : IntMvPolynomial N →+* Localization.AtPrime P :=
    (algebraMap (IntMvPolynomial N ⧸ u) (Localization.AtPrime P)).comp (Ideal.Quotient.mk u)
  refine ⟨fun x => w (f x), ⟨?_, ?_, ?_, ?_⟩, fun x => wle _, ?_, ?_⟩
  · simp only [map_zero, w0]
  · simp only [map_one, w1]
  · intro x y; simp only [map_mul, wm]
  · intro x y; simp only [map_add]; exact wa _ _
  · intro x
    rw [wz]
    constructor
    · intro h
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact hinj (by rw [map_zero]; exact h)
    · intro h
      show algebraMap (IntMvPolynomial N ⧸ u) (Localization.AtPrime P) (Ideal.Quotient.mk u x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero]
  · intro x
    rw [wlt]; exact hm x

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FrobeniusSecondOrderVanishing
