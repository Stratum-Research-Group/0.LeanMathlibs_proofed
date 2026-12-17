import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CenteredPoints
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.OrderSeminormAtPrime
section
open IsLocalRing IsDiscreteValuationRing NNReal
universe u

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow (n : ℕ∞) : ℝ≥0 := ENat.recTopCoe (0 : ℝ≥0) (fun k : ℕ => (1 / 2 : ℝ≥0) ^ k) n

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_top : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow ⊤ = 0 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_coe (k : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow k = (1 / 2 : ℝ≥0) ^ k := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.one_half_pos : (0 : ℝ≥0) < 1 / 2 := by norm_num

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.one_half_lt_one : (1 / 2 : ℝ≥0) < 1 := by
  rw [← NNReal.coe_lt_coe]; norm_num

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_add (a b : ℕ∞) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow (a + b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow a * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow b := by
  cases a using ENat.recTopCoe with
  | top => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_top]
  | coe k =>
    cases b using ENat.recTopCoe with
    | top => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_top]
    | coe m => rw [← ENat.natCast_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_coe, pow_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_le_iff (a b : ℕ∞) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow a ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow b ↔ b ≤ a := by
  cases a using ENat.recTopCoe with
  | top => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_top]
  | coe k =>
    cases b using ENat.recTopCoe with
    | top =>
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_coe, top_le_iff, ENat.natCast_ne_top, iff_false, not_le]
      exact pow_pos _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.one_half_pos k
    | coe m =>
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_coe, pow_le_pow_iff_right_of_lt_one₀ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.one_half_pos _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.one_half_lt_one, Nat.cast_le]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_zero : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow 0 = 1 := by simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_coe 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_le_one (a : ℕ∞) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow a ≤ 1 := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_le_iff]; exact zero_le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_eq_zero_iff (a : ℕ∞) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow a = 0 ↔ a = ⊤ := by
  cases a using ENat.recTopCoe with
  | top => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_top]
  | coe k => simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_coe, ENat.natCast_ne_top, iff_false]; exact (pow_pos _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.one_half_pos k).ne'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_lt_one_iff (a : ℕ∞) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow a < 1 ↔ a ≠ 0 := by
  constructor
  · rintro h rfl
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_zero] at h
    exact lt_irrefl _ h
  · intro h
    refine lt_of_le_of_ne (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_le_one a) fun e => h ?_
    have h2 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_le_iff 0 a).1 (by rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_zero])
    exact le_antisymm h2 (zero_le)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_min (a b : ℕ∞) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow (min a b) = max (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_le_iff _ _).2 h)]
  · rw [min_eq_right h, max_eq_right ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_le_iff _ _).2 h)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.exists_seminorm_lt_one_iff_mem_prime {D : Type u} [CommRing D] [IsDomain D] [IsNoetherianRing D] (Q : Ideal D) [Q.IsPrime]
    (hQ : Q ≠ ⊥) :
    ∃ W : D → ℝ≥0, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm W ∧ (∀ d, W d ≤ 1) ∧ (∀ d, W d = 0 ↔ d = 0) ∧ (∀ d, W d < 1 ↔ d ∈ Q) := by
  classical
  let K := FractionRing D
  have hS : Q.primeCompl ≤ nonZeroDivisors D := Q.primeCompl_le_nonZeroDivisors
  let B := Localization.subalgebra.ofField K Q.primeCompl hS
  have hlocB : IsLocalization.AtPrime B Q := Localization.subalgebra.isLocalization_ofField K _ hS
  have hloc : IsLocalRing B := IsLocalization.AtPrime.isLocalRing B Q
  have hnoeth : IsNoetherianRing B := IsLocalization.isNoetherianRing Q.primeCompl B inferInstance
  have hfr : IsFractionRing B K := inferInstance
  let R : Subring K := B.toSubring
  have iL : IsLocalRing R := hloc
  have iN : IsNoetherianRing R := hnoeth
  have iF : IsFractionRing R K := hfr
  obtain ⟨V₀, hV₀⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.mk R)
  obtain ⟨hRV₀, hloc₀⟩ := hV₀
  have hl : ∀ x : R, x ∈ maximalIdeal R → V₀.valuation (x : K) < 1 := by
    intro x hx
    have h1 : Subring.inclusion hRV₀ x ∈ maximalIdeal V₀.toLocalSubring.toSubring := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      exact fun hu => (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 hx)) (hloc₀.map_nonunit _ hu)
    exact (ValuationSubring.valuation_lt_one_iff V₀ ⟨x, hRV₀ x.2⟩).1 h1
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  have hinj : Function.Injective (algebraMap D K) := IsFractionRing.injective D K
  let t₀ : K := algebraMap D K q
  have ht₀ : t₀ ≠ 0 := fun e => hq0 (hinj (e.trans (map_zero _).symm))
  have hmemR : ∀ d : D, algebraMap D K d ∈ R := fun d => B.algebraMap_mem d
  have hmaxQ : ∀ d ∈ Q, (⟨algebraMap D K d, hmemR d⟩ : R) ∈ maximalIdeal R := by
    intro d hd
    have h2 := (IsLocalization.AtPrime.to_map_mem_maximal_iff B Q d).2 hd
    exact h2
  obtain ⟨V, hdvr, hRV, hmax, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion.exists_dvr_dominating_valuation_lt_one R V₀ hRV₀ hl {t₀}
    (fun t ht => by rw [Finset.mem_singleton.1 ht]; exact hl _ (hmaxQ q hq)) t₀ (Finset.mem_singleton_self _) ht₀
  have := hdvr
  have memV : ∀ d : D, algebraMap D K d ∈ V := fun d => hRV (hmemR d)
  let φ : D → V := fun d => ⟨algebraMap D K d, memV d⟩
  have φmul : ∀ a b, φ (a * b) = φ a * φ b := fun a b => Subtype.ext (map_mul _ _ _)
  have φadd : ∀ a b, φ (a + b) = φ a + φ b := fun a b => Subtype.ext (map_add _ _ _)
  have φ0 : φ 0 = 0 := Subtype.ext (map_zero _)
  have φ1 : φ 1 = 1 := Subtype.ext (map_one _)
  refine ⟨fun d => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow (addVal V (φ d)), ⟨?_, ?_, fun a b => ?_, fun a b => ?_⟩, fun d => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_le_one _, fun d => ?_,
    fun d => ?_⟩
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow (addVal V (φ 0)) = 0
    rw [φ0, addVal_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_top]
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow (addVal V (φ 1)) = 1
    rw [φ1, addVal_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_zero]
  · simp only [φmul, addVal_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_add]
  · simp only [φadd]
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_min]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_le_iff _ _).2 (addVal_add)
  · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_eq_zero_iff, addVal_eq_top_iff]
    constructor
    · intro h
      exact hinj ((congrArg Subtype.val h).trans (map_zero _).symm)
    · rintro rfl
      exact φ0
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.halfPow_lt_one_iff, Ne, addVal_eq_zero_iff]
    constructor
    · intro hnu
      by_contra hd
      apply hnu
      obtain ⟨u, hu⟩ := IsLocalization.map_units B (⟨d, hd⟩ : Q.primeCompl)
      have hinv : ((u⁻¹ : Bˣ) : B).1 ∈ V := hRV (((u⁻¹ : Bˣ) : B).2)
      refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : V) (Subtype.ext ?_)
      have h3 := congrArg (fun x : B => (x : K)) u.mul_inv
      simp only [hu] at h3
      exact h3
    · intro hd hu
      have h1 := hmax _ (hmaxQ d hd)
      rw [(ValuationSubring.valuation_eq_one_iff V (φ d)).1 hu] at h1
      exact lt_irrefl _ h1

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointAtPrimeGivenEvalSeminorm.OrderSeminormAtPrime
