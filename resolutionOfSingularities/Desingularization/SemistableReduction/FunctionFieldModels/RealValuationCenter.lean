import Desingularization.SemistableReduction.FunctionFieldModels.DominatingDiscreteValuationRing
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
open IsLocalRing
namespace Desingularization.SemistableReduction.SchemeModels.ValuationCenters
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_realValuation_of_dvr (V : ValuationSubring K) [IsDiscreteValuationRing V] :
    ∃ v : K → ℝ, (∀ x, 0 ≤ v x) ∧ v 1 = 1 ∧ (∀ x y, v (x * y) = v x * v y) ∧
      (∀ x y, v (x + y) ≤ max (v x) (v y)) ∧ (∀ x, v x = 0 ↔ x = 0) ∧ (∀ x, v x ≤ 1 ↔ x ∈ V) := by
  let hv := (IsDiscreteValuationRing.maximalIdeal V).valuation K
  have he : (1 : NNReal) < 2 := one_lt_two
  let φ := WithZeroMulInt.toNNReal (ne_zero_of_lt he)
  have hmono : Monotone φ := (WithZeroMulInt.toNNReal_strictMono he).monotone
  refine ⟨fun x => (φ (hv x) : ℝ), fun x => NNReal.coe_nonneg _, by simp, fun x y => by simp, ?_, ?_, ?_⟩
  · intro x y
    have := hmono (hv.map_add x y)
    rw [hmono.map_max] at this
    exact_mod_cast this
  · intro x
    constructor
    · intro h
      have h' : φ (hv x) = 0 := NNReal.coe_eq_zero.1 h
      by_contra hx
      exact (WithZeroMulInt.toNNReal_pos (ne_zero_of_lt he) ((Valuation.ne_zero_iff hv).2 hx)).ne' h'
    · rintro rfl; simp
  · intro x
    have h1 : (φ (hv x) : ℝ) ≤ 1 ↔ hv x ≤ 1 := by
      rw [NNReal.coe_le_one]; exact WithZeroMulInt.toNNReal_le_one_iff he
    rw [h1, ← Valuation.mem_valuationSubring_iff, ← ValuationSubring.mem_toSubring,
      ← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring (A := V) (K := K)]
    simp

theorem isUnit_of_inv_mem {S : Subring K} {x : K} (hx : x ∈ S) (h0 : x ≠ 0) (h : x⁻¹ ∈ S) :
    IsUnit (⟨x, hx⟩ : S) :=
  IsUnit.of_mul_eq_one (⟨x⁻¹, h⟩ : S) (Subtype.ext (mul_inv_cancel₀ h0))

theorem inv_mem_of_isUnit {S : Subring K} (y : S) (h : IsUnit y) : (y : K) ≠ 0 ∧ (y : K)⁻¹ ∈ S := by
  obtain ⟨z, hz⟩ := h.exists_right_inv
  have e : (y : K) * z = 1 := congrArg Subtype.val hz
  have h0 : (y : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
  refine ⟨h0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_right e]
  exact z.2

structure IsRealValuation (v : K → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ v x
  one : v 1 = 1
  mul : ∀ x y, v (x * y) = v x * v y
  add : ∀ x y, v (x + y) ≤ max (v x) (v y)
  zero : ∀ x, v x = 0 ↔ x = 0

theorem exists_realValuation_of_isPoint {R : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) {x₀ : K} (hx₀ : x₀ ∈ Desingularization.LogRegularModels.nonUnits R) (h0 : x₀ ≠ 0) :
    ∃ v : K → ℝ, IsRealValuation v ∧ ∀ x ∈ R, v x ≤ 1 ∧ (v x < 1 ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R x) := by
  obtain ⟨hloc, hnorm, hfrac, hN, -, -, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocal_isNormal_essFiniteType_of_isPoint hR
  have : IsLocalRing R.toSubring := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases hloc a a.2 with h | h
    · exact Or.inl (isUnit_of_inv_mem a.2 h.2.1 h.2.2)
    · exact Or.inr (isUnit_of_inv_mem (x := 1 - (a : K)) (sub_mem (one_mem _) a.2) h.2.1 h.2.2)
  have : IsNoetherianRing R.toSubring := hN
  have : IsFractionRing R.toSubring K := IsFractionRing.of_field (R := R.toSubring) (K := K) fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  have : IsIntegrallyClosed R.toSubring := (isIntegrallyClosed_iff (R := R.toSubring) K).2 fun {x} hx =>
    ⟨⟨x, hnorm x hx⟩, rfl⟩
  have hf : x₀⁻¹ ∉ R.toSubring := fun h => hx₀.2 ⟨hx₀.1, h0, h⟩
  obtain ⟨V, hV, hRV, hmax, -⟩ := exists_dvr_dominating_not_mem R.toSubring x₀⁻¹ hf
  obtain ⟨v, hv0, hv1, hvm, hva, hvz, hvV⟩ := exists_realValuation_of_dvr V
  refine ⟨v, ⟨hv0, hv1, hvm, hva, hvz⟩, fun x hx => ⟨(hvV x).2 (hRV hx), ?_⟩⟩
  have hinv : ∀ y : K, y ≠ 0 → v y * v y⁻¹ = 1 := fun y hy => by rw [← hvm, mul_inv_cancel₀ hy, hv1]
  constructor
  · rintro h ⟨-, hx0, hxi⟩
    have := hinv x hx0
    have h2 := (hvV _).2 (hRV hxi)
    nlinarith [hv0 x, hv0 x⁻¹]
  · intro hu
    by_cases hx0 : x = 0
    · rw [hx0, (hvz 0).2 rfl]; exact one_pos
    have hm : (⟨x, hx⟩ : R.toSubring) ∈ maximalIdeal R.toSubring := fun h =>
      hu ⟨hx, (inv_mem_of_isUnit _ h).1, (inv_mem_of_isUnit _ h).2⟩
    have hlt := hmax _ hm
    have hxi : x⁻¹ ∉ V := fun h => by
      have e : V.valuation (x * x⁻¹) = 1 := by rw [mul_inv_cancel₀ hx0, map_one]
      rw [map_mul] at e
      exact (mul_lt_one_of_lt_of_le hlt ((V.valuation_le_one_iff _).2 h)).ne e
    have h2 : ¬ v x⁻¹ ≤ 1 := fun h => hxi ((hvV _).1 h)
    have := hinv x hx0
    nlinarith [hv0 x, hv0 x⁻¹]

theorem exists_chart_of_mem {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A : Subalgebra k K, Desingularization.LogRegularModels.IsAffineChart A ∧ R ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.LogRegularModels.spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hW
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA, fun R' hR' => Set.mem_biUnion hA hR'⟩

theorem exists_finite_generators_of_mem {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ S : Set K, S.Finite ∧ S ⊆ R ∧ (∃ f ∈ S, f ≠ 0) ∧ J R = Desingularization.LogRegularModels.spanIn R S := by
  obtain ⟨A, hA, hRA, hAW⟩ := exists_chart_of_mem hW hR
  obtain ⟨S, hSf, hSA, hS0, hJS⟩ := hJ A hA hAW
  exact ⟨S, hSf, hSA.trans (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hRA), hS0, hJS R hRA⟩

end Desingularization.SemistableReduction.SchemeModels.ValuationCenters
