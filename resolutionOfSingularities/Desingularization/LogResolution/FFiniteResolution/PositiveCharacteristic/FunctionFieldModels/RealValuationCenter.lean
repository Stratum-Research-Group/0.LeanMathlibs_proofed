import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.DominatingDVR
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.FunctionFieldModelProperties
open IsLocalRing
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_real_valuation_of_isDiscreteValuationRing (V : ValuationSubring K) [IsDiscreteValuationRing V] :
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

theorem ne_zero_and_inv_mem_of_isUnit {S : Subring K} (y : S) (h : IsUnit y) : (y : K) ≠ 0 ∧ (y : K)⁻¹ ∈ S := by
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

theorem exists_isRealValuation_le_one {R : Subalgebra k K} (hR : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsPoint R) {x₀ : K} (hx₀ : x₀ ∈ nonUnitsIn R) (h0 : x₀ ≠ 0) :
    ∃ v : K → ℝ, IsRealValuation v ∧ ∀ x ∈ R, v x ≤ 1 ∧ (v x < 1 ↔ ¬ IsUnitIn R x) := by
  obtain ⟨hloc, hnorm, hfrac, hN, -, -, -⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_and_essFiniteType_of_isPoint hR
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
  obtain ⟨v, hv0, hv1, hvm, hva, hvz, hvV⟩ := exists_real_valuation_of_isDiscreteValuationRing V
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
      hu ⟨hx, (ne_zero_and_inv_mem_of_isUnit _ h).1, (ne_zero_and_inv_mem_of_isUnit _ h).2⟩
    have hlt := hmax _ hm
    have hxi : x⁻¹ ∉ V := fun h => by
      have e : V.valuation (x * x⁻¹) = 1 := by rw [mul_inv_cancel₀ hx0, map_one]
      rw [map_mul] at e
      exact (mul_lt_one_of_lt_of_le hlt ((V.valuation_le_one_iff _).2 h)).ne e
    have h2 : ¬ v x⁻¹ ≤ 1 := fun h => hxi ((hvV _).1 h)
    have := hinv x hx0
    nlinarith [hv0 x, hv0 x⁻¹]

theorem rpow_lt_one_iff_of_pos {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) : x ^ t < 1 ↔ x < 1 :=
  ⟨fun h => lt_of_not_ge fun h1 => (Real.one_le_rpow h1 ht.le).not_gt h, fun h => Real.rpow_lt_one hx h ht⟩

noncomputable def pointOfRealValuationPow {v : K → ℝ} (hv : IsRealValuation v) (hk : ∀ c : k, v (algebraMap k K c) ≤ 1) {t : ℝ} (ht : 0 < t) :
    SeminormPoint k K where
  R := ⊤
  v x := v x ^ t
  junk _ hx := absurd Algebra.mem_top hx
  nonneg x := Real.rpow_nonneg (hv.nonneg x) t
  one := by rw [hv.one, Real.one_rpow]
  mul x _ y _ := by rw [hv.mul, Real.mul_rpow (hv.nonneg x) (hv.nonneg y)]
  add x _ y _ := by
    rcases le_total (v x) (v y) with h | h
    · exact (Real.rpow_le_rpow (hv.nonneg _) ((hv.add x y).trans (max_eq_right h).le) ht.le).trans
        (le_max_right _ _)
    · exact (Real.rpow_le_rpow (hv.nonneg _) ((hv.add x y).trans (max_eq_left h).le) ht.le).trans
        (le_max_left _ _)
  triv c := Real.rpow_le_one (hv.nonneg _) (hk c) ht.le
  supp x _ := by
    rw [Real.rpow_eq_zero_iff_of_nonneg (hv.nonneg x), hv.zero]
    simp only [IsUnitIn, Algebra.mem_top, true_and, and_true, ne_eq, not_not]
    exact ⟨fun h => h.1, fun h => ⟨h, ht.ne'⟩⟩

theorem mem_support_of_eq_top {w : SeminormPoint k K} (hw : w.R = ⊤) (x : K) : x ∈ w.R := by rw [hw]; trivial

def valuationSubalgebra (w : SeminormPoint k K) (hw : w.R = ⊤) : Subalgebra k K where
  carrier := {x | w.v x ≤ 1}
  mul_mem' {x y} hx hy := by
    change w.v (x * y) ≤ 1
    rw [w.mul x (mem_support_of_eq_top hw x) y (mem_support_of_eq_top hw y)]
    exact mul_le_one₀ hx (w.nonneg y) hy
  add_mem' {x y} hx hy := (w.add x (mem_support_of_eq_top hw x) y (mem_support_of_eq_top hw y)).trans (max_le hx hy)
  algebraMap_mem' c := w.triv c

theorem toFun_mul_toFun_inv_of_support_eq_top {w : SeminormPoint k K} (hw : w.R = ⊤) {x : K} (hx : x ≠ 0) : w.v x * w.v x⁻¹ = 1 := by
  rw [← w.mul x (mem_support_of_eq_top hw x) _ (mem_support_of_eq_top hw _), mul_inv_cancel₀ hx, w.one]

theorem mem_or_inv_mem_valuationSubalgebra {w : SeminormPoint k K} (hw : w.R = ⊤) (x : K) : x ∈ valuationSubalgebra w hw ∨ x⁻¹ ∈ valuationSubalgebra w hw := by
  by_cases hx : x = 0
  · left; rw [hx]; exact (valuationSubalgebra w hw).zero_mem
  have := toFun_mul_toFun_inv_of_support_eq_top hw hx
  change w.v x ≤ 1 ∨ w.v x⁻¹ ≤ 1
  by_contra h
  push_neg at h
  nlinarith [h.1, h.2]

theorem dominates_valuationSubalgebra {w : SeminormPoint k K} (hw : w.R = ⊤) {R : Subalgebra k K} (h : w.HasCenterOn R) : Dominates (valuationSubalgebra w hw) R := by
  refine ⟨fun f hf => (h.2 f hf).1, fun f ⟨hf, hu⟩ => ⟨(h.2 f hf).1, fun hu' => ?_⟩⟩
  have hlt := (h.2 f hf).2.2 hu
  have e := toFun_mul_toFun_inv_of_support_eq_top hw hu'.2.1
  have h2 : w.v f⁻¹ ≤ 1 := hu'.2.2
  nlinarith [w.nonneg f, w.nonneg f⁻¹]

theorem eq_of_hasCenter_of_support_eq_top {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {w : SeminormPoint k K} (hw : w.R = ⊤) {R₁ R₂ : Subalgebra k K}
    (h1 : R₁ ∈ W) (h2 : R₂ ∈ W) (c1 : w.HasCenterOn R₁) (c2 : w.HasCenterOn R₂) : R₁ = R₂ :=
  hW.2 R₁ h1 R₂ h2 (valuationSubalgebra w hw) (mem_or_inv_mem_valuationSubalgebra hw) (dominates_valuationSubalgebra hw c1) (dominates_valuationSubalgebra hw c2)

theorem hasCenter_of_dominates {w : SeminormPoint k K} {R R₀ : Subalgebra k K} (h : w.HasCenterOn R) (hd : Dominates R R₀) : w.HasCenterOn R₀ := by
  refine ⟨hd.1.trans h.1, fun f hf => ⟨(h.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(h.2 f (hd.1 hf)).2]
  constructor
  · intro hu hu0; exact hu (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mono hd.1 hu0)
  · intro hu; exact (hd.2 ⟨hf, hu⟩).2

theorem exists_isAffineChart_mem_spec {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A : Subalgebra k K, GlobalPresentations.IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hW
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA, fun R' hR' => Set.mem_biUnion hA hR'⟩

theorem top_mem_of_isNormalSeparatedVariety {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : (⊤ : Subalgebra k K) ∈ W := by
  obtain ⟨⟨s, -, ⟨A, hA⟩, hs, rfl⟩, -⟩ := hW
  exact Set.mem_biUnion hA (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.top_mem_spec (hs A hA).2.1)

theorem exists_finite_spanIn_eq {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ S : Set K, S.Finite ∧ S ⊆ R ∧ (∃ f ∈ S, f ≠ 0) ∧ J R = spanIn R S := by
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isAffineChart_mem_spec hW hR
  obtain ⟨S, hSf, hSA, hS0, hJS⟩ := hJ A hA hAW
  exact ⟨S, hSf, hSA.trans (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hRA), hS0, hJS R hRA⟩

theorem one_mem_spanIn_of_inv_mem {R : Subalgebra k K} {T : Set K} {f : K} (hf : f ∈ spanIn R T) (h0 : f ≠ 0)
    (hi : f⁻¹ ∈ R) : (1 : K) ∈ spanIn R T := by
  have := Submodule.smul_mem (Submodule.span R T) (⟨f⁻¹, hi⟩ : R) hf
  rw [Subalgebra.smul_def, smul_eq_mul, show ((⟨f⁻¹, hi⟩ : R) : K) = f⁻¹ from rfl, inv_mul_cancel₀ h0] at this
  exact this

theorem apply_le_of_mem_spanIn {R : Subalgebra k K} {S : Set K} {v : K → ℝ} (hv : IsRealValuation v) (hR : ∀ r ∈ R, v r ≤ 1) {M : ℝ}
    (hM : 0 ≤ M) (hS : ∀ s ∈ S, v s ≤ M) : ∀ f ∈ spanIn R S, v f ≤ M := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => rw [(hv.zero 0).2 rfl]; exact hM
  | add x y _ _ hx hy => exact (hv.add x y).trans (max_le hx hy)
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, hv.mul]
    exact (mul_le_mul (hR r r.2) hx (hv.nonneg x) zero_le_one).trans (by rw [one_mul])
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters
