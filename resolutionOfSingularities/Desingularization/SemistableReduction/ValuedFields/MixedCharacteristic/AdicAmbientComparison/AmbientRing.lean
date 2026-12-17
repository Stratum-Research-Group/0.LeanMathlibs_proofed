import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.StandardCoordinateModel
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem coe_algebraMap (K : IntermediateField k Ω) (c : LocalUniformization.valuationRing k w) :
    ((algebraMap (LocalUniformization.valuationRing k w) (valuationRing w K) c : valuationRing w K) : Ω) = algebraMap k Ω c := rfl

theorem coe_smul (K : IntermediateField k Ω) (c : LocalUniformization.valuationRing k w) (x : valuationRing w K) :
    ((c • x : valuationRing w K) : Ω) = algebraMap k Ω c * x := by
  rw [Algebra.smul_def]; rfl

theorem algebraMap_ne_zero {c : LocalUniformization.valuationRing k w} (hc : c ≠ 0) : algebraMap k Ω (c : k) ≠ 0 := fun h =>
  hc (Subtype.ext ((map_eq_zero (algebraMap k Ω)).1 h))

theorem flat (K : IntermediateField k Ω) : Module.Flat (LocalUniformization.valuationRing k w) (valuationRing w K) := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
  have h1 := congrArg (fun y : valuationRing w K => (y : Ω)) ha
  simp only [Submonoid.smul_def, coe_smul] at h1
  have h2 : (x : Ω) = 0 :=
    (mul_eq_zero.1 h1).resolve_left (algebraMap_ne_zero (nonZeroDivisors.ne_zero a.2))
  exact (Submodule.mem_bot _).2 (Subtype.ext h2)

def IsClosed (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) : Prop :=
  ∀ z, (∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ K, w (z - y) < ε) → z ∈ K

theorem mem_span_pow {K : IntermediateField k Ω} {π : LocalUniformization.valuationRing k w} (hπ0 : π ≠ 0) (x : valuationRing w K) (m : ℕ) :
    x ∈ (Ideal.span {algebraMap (LocalUniformization.valuationRing k w) (valuationRing w K) π}) ^ m ↔ w (x : Ω) ≤ w (algebraMap k Ω π) ^ m := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have h0 : algebraMap k Ω (π : k) ^ m ≠ 0 := pow_ne_zero m (algebraMap_ne_zero hπ0)
  constructor
  · rintro ⟨y, rfl⟩
    change w ((algebraMap k Ω π) ^ m * (y : Ω)) ≤ _
    rw [map_mul, map_pow]
    exact mul_le_of_le_one_right zero_le y.2.2
  · intro h
    refine ⟨⟨(x : Ω) / algebraMap k Ω π ^ m, K.div_mem x.2.1 (pow_mem (K.algebraMap_mem _) m), ?_⟩,
      Subtype.ext ?_⟩
    · rw [map_div₀, map_pow]
      exact div_le_one_of_le₀ h zero_le
    · change (x : Ω) = algebraMap k Ω π ^ m * ((x : Ω) / algebraMap k Ω π ^ m)
      rw [mul_div_cancel₀ _ h0]

theorem mem_span_one {K : IntermediateField k Ω} {π : LocalUniformization.valuationRing k w} (hπ0 : π ≠ 0) (x : valuationRing w K) :
    x ∈ Ideal.span {algebraMap (LocalUniformization.valuationRing k w) (valuationRing w K) π} ↔ w (x : Ω) ≤ w (algebraMap k Ω π) := by
  have := mem_span_pow hπ0 x 1
  rwa [pow_one, pow_one] at this

theorem isAdic (hc : PositiveCharacteristic.IsCompleteValuation w) {K : IntermediateField k Ω} (hK : IsClosed w K) {π : LocalUniformization.valuationRing k w} (hπ0 : π ≠ 0)
    (hπ1 : w (algebraMap k Ω π) < 1) : IsAdicComplete (Ideal.span {algebraMap (LocalUniformization.valuationRing k w) (valuationRing w K) π}) (valuationRing w K) where
  haus' x hx := by
    have h0 : ∀ m : ℕ, w (x : Ω) ≤ w (algebraMap k Ω π) ^ m := fun m => by
      have := hx m
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at this
      exact (mem_span_pow hπ0 x m).1 this
    by_contra hne
    have hpos : 0 < w (x : Ω) := pos_iff_ne_zero.2 fun h => hne (Subtype.ext ((map_eq_zero w).1 h))
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos hπ1
    exact absurd (h0 m) (not_le.2 hm)
  prec' f hf := by
    have hπp : 0 < w (algebraMap k Ω π) := pos_iff_ne_zero.2 ((map_ne_zero w).2 (algebraMap_ne_zero hπ0))
    have hf' : ∀ {m m' : ℕ}, m ≤ m' → w ((f m : Ω) - f m') ≤ w (algebraMap k Ω π) ^ m :=
      fun {m m'} hmn => by
        have := hf hmn
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
        exact (mem_span_pow hπ0 _ m).1 this
    obtain ⟨b, hb⟩ := hc (fun m => (f m : Ω)) (fun ε hε => by
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hπ1
      refine ⟨N, fun m hm m' hm' => ?_⟩
      rcases le_total m m' with h | h
      · exact lt_of_le_of_lt ((hf' h).trans (pow_le_pow_of_le_one zero_le hπ1.le hm)) hN
      · rw [Valuation.map_sub_swap]
        exact lt_of_le_of_lt ((hf' h).trans (pow_le_pow_of_le_one zero_le hπ1.le hm')) hN)
    have key : ∀ m : ℕ, w ((f m : Ω) - b) ≤ w (algebraMap k Ω π) ^ m := fun m => by
      obtain ⟨N, hN⟩ := hb (w (algebraMap k Ω π) ^ m) (pow_pos hπp m)
      have h1 := hN (max m N) (le_max_right _ _)
      have h2 := hf' (le_max_left m N)
      have : (f m : Ω) - b = ((f m : Ω) - f (max m N)) + ((f (max m N) : Ω) - b) := by ring
      rw [this]
      exact (w.map_add _ _).trans (max_le h2 h1.le)
    have hbK : b ∈ K := hK b fun ε hε => by
      obtain ⟨N, hN⟩ := hb ε hε
      exact ⟨f N, (f N).2.1, by rw [Valuation.map_sub_swap]; exact hN N le_rfl⟩
    have hb1 : w b ≤ 1 := by
      have : b = (f 0 : Ω) - ((f 0 : Ω) - b) := by ring
      rw [this]
      exact (w.map_sub _ _).trans (max_le (f 0).2.2 (by simpa using key 0))
    refine ⟨⟨b, hbK, hb1⟩, fun m => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_span_pow hπ0]
    exact key m

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift
