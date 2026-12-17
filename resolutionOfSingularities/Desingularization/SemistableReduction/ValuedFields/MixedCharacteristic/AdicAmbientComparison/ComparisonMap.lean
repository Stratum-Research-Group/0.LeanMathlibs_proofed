import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.AdicAmbientComparison.AmbientLift
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.AdicAmbientComparison.Defs
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CountableValuedDensity.ValuationIndependentMorphism
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem norm_eq (hG : by
      first
        | exact (by exact fun {A B : Prop} (_ : A → B) => A : ∀ {A B : Prop}, (A → B) → Prop)
            (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued (v := w.comap (algebraMap k Ω)))
        | exact (by exact fun {A B : Prop} (_ : A → B) => A : ∀ {A B : Prop}, (A → B) → Prop)
            (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued (w := w.comap (algebraMap k Ω)))
        | exact (by exact fun {A B : Prop} (_ : A → B) => A : ∀ {A B : Prop}, (A → B) → Prop)
            (@Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued k _ (w.comap (algebraMap k Ω)))
        | exact (by exact fun {A B : Prop} (_ : A → B) => A : ∀ {A B : Prop}, (A → B) → Prop)
            (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued (k := k) (Ω := Ω) (w := w)))
    {K₁ K₂ : IntermediateField k Ω}
    (φ : valuationRing w K₁ →ₐ[LocalUniformization.valuationRing k w] valuationRing w K₂) {t : ℝ≥0} (ht : t < 1) (hφ : ∀ x, w ((φ x : Ω) - x) ≤ t) (x : valuationRing w K₁) :
    w (φ x : Ω) = w (x : Ω) := by
  have big : ∀ y : valuationRing w K₁, t < w (y : Ω) → w (φ y : Ω) = w (y : Ω) := fun y hy =>
    Valuation.map_eq_of_sub_lt w (lt_of_le_of_lt (hφ y) hy)
  by_cases h : t < w (x : Ω)
  · exact big x h
  rw [not_lt] at h
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]; rfl
  have hxp : 0 < w (x : Ω) := pos_iff_ne_zero.2 fun h0 => hx0 (Subtype.ext ((map_eq_zero w).1 h0))
  have htp : 0 < t := lt_of_lt_of_le hxp h
  have hlt : w (x : Ω) < min 1 (w (x : Ω) / t) :=
    lt_min (lt_of_le_of_lt h ht) ((lt_div_iff₀ htp).2 (mul_lt_of_lt_one_right hxp ht))
  obtain ⟨c, hc0, hc1, hc2⟩ := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued hG hxp hlt
  have hcp : 0 < w (algebraMap k Ω c) := lt_trans hxp hc1
  have hcΩ : algebraMap k Ω c ≠ 0 := fun h0 => by rw [h0, map_zero] at hcp; exact lt_irrefl _ hcp
  let c' : LocalUniformization.valuationRing k w := ⟨c, (lt_of_lt_of_le hc2 (min_le_left _ _)).le⟩
  let y : valuationRing w K₁ := ⟨(x : Ω) / algebraMap k Ω c, K₁.div_mem x.2.1 (K₁.algebraMap_mem c), by
    rw [map_div₀]; exact div_le_one_of_le₀ hc1.le zero_le⟩
  have hxy : x = c' • y := Subtype.ext (by
    rw [coe_smul]
    change (x : Ω) = algebraMap k Ω c * ((x : Ω) / algebraMap k Ω c)
    rw [mul_div_cancel₀ _ hcΩ])
  have hy : t < w (y : Ω) := by
    change t < w ((x : Ω) / algebraMap k Ω c)
    rw [map_div₀, lt_div_iff₀ hcp, mul_comm]
    exact (lt_div_iff₀ htp).1 (lt_of_lt_of_le hc2 (min_le_right _ _))
  rw [hxy, map_smul, coe_smul, coe_smul, map_mul, map_mul, big y hy]

theorem denseRange {K₁ K₂ : IntermediateField k Ω} (φ : valuationRing w K₁ →ₐ[LocalUniformization.valuationRing k w] valuationRing w K₂) (π' : LocalUniformization.valuationRing k w) (hπ'0 : π' ≠ 0)
    (hφ : ∀ x, w ((φ x : Ω) - x) ≤ w (algebraMap k Ω π'))
    (happ : ∀ r : valuationRing w K₂, ∃ x : valuationRing w K₁, w ((r : Ω) - x) ≤ w (algebraMap k Ω π')) (m : ℕ) :
    ∀ r : valuationRing w K₂, ∃ x : valuationRing w K₁, w ((r : Ω) - φ x) ≤ w (algebraMap k Ω π') ^ m := by
  have hΩ : algebraMap k Ω (π' : k) ≠ 0 := algebraMap_ne_zero hπ'0
  induction m with
  | zero => exact fun r => ⟨0, by rw [map_zero, pow_zero]; simpa using r.2.2⟩
  | succ m ih =>
    intro r
    obtain ⟨x₀, h0⟩ := happ r
    have h1 : w ((r : Ω) - φ x₀) ≤ w (algebraMap k Ω π') := by
      have e : (r : Ω) - φ x₀ = ((r : Ω) - x₀) - ((φ x₀ : Ω) - x₀) := by ring
      rw [e]; exact (w.map_sub _ _).trans (max_le h0 (hφ x₀))
    let r₁ : valuationRing w K₂ := ⟨((r : Ω) - φ x₀) / algebraMap k Ω π',
      K₂.div_mem (K₂.sub_mem r.2.1 (φ x₀).2.1) (K₂.algebraMap_mem _), by
        rw [map_div₀]; exact div_le_one_of_le₀ h1 zero_le⟩
    obtain ⟨x₁, h2⟩ := ih r₁
    refine ⟨x₀ + π' • x₁, ?_⟩
    have e : (r : Ω) - (φ (x₀ + π' • x₁) : valuationRing w K₂) = algebraMap k Ω π' * ((r₁ : Ω) - φ x₁) := by
      rw [map_add, map_smul]
      change (r : Ω) - ((φ x₀ : Ω) + ((π' • φ x₁ : valuationRing w K₂) : Ω)) =
        algebraMap k Ω π' * (((r : Ω) - φ x₀) / algebraMap k Ω π' - φ x₁)
      rw [coe_smul, mul_sub, mul_div_cancel₀ _ hΩ]; ring
    rw [e, map_mul, pow_succ']
    gcongr

theorem abs_comparison (hPhi : IsometricValuationRingHomMem.{u}) (hLift : NewtonLifting.lift.{u, u, u, u}) (hG : by
      first
        | exact (by exact fun {A B : Prop} (_ : A → B) => A : ∀ {A B : Prop}, (A → B) → Prop)
            (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued (v := w.comap (algebraMap k Ω)))
        | exact (by exact fun {A B : Prop} (_ : A → B) => A : ∀ {A B : Prop}, (A → B) → Prop)
            (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued (w := w.comap (algebraMap k Ω)))
        | exact (by exact fun {A B : Prop} (_ : A → B) => A : ∀ {A B : Prop}, (A → B) → Prop)
            (@Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued k _ (w.comap (algebraMap k Ω)))
        | exact (by exact fun {A B : Prop} (_ : A → B) => A : ∀ {A B : Prop}, (A → B) → Prop)
            (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued (k := k) (Ω := Ω) (w := w)))
    (hc : PositiveCharacteristic.IsCompleteValuation w) (hH1 : Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselLemma k Ω w) (Lf LL' KK : IntermediateField k Ω) (hKK : IsClosed w KK)
    (hLL : IsClosed w LL') (hKL : KK ≤ LL') (Cf : LocalUniformization.MonomialChart w Lf) (θf : Ω) (Gf : Polynomial Ω) (hstd : IsStandard w Cf θf Gf)
    (hind : AlgebraicIndependent k (tauConstant w Cf)) {n : ℕ} (e : Fin n ≃ Cf.Index) (τ₁ : Fin n → valuationRing w Lf)
    (hτ₁ : ∀ j, (τ₁ j : Ω) = tauConstant w Cf (e j)) (τ₂ : Fin n → Ω) (hτ₂K : ∀ j, τ₂ j ∈ KK) (hτ₂1 : ∀ j, w (τ₂ j) ≤ 1)
    (a π π' : LocalUniformization.valuationRing k w) (ha : a ≠ 0) (hπ0 : π ≠ 0) (hπ : π = a * π')
    (hlt : w (algebraMap k Ω π) < w (algebraMap k Ω a) ^ 2) (hπ'1 : w (algebraMap k Ω π') < 1)
    (hR : IsLiftable w Lf τ₁ a)
    (H1 : ∀ x : valuationRing w Lf, ∃ r : valuationRing w LL', w ((x : Ω) - r) ≤ w (algebraMap k Ω π))
    (H2 : ∀ r : valuationRing w LL', ∃ x : valuationRing w Lf, w ((r : Ω) - x) ≤ w (algebraMap k Ω π))
    (H3 : ∀ j, w ((τ₁ j : Ω) - τ₂ j) ≤ w (algebraMap k Ω π))
    (hθ : ∃ θ₀ ∈ KK, w (θ₀ - θf) < 1) : LL' ≤ KK := by
  have hind' : AlgebraicIndependent k (fun j => (τ₁ j : Ω)) := by
    have hf : (fun j => (τ₁ j : Ω)) = tauConstant w Cf ∘ e := funext hτ₁
    rw [hf]; exact hind.comp e e.injective
  obtain ⟨φ, hφ1, hφ2⟩ := exists_ambient_lift hLift hc Lf LL' hLL τ₁ (fun j => ⟨τ₂ j, hKL (hτ₂K j), hτ₂1 j⟩) hind' a π π' ha hπ0
    hπ hlt hR H1 H3
  have hπ'0 : π' ≠ 0 := fun h => hπ0 (by rw [hπ, h, mul_zero])
  have hππ' : w (algebraMap k Ω π) ≤ w (algebraMap k Ω π') := by
    rw [hπ]
    change w (algebraMap k Ω ((a : k) * (π' : k))) ≤ _
    rw [map_mul, map_mul]
    exact mul_le_of_le_one_left zero_le a.2
  have hnorm := norm_eq hG φ hπ'1 hφ2
  have hin : ∀ x, (φ x : Ω) ∈ KK := hPhi k Ω w hH1 Lf LL' KK Cf θf Gf hstd hKK φ hnorm
    (fun x => lt_of_le_of_lt (hφ2 x) hπ'1) (fun i t ht => by
      have htt : t = τ₁ (e.symm i) := Subtype.ext (by rw [ht, hτ₁, Equiv.apply_symm_apply])
      rw [htt, hφ1]; exact hτ₂K _) hθ
  have hint : ∀ z ∈ LL', w z ≤ 1 → z ∈ KK := fun z hz h1 => hKK z fun ε hε => by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hπ'1
    obtain ⟨x, hx⟩ := denseRange φ π' hπ'0 hφ2 (fun r => let ⟨x, hx⟩ := H2 r; ⟨x, hx.trans hππ'⟩) m ⟨z, hz, h1⟩
    exact ⟨φ x, hin x, lt_of_le_of_lt hx hm⟩
  intro z hz
  rcases le_total (w z) 1 with h | h
  · exact hint z hz h
  · have hzi := hint z⁻¹ (LL'.inv_mem hz) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
    rw [← inv_inv z]; exact KK.inv_mem hzi

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift
