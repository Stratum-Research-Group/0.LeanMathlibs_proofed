import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.AdicAmbientComparison.LevelZero
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.AdicAmbientComparison.ComparisonMapMem
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.AdicAmbientComparison.IndependenceOfChoice
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting IntermediateField

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift

theorem exists_constants {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hG : (fun (P : Prop) (_ : P → ∀ {a b : ℝ≥0}, 0 < a → a < b →
        ∃ x : k, x ≠ 0 ∧ a < w (algebraMap k Ω x) ∧ w (algebraMap k Ω x) < b) => P) _
        (fun h => Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued h))
    {H ρ : ℝ≥0} (hH : 1 < H) (hρ0 : 0 < ρ) (hρ : ρ * H ^ 8 < 1) :
    ∃ a π π' : LocalUniformization.valuationRing k w, a ≠ 0 ∧ π ≠ 0 ∧ π = a * π' ∧ w (algebraMap k Ω π) < w (algebraMap k Ω a) ^ 2 ∧
      w (algebraMap k Ω π') < 1 ∧ w (algebraMap k Ω a) * H ^ 3 ≤ 1 ∧ ρ ≤ w (algebraMap k Ω π) := by
  have hH0 : 0 < H := lt_trans one_pos hH
  have h3 : 0 < H ^ 3 := pow_pos hH0 3
  have h4 : 0 < H ^ 4 := pow_pos hH0 4
  have h8 : 0 < H ^ 8 := pow_pos hH0 8
  obtain ⟨a, ha0, ha1, ha2⟩ := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued hG (a := 1 / H ^ 4) (b := 1 / H ^ 3) (div_pos one_pos h4)
    (one_div_lt_one_div_of_lt h3 (pow_lt_pow_right₀ hH (by norm_num)))
  obtain ⟨π, hπ0, hπ1, hπ2⟩ := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued hG (a := ρ) (b := 1 / H ^ 8) hρ0 ((lt_div_iff₀ h8).2 hρ)
  have haH : w (algebraMap k Ω a) * H ^ 3 ≤ 1 := ((lt_div_iff₀ h3).1 ha2).le
  have ha_le : w (algebraMap k Ω a) ≤ 1 :=
    le_trans (le_mul_of_one_le_right zero_le (one_le_pow₀ hH.le)) haH
  have hlt : w (algebraMap k Ω π) < w (algebraMap k Ω a) ^ 2 := by
    refine lt_trans hπ2 ?_
    have e : (1 / H ^ 4) ^ 2 = 1 / H ^ 8 := by rw [div_pow, one_pow, ← pow_mul]
    rw [← e]
    exact pow_lt_pow_left₀ ha1 zero_le two_ne_zero
  have hap : 0 < w (algebraMap k Ω a) := lt_trans (div_pos one_pos h4) ha1
  have hπa : w (algebraMap k Ω π) < w (algebraMap k Ω a) :=
    lt_of_lt_of_le hlt (pow_le_of_le_one zero_le ha_le two_ne_zero)
  have hπ' : w (algebraMap k Ω (π / a)) < 1 := by
    rw [map_div₀, map_div₀]
    exact (div_lt_one hap).2 hπa
  refine ⟨⟨a, ha_le⟩, ⟨π, (hπa.trans_le ha_le).le⟩, ⟨π / a, hπ'.le⟩, fun h => ha0 (congrArg Subtype.val h),
    fun h => hπ0 (congrArg Subtype.val h), Subtype.ext ?_, hlt, hπ', haH, hπ1.le⟩
  change π = a * (π / a)
  rw [mul_div_cancel₀ _ ha0]

theorem compare_eq : ComparisonImplication.{u} := by
  intro hA hLift p _ k _ _ Ω _ _ _ w _ hG K K' n H LL Lf Cf e τ₂ θ π₀ x0 S1 N2 S2 τ₂f KK LL' hτ₂f D' D1
  have : IsAlgClosed (tiltMaximalIdeal p w) := TiltOfAlgebraicClosure.tiltAlgClosure_isAlgClosed
  have hGf := TiltOfAlgebraicClosure.tilt_isAlgClosedNontrivialCountableValued (p := p) hG
  have hH1 : Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselLemma (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w) (tiltFieldValuation p w) :=
    Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting.exists_root_of_simple_root_residue p (tiltFieldValuation p w) (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) Fact.out (TiltOfAlgebraicClosure.isTilt_tilt hG)
  obtain ⟨E, τ, τf, -, -, hτf, D⟩ := S1.datum
  obtain ⟨hvff, hthick, hLfLL, hdense, -, -, -⟩ := S1.model
  obtain ⟨G, θf, Gf, -, hstd, -, -, hθ4⟩ := S2.std
  have hτK : ∀ i, untiltField p w (τf i) ∈ K := fun i => by rw [hτf]; exact (τ i).2.1
  have hKK₁ : K ≤ K ⊔ k⟮θ⟯ := le_sup_left
  have hτ₂K₁ : ∀ i, untiltField p w (τ₂f i) ∈ K ⊔ k⟮θ⟯ := fun i => by rw [hτ₂f]; exact hKK₁ (τ₂ i).2.1
  have hρ1 := sqrtNormP_lt_one (p := p) (w := w)
  have hpρ := norm_p_le_sqrtNormP (p := p) (w := w)
  have hKL : KK ≤ LL' := by
    have hint : ∀ z ∈ KK, tiltFieldValuation p w z ≤ 1 → z ∈ LL' := fun z hz h1 =>
      (D1.ring z h1).2 (flatValuationRing_mono p w (tiltFieldValuation p w) (untiltField p w) S2.le τ₂f ((D'.ring z h1).1 hz))
    intro z hz
    rcases le_total (tiltFieldValuation p w z) 1 with h | h
    · exact hint z hz h
    · have hi := hint z⁻¹ (KK.inv_mem hz) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
      rw [← inv_inv z]
      exact LL'.inv_mem hi
  refine le_antisymm hKL ?_
  have hH : 1 < H := by
    by_contra h
    exact absurd S1.eta.1.1 (not_lt.2 (pow_le_one₀ zero_le (not_lt.1 h)))
  have hρH : tiltToQuotient p w * H ^ 8 < 1 := by
    have h2 : (tiltToQuotient p w * H ^ 8) ^ 2 < 1 := by
      rw [mul_pow, sqrtNormP_sq, mul_comm]
      refine lt_of_le_of_lt ?_ S1.eta.2
      exact mul_le_mul' (pow_le_pow_right₀ (one_le_pow₀ hH.le) (by norm_num)) le_rfl
    exact (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).1 h2
  obtain ⟨a, π, π', ha, hπ0, hπ, hlt, hπ'1, haH, hρπ⟩ := exists_constants hGf hH sqrtNormP_pos hρH
  let τ₁ : Fin n → valuationRing (tiltFieldValuation p w) Lf := fun j => ⟨tauConstant (tiltFieldValuation p w) Cf (e j), constant_mem Cf (e j)⟩
  have hR := hA p (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w) (tiltFieldValuation p w) hGf Lf Cf H hvff hthick hH S1.eps S1.pi n e τ₁
    (fun _ => rfl) a haH
  have hind := independent_of_choice (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w) (tiltFieldValuation p w) Lf Cf ((Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.MonomialDenominators.isEtaleSemistableChart_standardSemistableRing hGf).1 Lf Cf).1
  have hτ₂1 : ∀ j, tiltFieldValuation p w (τ₂f j) ≤ 1 := fun j => by rw [← norm_fracSharp, hτ₂f]; exact (τ₂ j).2.2
  have hτ₂KK : ∀ j, τ₂f j ∈ KK := by
    obtain ⟨t, -, ht, -⟩ := D'.der
    exact fun j => ht j ▸ (t j).2
  have hθf1 : tiltFieldValuation p w θf ≤ 1 := (theta_mem Cf hstd).2
  have hθ4' : w (untiltField p w θf - θ) < 1 :=
    (pow_lt_one_iff_of_nonneg zero_le (by norm_num : (4 : ℕ) ≠ 0)).1 (lt_of_le_of_lt hθ4 MixedCharValuedField.wp_lt)
  have hθ1 : w θ ≤ 1 := by
    have eq : θ = untiltField p w θf - (untiltField p w θf - θ) := by ring
    rw [eq]
    exact (w.map_sub _ _).trans (max_le (by rw [norm_fracSharp]; exact hθf1) hθ4'.le)
  have hθK' : θ ∈ K' := by rw [S2.gen]; exact subset_adjoin k _ (Or.inr rfl)
  have hθ : ∃ θ₀ ∈ KK, tiltFieldValuation p w (θ₀ - θf) < 1 := by
    obtain ⟨θ₀, h1, h2, h3⟩ := TiltDatum.surjective_at_zero D' hθK' hθ1
    refine ⟨θ₀, h1, lt_of_le_of_lt (valuation_sub_le h2 hθf1) (max_lt ?_ MixedCharValuedField.wp_lt)⟩
    have eq : untiltField p w θ₀ - untiltField p w θf = (untiltField p w θ₀ - θ) - (untiltField p w θf - θ) := by ring
    rw [eq]
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt (lt_of_le_of_lt h3 hρ1) hθ4')
  refine abs_comparison apply_mem hLift hGf isComplete_fracValuation hH1 Lf LL' KK D'.closed D1.closed hKL Cf θf Gf hstd hind e τ₁
    (fun _ => rfl) τ₂f hτ₂KK hτ₂1 a π π' ha hπ0 hπ hlt hπ'1 hR ?_ ?_ ?_ hθ
  · intro x
    obtain ⟨b, hb, hb1, h1⟩ := flat_zero hτK ((D.ring x x.2.2).1 (hLfLL x.2.1))
    obtain ⟨z, hz, hz1, h2⟩ := TiltDatum.surjective_at_zero D1 (hKK₁ hb) hb1
    refine ⟨⟨z, hz, hz1⟩, le_trans ((valuation_sub_le x.2.2 hz1).trans (max_le ?_ hpρ)) hρπ⟩
    have eq : untiltField p w x - untiltField p w z = (untiltField p w x - b) - (untiltField p w z - b) := by ring
    rw [eq]
    exact (w.map_sub _ _).trans (max_le h1 h2)
  · intro r
    obtain ⟨b, hb, hb1, h1⟩ := flat_zero hτ₂K₁ ((D1.ring r r.2.2).1 r.2.1)
    obtain ⟨c, hc, h2⟩ := (S2.sub hb).2 (tiltToQuotient p w) sqrtNormP_pos
    have hc1 : w c ≤ 1 := by
      have eq : c = b - (b - c) := by ring
      rw [eq]
      exact (w.map_sub _ _).trans (max_le hb1 (h2.le.trans hρ1.le))
    obtain ⟨z, hz, hz1, h3⟩ := TiltDatum.surjective_at_zero D hc hc1
    obtain ⟨y, hy, h4⟩ := hdense z hz (tiltToQuotient p w) sqrtNormP_pos
    have hy1 : tiltFieldValuation p w y ≤ 1 := by
      have eq : y = z - (z - y) := by ring
      rw [eq]
      exact (Valuation.map_sub _ _ _).trans (max_le hz1 (h4.le.trans hρ1.le))
    refine ⟨⟨y, hy, hy1⟩, le_trans ?_ hρπ⟩
    have e1 : (r : tiltMaximalIdeal p w) - y = ((r : tiltMaximalIdeal p w) - z) + (z - y) := by ring
    change tiltFieldValuation p w ((r : tiltMaximalIdeal p w) - y) ≤ _
    rw [e1]
    refine (Valuation.map_add _ _ _).trans (max_le ((valuation_sub_le r.2.2 hz1).trans (max_le ?_ hpρ)) h4.le)
    have eq : untiltField p w r - untiltField p w z = ((untiltField p w r - b) + (b - c)) - (untiltField p w z - c) := by ring
    rw [eq]
    exact (w.map_sub _ _).trans (max_le ((w.map_add _ _).trans (max_le h1 h2.le)) h3)
  · intro j
    refine le_trans ((valuation_sub_le (τ₁ j).2.2 (hτ₂1 j)).trans (max_le ?_ hpρ)) hρπ
    rw [hτ₂f]
    exact sq_le_iff.1 (N2 j)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift
