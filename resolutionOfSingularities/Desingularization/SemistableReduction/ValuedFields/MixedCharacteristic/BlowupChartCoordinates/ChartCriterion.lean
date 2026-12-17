import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BlowupChartCoordinates.ChartCoordinates
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AlgebraicValuationBound
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy

theorem exists_chart_of_criterion : IsSufficient.{u} := by
  intro p _ k _ _ Ω _ _ _ w _ hG K' K₁ n E τ τf KK LL' hle hGB hτK' hsh hD' hD₁ heq
  have hp : w (p : Ω) < 1 := Tilting.MixedCharValuedField.wp_lt
  have hp0 : w (p : Ω) ≠ 0 := Tilting.MixedCharValuedField.wp_ne
  have hshK' : ∀ i, Tilting.untiltField p w (τf i) ∈ K' := fun i => by rw [hsh i]; exact hτK' i
  have hshK₁ : ∀ i, Tilting.untiltField p w (τf i) ∈ K₁ := fun i => hle (hshK' i)
  have : IsAlgClosed k := hG.1
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (p : k) (n := 2) (by norm_num)
  set γ : Ω := algebraMap k Ω c with hγ
  have hγ2 : w γ ^ 2 = w (p : Ω) := by rw [← map_pow, hγ, ← map_pow, hc, map_natCast]
  have hγ1 : w γ < 1 := lt_one_of_pow_le hp hγ2.le
  have hγ0 : w γ ≠ 0 := fun h => hp0 (by rw [← hγ2, h]; simp)
  have hγne : γ ≠ 0 := (Valuation.ne_zero_iff w).1 hγ0
  have step1 : ∀ a ∈ K₁, w a ≤ 1 → ∃ a' ∈ K', w (a - a') ≤ w γ := by
    intro a ha ha1
    obtain ⟨z, hz, hza⟩ := hD₁.onto 0 a (by rw [level_zero p _ hshK₁]; exact ha) ha1
    rw [cmp_zero] at hza
    have hzK : z ∈ IsFlatOverValuationRing p w (Tilting.tiltFieldValuation p w) (Tilting.untiltField p w) K' τf :=
      (hD'.ring z hz.1).1 (heq ▸ (hD₁.ring z hz.1).2 hz)
    obtain ⟨a', ha', hn⟩ := exists_close_of_flat hshK' hzK
    refine ⟨a', ha', ?_⟩
    have h1 : w (Tilting.untiltField p w z - a) ≤ w γ :=
      (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 (by rw [hγ2]; exact hza)
    have h2 : w (Tilting.untiltField p w z - a') ≤ w γ :=
      (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 (by rw [hγ2]; exact hn)
    rw [show a - a' = (Tilting.untiltField p w z - a') - (Tilting.untiltField p w z - a) by ring]
    exact (w.map_sub _ _).trans (max_le h2 h1)
  have step2 : ∀ m : ℕ, ∀ a ∈ K₁, w a ≤ 1 → ∃ a' ∈ K', w (a - a') ≤ w γ ^ m := by
    intro m
    induction m with
    | zero => intro a _ ha1; exact ⟨0, zero_mem _, by simpa using ha1⟩
    | succ m ih =>
      intro a ha ha1
      obtain ⟨a₁, ha₁, h1⟩ := step1 a ha ha1
      obtain ⟨b', hb', h2⟩ := ih ((a - a₁) / γ)
        (K₁.div_mem (K₁.sub_mem ha (hle ha₁)) (K₁.algebraMap_mem c))
        (by rw [map_div₀]; exact div_le_one_of_le₀ h1 zero_le)
      refine ⟨a₁ + γ * b', K'.add_mem ha₁ (K'.mul_mem (K'.algebraMap_mem c) hb'), ?_⟩
      rw [show a - (a₁ + γ * b') = γ * ((a - a₁) / γ - b') by field_simp; ring, map_mul, pow_succ']
      exact mul_le_mul' le_rfl h2
  have clos1 : ∀ a ∈ K₁, w a ≤ 1 → ∀ ε : ℝ≥0, 0 < ε → ∃ a' ∈ K', w (a - a') < ε := by
    intro a ha ha1 ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hγ1
    obtain ⟨a', ha', h⟩ := step2 m a ha ha1
    exact ⟨a', ha', h.trans_lt hm⟩
  have hTranscendenceBasis := hGB.1
  have hsep : ∀ a : K₁, IsSeparable K' (a : Ω) := fun a => by
    have h1 := hTranscendenceBasis.isAlgebraic_field
    have : CharZero (adjoin k (Set.range fun i => Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.toField (τ i))) :=
      charZero_of_injective_algebraMap (algebraMap k _).injective
    have h2 : IsSeparable (adjoin k (Set.range fun i => Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.toField (τ i))) a :=
      (minpoly.irreducible (h1.isAlgebraic a).isIntegral).separable
    have h3 := AdditiveCurves.SeparableValuationBounds.isSeparable_transfer K₁ _ h2
    refine Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.SeparableTowerInduction.isSeparable_mono ?_ h3
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hτK' i
  intro a ha
  refine ⟨hsep ⟨a, ha⟩, fun ε hε => ?_⟩
  by_cases ha0 : a = 0
  · exact ⟨0, zero_mem _, by rw [ha0]; simpa using hε⟩
  have hwa : 0 < w a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha0)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hwa) hγ1
  have hγN : 0 < w γ ^ N := pow_pos (pos_iff_ne_zero.2 hγ0) N
  obtain ⟨a', ha', h⟩ := clos1 (γ ^ N * a) (K₁.mul_mem (pow_mem (K₁.algebraMap_mem c) N) ha)
    (by
      rw [map_mul, map_pow]
      calc w γ ^ N * w a ≤ (w a)⁻¹ * w a := mul_le_mul' hN.le le_rfl
        _ = 1 := inv_mul_cancel₀ hwa.ne')
    (ε * w γ ^ N) (mul_pos hε hγN)
  refine ⟨a' / γ ^ N, K'.div_mem ha' (pow_mem (K'.algebraMap_mem c) N), ?_⟩
  have e : a - a' / γ ^ N = (γ ^ N * a - a') / γ ^ N := by field_simp
  rw [e, map_div₀, map_pow]
  exact (div_lt_iff₀ hγN).2 h

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
