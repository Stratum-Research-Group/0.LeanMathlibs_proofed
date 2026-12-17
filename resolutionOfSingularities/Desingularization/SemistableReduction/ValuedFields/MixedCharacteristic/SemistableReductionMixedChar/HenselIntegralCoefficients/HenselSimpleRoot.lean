import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.WildInertia.SemistableReductionAlongTowers
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.DerivationsAtZero.Derivation
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BinomialValuationBounds.Basic
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgebraicallyClosedValuedField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SimpleAdjunctionBound
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.HenselRoots

open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.DerivationReduction

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {L : IntermediateField k Ω}

theorem intCoeff_C {e : L} (he : w (e : Ω) ≤ 1) : HasIntegralCoeffs w (C e) := fun i => by
  rw [coeff_C]
  split_ifs
  · exact he
  · simp

theorem intCoeff_sub {f g : L[X]} (hf : HasIntegralCoeffs w f) (hg : HasIntegralCoeffs w g) : HasIntegralCoeffs w (f - g) := fun i => by
  rw [coeff_sub]
  exact (w.map_sub _ _).trans (max_le (hf i) (hg i))

theorem intCoeff_X_sub_C {c : L} (hc : w (c : Ω) ≤ 1) : HasIntegralCoeffs w (X - C c) :=
  intCoeff_sub (fun i => by rw [coeff_X]; split_ifs <;> simp) (intCoeff_C hc)

theorem intCoeff_derivative {f : L[X]} (hf : HasIntegralCoeffs w f) : HasIntegralCoeffs w (derivative f) := fun i => by
  rw [coeff_derivative]
  have e : ((f.coeff (i + 1) * ((i : L) + 1) : L) : Ω) = (f.coeff (i + 1) : Ω) * ((i + 1 : ℕ) : Ω) := by
    push_cast
    rfl
  rw [e, map_mul]
  exact mul_le_one' (hf _) (RootCloseness.valuation_natCast_le_one w _)

theorem exists_den (F : L[X]) : ∃ d : L, d ≠ 0 ∧ w (d : Ω) ≤ 1 ∧ HasIntegralCoeffs w (C d * F) := by
  classical
  by_cases hF : ∀ i, w (F.coeff i : Ω) ≤ 1
  · exact ⟨1, one_ne_zero, by simp, by rw [map_one, one_mul]; exact hF⟩
  · push Not at hF
    obtain ⟨i₀, hi₀⟩ := hF
    have hne : F.support.Nonempty := ⟨i₀, mem_support_iff.2 fun h => by rw [h] at hi₀; simp at hi₀⟩
    obtain ⟨j, hj, hmax⟩ := F.support.exists_max_image (fun i => w (F.coeff i : Ω)) hne
    have hj0 : F.coeff j ≠ 0 := mem_support_iff.1 hj
    have hall : ∀ i, w (F.coeff i : Ω) ≤ w (F.coeff j : Ω) := by
      intro i
      by_cases hi : i ∈ F.support
      · exact hmax i hi
      · rw [notMem_support_iff.1 hi]
        simp
    refine ⟨(F.coeff j)⁻¹, inv_ne_zero hj0, ?_, fun i => ?_⟩
    · change w ((F.coeff j : Ω))⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (hi₀.le.trans (hall i₀))
    · rw [coeff_C_mul]
      change w (((F.coeff j : L) : Ω)⁻¹ * (F.coeff i : Ω)) ≤ 1
      rw [map_mul, map_inv₀]
      exact inv_mul_le_one_of_le₀ (hall i) zero_le

theorem frac_of_isRoot {θ : Ω} {g : L[X]} (hg : HasIntegralCoeffs w g) (hgθ : aeval θ g = 0) (hg' : w (aeval θ (derivative g)) = 1) (hθ : w θ ≤ 1)
    (hlim : ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ L, w (θ - c) < ε) (F : L[X]) (hx : w (aeval θ F) ≤ 1) :
    ∃ a b : L[X], HasIntegralCoeffs w a ∧ HasIntegralCoeffs w b ∧ w (aeval θ b) = 1 ∧ aeval θ F * aeval θ b = aeval θ a := by
  obtain ⟨d, hd0, hd1, hF₁⟩ := exists_den (w := w) F
  have hdΩ : (d : Ω) ≠ 0 := fun h => hd0 (Subtype.ext h)
  have hwd : 0 < w (d : Ω) := pos_iff_ne_zero.2 (by simpa using hdΩ)
  obtain ⟨c, hcL, hc⟩ := hlim _ hwd
  let cL : L := ⟨c, hcL⟩
  have hc1 : w (cL : Ω) ≤ 1 := by
    have : c = θ - (θ - c) := by ring
    change w c ≤ 1
    rw [this]
    exact (w.map_sub _ _).trans (max_le hθ (hc.le.trans hd1))
  have hm : (X - C cL : L[X]).Monic := monic_X_sub_C cL
  have hXc := intCoeff_X_sub_C (w := w) hc1
  set F₁ : L[X] := C d * F with hF₁def
  set Q := F₁ /ₘ (X - C cL) with hQdef
  set H := g /ₘ (X - C cL) with hHdef
  have hQ : HasIntegralCoeffs w Q := coeffs_divByMonic hF₁ hXc hm
  have hH : HasIntegralCoeffs w H := coeffs_divByMonic hg hXc hm
  have eF : C (F₁.eval cL) + (X - C cL) * Q = F₁ := by
    rw [← modByMonic_X_sub_C_eq_C_eval]
    exact modByMonic_add_div _ _
  have eg : C (g.eval cL) + (X - C cL) * H = g := by
    rw [← modByMonic_X_sub_C_eq_C_eval]
    exact modByMonic_add_div _ _
  have eFθ : ((F₁.eval cL : L) : Ω) + (θ - c) * aeval θ Q = aeval θ F₁ := by
    have := congrArg (aeval θ) eF
    simpa [cL] using this
  have egθ : ((g.eval cL : L) : Ω) + (θ - c) * aeval θ H = 0 := by
    have := congrArg (aeval θ) eg
    rw [hgθ] at this
    simpa [cL] using this
  have hQθ := valuation_aeval_le_one hQ hθ
  have hHθ' := valuation_aeval_le_one (intCoeff_derivative hH) hθ
  have hHθ : w (aeval θ H) = 1 := by
    have h1 := congrArg (fun q => aeval θ (derivative q)) eg
    simp only [derivative_C, zero_add, derivative_mul, derivative_X, sub_zero, one_mul, map_add,
      map_mul, map_sub, aeval_X, aeval_C] at h1
    have h2 : w ((θ - c) * aeval θ (derivative H)) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hHθ') (hc.trans_le hd1)
    have h3 : aeval θ H = aeval θ (derivative g) - (θ - c) * aeval θ (derivative H) := by
      rw [← h1]
      change _ = aeval θ H + (θ - c) * _ - _
      ring
    rw [h3, Valuation.map_sub_eq_of_lt_left w (by rw [hg']; exact h2), hg']
  have hgc : w ((g.eval cL : L) : Ω) ≤ w (d : Ω) := by
    have : ((g.eval cL : L) : Ω) = - ((θ - c) * aeval θ H) := by
      rw [eq_neg_iff_add_eq_zero]
      exact egθ
    rw [this, Valuation.map_neg, map_mul, hHθ, mul_one]
    exact hc.le
  have hF₁θ : aeval θ F₁ = (d : Ω) * aeval θ F := by
    rw [hF₁def, map_mul, aeval_C]
    rfl
  have hFc : w ((F₁.eval cL : L) : Ω) ≤ w (d : Ω) := by
    have : ((F₁.eval cL : L) : Ω) = (d : Ω) * aeval θ F - (θ - c) * aeval θ Q := by
      rw [← hF₁θ, ← eFθ]
      ring
    rw [this]
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_of_le_one_right zero_le hx
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le hQθ).trans hc.le
  have hdiv : ∀ {e : L}, w (e : Ω) ≤ w (d : Ω) → w ((e / d : L) : Ω) ≤ 1 := by
    intro e he
    change w ((e : Ω) / (d : Ω)) ≤ 1
    rw [map_div₀]
    exact div_le_one_of_le₀ he zero_le
  refine ⟨C (F₁.eval cL / d) * H - C (g.eval cL / d) * Q, H,
    intCoeff_sub (coeffs_mul (intCoeff_C (hdiv hFc)) hH) (coeffs_mul (intCoeff_C (hdiv hgc)) hQ), hH, hHθ, ?_⟩
  simp only [map_sub, map_mul, aeval_C]
  change _ = ((F₁.eval cL : L) : Ω) / (d : Ω) * aeval θ H - ((g.eval cL : L) : Ω) / (d : Ω) * aeval θ Q
  have h4 : ((F₁.eval cL : L) : Ω) = (d : Ω) * aeval θ F - (θ - c) * aeval θ Q := by
    rw [← hF₁θ, ← eFθ]
    ring
  have h5 : ((g.eval cL : L) : Ω) = - ((θ - c) * aeval θ H) := by
    rw [eq_neg_iff_add_eq_zero]
    exact egθ
  rw [h4, h5]
  field_simp
  ring

theorem exists_root_hensel_simple [CharZero k] [IsAlgClosed Ω]
    (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) : FieldTowers.ExistsSimpleGeneratorOfHenselization (k := k) w := by
  intro L E hE
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.of_perfectField k
  have hmemE : ∀ x : Ω, x ∈ E ↔ x ∈ henselization w L := fun x => by rw [← hE]; rfl
  refine ⟨fun x hx => (hmemE x).2 ⟨isSeparable_algebraMap (⟨x, hx⟩ : L), fun ε hε => ⟨x, hx, by rw [sub_self, map_zero]; exact hε⟩⟩,
    fun s hs => ?_⟩
  obtain ⟨A, G, θ₀, θ, -, -, hA1, ⟨-, hcoef, hθ₀, hGθ, hG', hθθ₀⟩, hθh, hGe, hsθ⟩ :=
    ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_of_lift (Or.inr hG) L s (fun x hx => (hmemE x).1 (hs x hx).1)
  have hint : IsIntegral L θ := hθh.1.isIntegral
  have hθ1 : w θ ≤ 1 := by
    have : θ = (θ - θ₀) + θ₀ := by ring
    rw [this]
    exact (w.map_add _ _).trans (max_le hθθ₀.le (hA1 _ hθ₀))
  have hg : HasIntegralCoeffs w (minpoly L θ) := fun i => hA1 _ (by
    have := hcoef i
    rw [hGe, coeff_map] at this
    exact this)
  have hg' : w (aeval θ (derivative (minpoly L θ))) = 1 := by
    rw [hGe, derivative_map, eval_map_algebraMap] at hG'
    exact hG'
  refine ⟨θ, (hmemE θ).2 hθh, hint, hg, fun x hx => ?_⟩
  obtain ⟨P, -, hxP⟩ := AdditiveCurves.SeparableValuationBounds.mem_sup_adjoin_simple hint (hsθ x hx)
  obtain ⟨a, b, ha, hb, hb1, hab⟩ := frac_of_isRoot hg (minpoly.aeval L θ) hg' hθ1 hθh.2 P (hxP ▸ (hs x hx).2)
  exact ⟨a, b, ha, hb, hb1, hxP ▸ hab⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.HenselRoots
