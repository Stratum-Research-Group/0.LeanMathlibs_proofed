import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GaussNormBounds.ShapeEvaluation
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GaussNormBounds.HenselianInvariance
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem eval_lt {P : Polynomial Ω} (h : ∀ n, w (P.coeff n) < 1) {z : Ω} (hz : w z ≤ 1) : w (P.eval z) < 1 := by
  rw [eval_eq_sum_range]
  refine w.map_sum_lt one_ne_zero fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hz)).trans_lt (h i)

theorem coeff_derivative_lt {P : Polynomial Ω} (h : ∀ n, w (P.coeff n) < 1) (n : ℕ) :
    w ((derivative P).coeff n) < 1 := by
  rw [coeff_derivative, map_mul]
  have h1 : w ((n : Ω) + 1) ≤ 1 := by exact_mod_cast AdditiveCurves.SeparableValuationBounds.valuation_natCast_le_one (w := w) (n + 1)
  exact (mul_le_of_le_one_right zero_le h1).trans_lt (h _)

theorem slice_lt {Sm S : Set Ω} (hSm : ∀ a ∈ Sm, w a < 1) (hS : ∀ a ∈ S, w a ≤ 1) :
    ∀ g ∈ Algebra.adjoin (valuationRing k w) (Sm ∪ S), w g ≤ 1 ∧
      ∃ g0 ∈ Algebra.adjoin (valuationRing k w) S, w g0 ≤ 1 ∧ w (g - g0) < 1 := by
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ha | ha
    · exact ⟨(hSm a ha).le, 0, zero_mem _, by simp, by simpa using hSm a ha⟩
    · exact ⟨hS a ha, a, Algebra.subset_adjoin ha, hS a ha, by simp⟩
  | algebraMap c =>
    exact ⟨ToricRefinement.valuation_le_one_of_isIntegral c, _, Subalgebra.algebraMap_mem _ c, ToricRefinement.valuation_le_one_of_isIntegral c, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨ha, a0, ha0, ha1, haT⟩ := iha
    obtain ⟨hb, b0, hb0, hb1, hbT⟩ := ihb
    refine ⟨(w.map_add _ _).trans (max_le ha hb), a0 + b0, add_mem ha0 hb0,
      (w.map_add _ _).trans (max_le ha1 hb1), ?_⟩
    rw [show a + b - (a0 + b0) = (a - a0) + (b - b0) by ring]
    exact w.map_add_lt haT hbT
  | mul a b _ _ iha ihb =>
    obtain ⟨ha, a0, ha0, ha1, haT⟩ := iha
    obtain ⟨hb, b0, hb0, hb1, hbT⟩ := ihb
    refine ⟨by rw [map_mul]; exact mul_le_one' ha hb, a0 * b0, mul_mem ha0 hb0,
      by rw [map_mul]; exact mul_le_one' ha1 hb1, ?_⟩
    rw [show a * b - a0 * b0 = (a - a0) * b + a0 * (b - b0) by ring]
    refine w.map_add_lt ?_ ?_
    · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hb).trans_lt haT
    · rw [map_mul]; exact (mul_le_of_le_one_left zero_le ha1).trans_lt hbT

end

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω}

theorem sub_lt_of_isAlgClosedNontrivialCountableValued {p : ℕ} (hp : p.Prime) (hS : MixedCharacteristic.HenselianCase.LocalReduction.SemistableReductionSetting p w C) {K : IntermediateField C Ω}
    (𝒞 : MonomialChart w K) (hV : IsValuedFunctionFieldOverGround C (restrict w K)) (hc : 𝒞.c = 0) : LocalUniformizationAbove w K := by
  classical
  have : IsAlgClosed Ω := hS.2.1
  have : CharZero Ω := hS.1.1
  have : CharZero C := ((algebraMap C Ω).charZero_iff (algebraMap C Ω).injective).2 inferInstance
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField C := InfinitePerfectField.of_perfectField C
  have hg := hS.2.2.2
  have hw : trivialValuation C Ω w := Or.inr hg
  have hB := AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw
  obtain ⟨hH1, hH2⟩ := exists_root_of_isHenselian hw
  obtain ⟨-, θ, G, hGm, hGc, hGθ, hG'θ, -, hR⟩ := ValuationCharts.ChartConstruction.standard_form hg K 𝒞
  have hpre : modelShape w C 𝒞.x 𝒞.W := ⟨𝒞.valIndep, fun P h1 h2 => 𝒞.resIndep P h1 h2, trivial⟩
  have hW1 : ∀ l, w (𝒞.W l) ≤ 1 := fun l => (valuation_eq_valuation hpre l).le
  have hB0 : 𝒞.base ≤ Algebra.adjoin (valuationRing C w) ((insert 𝒞.x0 (Set.range 𝒞.x)) ∪ Set.range 𝒞.W) :=
    Algebra.adjoin_mono (by
      rintro a (rfl | ⟨(i | j | l), rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨i, rfl⟩)
      · exact absurd j.2 (by omega)
      · exact Or.inr ⟨l, rfl⟩)
  have hsl := fun i => slice_lt (k := C) (w := w)
    (by rintro a (rfl | ⟨i, rfl⟩)
        · exact 𝒞.x0_mem.2
        · exact (𝒞.x_mem i).2)
    (by rintro a ⟨l, rfl⟩; exact hW1 l) _ (hB0 (hGc i))
  have hG1 : ∀ i, w (G.coeff i) ≤ 1 := fun i => (hsl i).1
  have hq : ∀ i, ∃ q : MvPolynomial (Fin 𝒞.s) (valuationRing C w), w (G.coeff i - shapeEvaluation w C 𝒞.W q) < 1 := fun i => by
    obtain ⟨g0, hg0, -, hlt⟩ := (hsl i).2
    rw [Algebra.adjoin_range_eq_range_aeval] at hg0
    obtain ⟨q, rfl⟩ := hg0
    refine ⟨q, ?_⟩
    rw [shapeEvaluation, HenselLiftReduction.comp_map_sub]
    exact hlt
  choose q hq using hq
  set N := G.natDegree with hN
  set T' : Polynomial (MvPolynomial (Fin 𝒞.s) (valuationRing C w)) := ∑ i ∈ Finset.range N, Polynomial.monomial i (q i) with hT'
  have hT'c : ∀ n, T'.coeff n = if n < N then q n else 0 := by
    intro n; simp only [hT', finsetSum_coeff, Polynomial.coeff_monomial_apply,
      Finset.sum_ite_eq', Finset.mem_range]
  have hP'm : (X ^ N + T').Monic := monic_X_pow_add ((degree_lt_iff_coeff_zero _ _).2 fun m hm => by
    rw [hT'c, if_neg (not_lt.2 hm)])
  set P : Polynomial (MvPolynomial (Fin 𝒞.s) C) := (X ^ N + T').map (MvPolynomial.map (valuationRing C w).subtype) with hP
  have hPm : P.Monic := hP'm.map _
  set Pw : Polynomial Ω := P.map (evalWeight C 𝒞.W) with hPw
  have hPwc : ∀ n, Pw.coeff n = shapeEvaluation w C 𝒞.W ((X ^ N + T').coeff n) := fun n => by
    rw [hPw, hP, coeff_map, coeff_map]; rfl
  have hevO1 : ∀ f, w (shapeEvaluation w C 𝒞.W f) ≤ 1 := fun f =>
    AbhyankarValuation.eval_le w C 𝒞.W _ (fun d => by rw [MvPolynomial.coeff_map]; exact (f.coeff d).2) hW1
  have hPw1 : ∀ n, w (Pw.coeff n) ≤ 1 := fun n => by rw [hPwc]; exact hevO1 _
  have hΔ : ∀ n, w ((G - Pw).coeff n) < 1 := by
    intro n
    rw [coeff_sub, hPwc, coeff_add, coeff_X_pow, hT'c]
    rcases lt_trichotomy n N with h | h | h
    · rw [if_neg h.ne, if_pos h, zero_add]; exact hq n
    · rw [if_pos h, if_neg (by omega), add_zero, map_one, h, hN, hGm.coeff_natDegree, sub_self]; simp
    · rw [if_neg h.ne', if_neg (by omega), add_zero, map_zero, coeff_eq_zero_of_natDegree_lt h]; simp
  have hθR : θ ∈ 𝒞.R := by
    rw [← SetLike.mem_coe, hR]
    exact ⟨θ, Algebra.mem_sup_right (Algebra.subset_adjoin rfl), 1, one_mem _, map_one _, by simp⟩
  have hθ1 : w θ ≤ 1 := 𝒞.le_one hθR
  have hθK : θ ∈ K := 𝒞.mem_field hθR
  have e0 : Pw = G - (G - Pw) := by ring
  have h0θ : w (Pw.eval θ) < 1 := by
    rw [e0, eval_sub, hGθ, zero_sub, Valuation.map_neg]
    exact eval_lt hΔ hθ1
  have h0'θ : w ((derivative Pw).eval θ) = 1 := by
    rw [e0, derivative_sub, eval_sub, Valuation.map_sub_eq_of_lt_left, hG'θ]
    rw [hG'θ]
    exact eval_lt (coeff_derivative_lt hΔ) hθ1
  have hevOmem : ∀ (M : IntermediateField C Ω), (∀ l, 𝒞.W l ∈ M) → ∀ f, shapeEvaluation w C 𝒞.W f ∈ M :=
    fun M hM f => AbhyankarValuation.eval_mem_of_isValueIndependent C 𝒞.W M hM _
  obtain ⟨θ₁, hθ₁h, hθ₁0, hθ₁c, -⟩ := hH1 K Pw θ
    (fun i => ⟨(hB K).2.1 (by rw [hPwc]; exact hevOmem K (fun l => 𝒞.mem_field (𝒞.W_mem l)) _), hPw1 i⟩)
    ((hB K).2.1 hθK) hθ1 (by rw [h0'θ]; simpa using h0θ)
  rw [h0'θ] at hθ₁c
  have hθ₁1 : w θ₁ ≤ 1 := by
    rw [show θ₁ = (θ₁ - θ) + θ by ring]
    exact (w.map_add _ _).trans (max_le hθ₁c.le hθ1)
  have h1θ₁ : w ((derivative Pw).eval θ₁) = 1 :=
    (ToricRefinement.residueField_isSeparable_of_isSeparable hPw1 (coeff_derivative_le hPw1) hθ₁1 hθ1 hθ₁c h0θ h0'θ).2
  have hsh : IsSemistableShape w C 𝒞.x 𝒞.W θ₁ := isShape_of_isAlgClosedNontrivialCountableValued hp hS hpre hθ₁1 P
    (fun n d => by rw [hP, coeff_map, MvPolynomial.coeff_map]; exact (((X ^ N + T').coeff n).coeff d).2)
    (by rw [hPm.leadingCoeff, map_one, map_one]) hθ₁0 h1θ₁
  set L1 : IntermediateField C Ω := grothendieckGroup C 𝒞.x 𝒞.W θ₁ with hL1
  have hxL1 : ∀ i, 𝒞.x i ∈ L1 := fun i => subset_adjoin _ _ (Or.inl (Or.inl ⟨i, rfl⟩))
  have hWL1 : ∀ l, 𝒞.W l ∈ L1 := fun l => subset_adjoin _ _ (Or.inl (Or.inr ⟨l, rfl⟩))
  have hθ₁L1 : θ₁ ∈ L1 := subset_adjoin _ _ (Or.inr rfl)
  have hx0L1 : 𝒞.x0 ∈ L1 := by
    have hprod : ∏ i, 𝒞.x i ≠ 0 := fun h => by
      have := 𝒞.prod_eq
      rw [h, mul_zero] at this
      exact 𝒞.pi_ne ((map_eq_zero _).1 this.symm)
    rw [eq_div_of_mul_eq hprod 𝒞.prod_eq]
    exact L1.div_mem (L1.algebraMap_mem _) (prod_mem fun i _ => hxL1 i)
  obtain ⟨E, hE⟩ := (hB K).1
  obtain ⟨E1, hE1⟩ := (hB L1).1
  have hKE : K ≤ E := fun b hb => by rw [← SetLike.mem_coe, hE]; exact (hB K).2.1 hb
  have hL1E1 : L1 ≤ E1 := fun b hb => by rw [← SetLike.mem_coe, hE1]; exact (hB L1).2.1 hb
  have hL1E : L1 ≤ E := by
    rw [hL1, grothendieckGroup, adjoin_le_iff]
    rintro b ((⟨i, rfl⟩ | ⟨l, rfl⟩) | hb)
    · exact hKE (𝒞.mem_field (𝒞.x_mem i).1)
    · exact hKE (𝒞.mem_field (𝒞.W_mem l))
    · rw [Set.mem_singleton_iff] at hb; subst hb; rw [hE]; exact hθ₁h
  have hB0L1 : 𝒞.base ≤ ToricRefinement.residueSubfield w L1 := hB0.trans (Algebra.adjoin_le (by
    rintro b ((rfl | ⟨i, rfl⟩) | ⟨l, rfl⟩)
    · exact hx0L1
    · exact hxL1 i
    · exact hWL1 l))
  obtain ⟨h2a, h2b⟩ := ToricRefinement.residueField_isSeparable_of_isSeparable hG1 (coeff_derivative_le hG1) hθ₁1 hθ1 hθ₁c (by rw [hGθ]; simp) hG'θ
  obtain ⟨θ', hθ'h, hθ'0, hθ'c, -⟩ := hH1 L1 G θ₁ (fun i => ⟨(hB L1).2.1 (hB0L1 (hGc i)), hG1 i⟩)
    ((hB L1).2.1 hθ₁L1) hθ₁1 (by rw [h2b]; simpa using h2a)
  rw [h2b] at hθ'c
  have hθθ' : θ' = θ := hH2 G θ θ' hG1 hθ1 hGθ hθ'0 (by
    rw [hG'θ, show θ' - θ = (θ' - θ₁) + (θ₁ - θ) by ring]
    exact w.map_add_lt hθ'c hθ₁c)
  have hθE1 : θ ∈ E1 := by rw [← SetLike.mem_coe, hE1, ← hθθ']; exact hθ'h
  have hRE1 : ∀ f ∈ 𝒞.R, f ∈ E1 := by
    intro f hf
    rw [← SetLike.mem_coe, hR] at hf
    obtain ⟨g₁, hg₁, h₁, hh₁, -, rfl⟩ := hf
    have hle : 𝒞.base ⊔ Algebra.adjoin (valuationRing C w) {θ} ≤ ToricRefinement.residueSubfield w E1 :=
      sup_le (hB0L1.trans fun b hb => hL1E1 hb) (Algebra.adjoin_le (by
        intro b hb; rw [Set.mem_singleton_iff] at hb; subst hb; exact hθE1))
    exact E1.div_mem (hle hg₁) (hle hh₁)
  have hKE1 : K ≤ E1 := by
    intro f hf
    obtain ⟨g₁, hg₁, h₁, hh₁, rfl⟩ := (𝒞.aff.choose_spec.1.2.2 f).1 hf
    exact E1.div_mem (hRE1 _ (ToricRefinement.bound_le_subring 𝒞 hg₁)) (hRE1 _ (ToricRefinement.bound_le_subring 𝒞 hh₁))
  have hhens : Desingularization.SemistableReduction.RegularModels.henselization w L1 = Desingularization.SemistableReduction.RegularModels.henselization w K :=
    Set.Subset.antisymm ((hB K).2.2.1 L1 (by rw [← hE]; exact hL1E)) ((hB L1).2.2.1 K (by rw [← hE1]; exact hKE1))
  obtain ⟨θ₂, hsh₂, ho₂, hP₂, hh⟩ := MixedCharacteristic.HenselianCase.LocalReduction.HenselizationLink.link_of_reduction (MixedCharacteristic.HenselianCase.LocalReduction.HenselizationLink.link_reduction p w C)
    (MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement.chart_order_reduction p w C) hp hS _ _ 𝒞.x 𝒞.W θ₁ hsh
  have hPolyEval := MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement.polynomial_eval_at hp hS 𝒞.x 𝒞.W θ₂ hsh₂ ho₂ hP₂
  obtain ⟨t, ht0, ht1⟩ := hg.2.1
  have hV₂ : IsValuedFunctionFieldOverGround C (restrict w (grothendieckGroup C 𝒞.x 𝒞.W θ₂)) :=
    ⟨essFiniteType_of_residueField C _ _ 𝒞.x 𝒞.W θ₂, hg, ⟨algebraMap C _ t, ht0, ht1⟩⟩
  exact inv_of_isAlgClosedNontrivialCountableValued hg (grothendieckGroup C 𝒞.x 𝒞.W θ₂) K hV₂ hV (hh.trans hhens) hPolyEval

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
