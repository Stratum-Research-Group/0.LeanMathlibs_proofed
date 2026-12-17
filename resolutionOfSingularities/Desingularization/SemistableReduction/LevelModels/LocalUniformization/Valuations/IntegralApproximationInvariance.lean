import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.RationalRankResidueTrdeg
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.AbhyankarInequality
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ValuationResidueField

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem bddAbove_valuesMulIndependentCards (hA : ValuationChartsAndHenselization.AbhyankarInequality k Ω w) (hw : IsAdmissibleBase k Ω w) (K : IntermediateField k Ω)
    (hK : Algebra.EssFiniteType k K) : BddAbove (valuesMulIndependentCards w K) := by
  haveI := hK
  rw [← setOf_valuesMulIndependent_eq]
  exact (IndependentValuesResidues.bddAbove_valuesMulIndependent_residuesAlgebraicIndependent hw K).1

theorem bddAbove_residuesAlgebraicIndependentCards (hA : ValuationChartsAndHenselization.AbhyankarInequality k Ω w) (hw : IsAdmissibleBase k Ω w) (K : IntermediateField k Ω)
    (hK : Algebra.EssFiniteType k K) : BddAbove (residuesAlgebraicIndependentCards w K) := by
  haveI := hK
  rw [← setOf_residuesAlgebraicIndependent_eq]
  exact (IndependentValuesResidues.bddAbove_valuesMulIndependent_residuesAlgebraicIndependent hw K).2

theorem cards_eq_of_integral_approximation (hw : IsAdmissibleBase k Ω w) (l K : IntermediateField k Ω) (hle : l ≤ K)
    (hden : ∀ a ∈ K, a ≠ 0 → ∃ c, IsIntegral l c ∧ w (a - c) < w a) :
    valuesMulIndependentCards w l = valuesMulIndependentCards w K ∧ residuesAlgebraicIndependentCards w l = residuesAlgebraicIndependentCards w K := by
  refine ⟨Set.Subset.antisymm (valuesMulIndependentCards_mono hle) ?_, Set.Subset.antisymm (residuesAlgebraicIndependentCards_mono hle) ?_⟩
  · rintro m ⟨x, hxK, hx⟩
    exact exists_mem_valuesMulIndependent_of_sub_lt l x hx (fun i => hden (x i) (hxK i) (hx.1 i))
  · rintro m ⟨W, hWK, hW⟩
    refine exists_mem_residuesAlgebraicIndependent_of_sub_lt_one hw l W hW (fun i => ?_)
    have h1 : w (W i) = 1 := by
      simpa using hW (MvPolynomial.X i) (fun d => by rw [MvPolynomial.coeff_X]; split_ifs <;> simp)
        ⟨Finsupp.single i 1, by rw [MvPolynomial.coeff_X]; simp⟩
    have h0 : W i ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
    obtain ⟨c, hc, hlt⟩ := hden (W i) (hWK i) h0
    exact ⟨c, hc, h1 ▸ hlt⟩

theorem exists_isIntegral_sub_lt_of_sameRationalRankResidueTrdeg [IsAlgClosed Ω] (hw : IsAdmissibleBase k Ω w) (hA : ValuationChartsAndHenselization.AbhyankarInequality k Ω w)
    (l K : IntermediateField k Ω) (hle : l ≤ K) (hK : Algebra.EssFiniteType k K)
    (hsame : ValuationChartsAndHenselization.SameRationalRankResidueTrdeg w l K) (a : Ω) (ha : IsIntegral K a) (ha0 : a ≠ 0) :
    ∃ c, IsIntegral l c ∧ w (a - c) < w a := by
  by_contra hno
  push Not at hno
  have hbV := bddAbove_valuesMulIndependentCards hA hw K hK
  have hbR := bddAbove_residuesAlgebraicIndependentCards hA hw K hK
  unfold ValuationChartsAndHenselization.SameRationalRankResidueTrdeg at hsame
  obtain ⟨hr, hs⟩ := hsame
  rw [rationalRank_restrictValuation, rationalRank_restrictValuation] at hr
  rw [residueTrdeg_restrictValuation, residueTrdeg_restrictValuation] at hs
  have haw : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha0
  by_cases hcase : ∃ c, IsIntegral l c ∧ w c = w a
  · obtain ⟨c, hc, hca⟩ := hcase
    have hcw : w c ≠ 0 := hca ▸ haw
    have hc0 : c ≠ 0 := (Valuation.ne_zero_iff w).mp hcw
    set u := a / c with hu_def
    have hu : w u = 1 := by rw [hu_def, map_div₀, hca, div_self haw]
    have hcu : c * u = a := by rw [hu_def]; field_simp
    have hfar : ∀ ρ, IsIntegral l ρ → ¬ w (u - ρ) < 1 := by
      intro ρ hρ hlt
      have h1 : a - c * ρ = c * (u - ρ) := by rw [mul_sub, hcu]
      have h2 : w (a - c * ρ) < w a := by
        rw [h1, map_mul, ← hca]; exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr hcw) hlt
      exact absurd (hno (c * ρ) (hc.mul hρ)) (not_le.mpr h2)
    set s := sSup (residuesAlgebraicIndependentCards w l) with hs_def
    have hsmem : s ∈ residuesAlgebraicIndependentCards w l := Nat.sSup_mem ⟨0, zero_mem_residuesAlgebraicIndependentCards hw l⟩ (hbR.mono (residuesAlgebraicIndependentCards_mono hle))
    obtain ⟨W, hWl, hW⟩ := hsmem
    have hW' := residuesAlgebraicIndependent_cons l u hu hfar W hWl hW
    have hint : ∀ i, IsIntegral K ((Fin.cons u W : Fin (s+1) → Ω) i) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        rw [hu_def, div_eq_mul_inv]
        exact ha.mul (isIntegral_mono hle hc).inv
      · simp only [Fin.cons_succ]; exact isIntegral_of_mem K (hle (hWl j))
    obtain ⟨e, heK, he⟩ := exists_mem_residuesAlgebraicIndependent_of_sub_lt_one hw K _ hW' (fun i => by
      refine ⟨_, hint i, ?_⟩; rw [sub_self, map_zero]; exact zero_lt_one)
    have hmem : s + 1 ∈ residuesAlgebraicIndependentCards w K := ⟨e, heK, he⟩
    have := le_csSup hbR hmem
    rw [← hs] at this
    omega
  · push Not at hcase
    set r := sSup (valuesMulIndependentCards w l) with hr_def
    have hrmem : r ∈ valuesMulIndependentCards w l := Nat.sSup_mem ⟨0, zero_mem_valuesMulIndependentCards l⟩ (hbV.mono (valuesMulIndependentCards_mono hle))
    obtain ⟨x, hxl, hx⟩ := hrmem
    have hind : ValuesMulIndependent k w (Fin.cons a x : Fin (r+1) → Ω) := by
      refine ⟨fun i => Fin.cases (by simpa using ha0) (fun j => by simpa using hx.1 j) i,
        fun b γ hγ hb => ?_⟩
      rw [Fin.prod_univ_succ] at hb
      simp only [Fin.cons_zero, Fin.cons_succ] at hb
      by_cases hb0 : b 0 = 0
      · rw [hb0, zpow_zero, one_mul] at hb
        have := hx.2 (fun j => b j.succ) γ hγ hb
        funext i; exact Fin.cases hb0 (fun j => congrFun this j) i
      · exfalso
        set y : Ω := (∏ j, x j ^ (b j.succ)) * (algebraMap k Ω γ)⁻¹ with hy_def
        have hγ0 : algebraMap k Ω γ ≠ 0 := (_root_.map_ne_zero _).2 hγ
        have hyl : y ∈ l :=
          mul_mem (prod_mem fun j _ => zpow_mem (hxl j) _) (inv_mem (l.algebraMap_mem γ))
        have hwγ : w (algebraMap k Ω γ) ≠ 0 := (Valuation.ne_zero_iff w).2 hγ0
        have hb' : w a ^ (b 0) * w y = 1 := by
          rw [hy_def, map_mul, map_inv₀, map_prod]
          simp only [map_zpow₀]
          rw [← mul_assoc, hb]; exact mul_inv_cancel₀ hwγ
        have hz : w a ^ (b 0) = w y⁻¹ := by rw [map_inv₀]; exact eq_inv_of_mul_eq_one_left hb'
        obtain ⟨f, hfl, hfn⟩ : ∃ f ∈ l, w a ^ (b 0).natAbs = w f := by
          rcases Int.natAbs_eq (b 0) with h | h
          · refine ⟨y⁻¹, inv_mem hyl, ?_⟩
            rw [← hz]; conv_rhs => rw [h]
            exact (zpow_natCast _ _).symm
          · refine ⟨y, hyl, ?_⟩
            have h3 : w a ^ (b 0) = (w a ^ (b 0).natAbs)⁻¹ := by
              conv_lhs => rw [h]
              rw [zpow_neg, zpow_natCast]
            rw [h3, map_inv₀] at hz
            exact inv_injective hz
        have hn : 0 < (b 0).natAbs := Int.natAbs_pos.mpr hb0
        obtain ⟨c, hc, hcf⟩ := exists_isIntegral_pow_eq l f hfl hn
        have h4 : w c = w a := by
          have h1 : w c ^ (b 0).natAbs = w a ^ (b 0).natAbs := by rw [← map_pow, hcf, hfn]
          exact (pow_left_inj₀ (by positivity) (by positivity) hn.ne').mp h1
        exact hcase c hc h4
    have hint : ∀ i, IsIntegral K ((Fin.cons a x : Fin (r+1) → Ω) i) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]; exact ha
      · simp only [Fin.cons_succ]; exact isIntegral_of_mem K (hle (hxl j))
    obtain ⟨e, heK, he⟩ := exists_mem_valuesMulIndependent_of_sub_lt K _ hind (fun i => exists_isIntegral_sub_lt_self K (hint i) (hind.1 i))
    have := le_csSup hbV (⟨e, heK, he⟩ : r + 1 ∈ valuesMulIndependentCards w K)
    rw [← hr] at this
    omega

end ValuationResidueField

theorem rationalRankResidueTrdegProperties_of_abhyankarInequality {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : IsAdmissibleBase k Ω w) (hAbhyankar : ValuationChartsAndHenselization.AbhyankarInequality k Ω w) :
    RationalRankResidueTrdegProperties k Ω w := by
  intro l K hle
  refine ⟨fun hden => ?_, fun hK => ?_, fun hK hsame a ha ha0 =>
    ValuationResidueField.exists_isIntegral_sub_lt_of_sameRationalRankResidueTrdeg hw hAbhyankar l K hle hK hsame a ha ha0⟩
  · obtain ⟨h1, h2⟩ := ValuationResidueField.cards_eq_of_integral_approximation hw l K hle hden
    unfold ValuationChartsAndHenselization.SameRationalRankResidueTrdeg
    rw [ValuationResidueField.rationalRank_restrictValuation, ValuationResidueField.rationalRank_restrictValuation, h1, ValuationResidueField.residueTrdeg_restrictValuation, ValuationResidueField.residueTrdeg_restrictValuation, h2]
    exact ⟨rfl, rfl⟩
  · rw [ValuationResidueField.rationalRank_restrictValuation, ValuationResidueField.rationalRank_restrictValuation, ValuationResidueField.residueTrdeg_restrictValuation, ValuationResidueField.residueTrdeg_restrictValuation]
    exact ⟨ValuationResidueField.sSup_le_sSup_of_subset (ValuationResidueField.valuesMulIndependentCards_mono hle) (ValuationResidueField.bddAbove_valuesMulIndependentCards hAbhyankar hw K hK),
      ValuationResidueField.sSup_le_sSup_of_subset (ValuationResidueField.residuesAlgebraicIndependentCards_mono hle) (ValuationResidueField.bddAbove_residuesAlgebraicIndependentCards hAbhyankar hw K hK)⟩

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations
