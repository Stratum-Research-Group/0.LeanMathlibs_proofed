import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.IndependenceSizes
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem bddAbove_valIndepSizes (hA : LocalMonomialization.AbhyankarInequality k Ω w) (hw : IsTrivialOnBase k Ω w) (K : IntermediateField k Ω)
    (hK : Algebra.EssFiniteType k K) : BddAbove (valIndepSizes w K) := by
  rw [← setOf_multiplicativelyIndependentValues_restrict_eq]; exact (hA K hK hw).1

theorem bddAbove_resIndepSizes (hA : LocalMonomialization.AbhyankarInequality k Ω w) (hw : IsTrivialOnBase k Ω w) (K : IntermediateField k Ω)
    (hK : Algebra.EssFiniteType k K) : BddAbove (resIndepSizes w K) := by
  rw [← setOf_algebraicIndependentResidues_restrict_eq]; exact (hA K hK hw).2.1

theorem valIndepSizes_eq_and_resIndepSizes_eq_of_approx (hw : IsTrivialOnBase k Ω w) (l K : IntermediateField k Ω) (hle : l ≤ K)
    (hden : ∀ a ∈ K, a ≠ 0 → ∃ c, IsIntegral l c ∧ w (a - c) < w a) :
    valIndepSizes w l = valIndepSizes w K ∧ resIndepSizes w l = resIndepSizes w K := by
  refine ⟨Set.Subset.antisymm (valIndepSizes_mono hle) ?_, Set.Subset.antisymm (resIndepSizes_mono hle) ?_⟩
  · rintro m ⟨x, hxK, hx⟩
    exact exists_multiplicativelyIndependentValues_mem_of_approx l x hx (fun i => hden (x i) (hxK i) (hx.1 i))
  · rintro m ⟨W, hWK, hW⟩
    refine exists_algebraicIndependentResidues_mem_of_approx hw l W hW (fun i => ?_)
    have h1 : w (W i) = 1 := by simpa using hW (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
    have h0 : W i ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
    obtain ⟨c, hc, hlt⟩ := hden (W i) (hWK i) h0
    exact ⟨c, hc, h1 ▸ hlt⟩

theorem exists_isIntegral_approx_of_sameRatRankResTrdeg [IsAlgClosed Ω] (hw : IsTrivialOnBase k Ω w) (hA : LocalMonomialization.AbhyankarInequality k Ω w)
    (l K : IntermediateField k Ω) (hle : l ≤ K) (hK : Algebra.EssFiniteType k K)
    (hsame : LocalMonomialization.SameRatRankResTrdeg w l K) (a : Ω) (ha : IsIntegral K a) (ha0 : a ≠ 0) :
    ∃ c, IsIntegral l c ∧ w (a - c) < w a := by
  by_contra hno
  push Not at hno
  have hbV := bddAbove_valIndepSizes hA hw K hK
  have hbR := bddAbove_resIndepSizes hA hw K hK
  unfold LocalMonomialization.SameRatRankResTrdeg at hsame
  obtain ⟨hr, hs⟩ := hsame
  rw [rationalRank_restrict_eq_sSup, rationalRank_restrict_eq_sSup] at hr
  rw [residueTrdeg_restrict_eq_sSup, residueTrdeg_restrict_eq_sSup] at hs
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
    set s := sSup (resIndepSizes w l) with hs_def
    have hsmem : s ∈ resIndepSizes w l := Nat.sSup_mem ⟨0, zero_mem_resIndepSizes hw l⟩ (hbR.mono (resIndepSizes_mono hle))
    obtain ⟨W, hWl, hW⟩ := hsmem
    have hW' := algebraicIndependentResidues_finCons l u hu hfar W hWl hW
    have hint : ∀ i, IsIntegral K ((Fin.cons u W : Fin (s+1) → Ω) i) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        rw [hu_def, div_eq_mul_inv]
        exact ha.mul (isIntegral_of_le hle hc).inv
      · simp only [Fin.cons_succ]; exact isIntegral_of_mem K (hle (hWl j))
    obtain ⟨e, heK, he⟩ := exists_algebraicIndependentResidues_mem_of_approx hw K _ hW' (fun i => by
      refine ⟨_, hint i, ?_⟩; rw [sub_self, map_zero]; exact zero_lt_one)
    have hmem : s + 1 ∈ resIndepSizes w K := ⟨e, heK, he⟩
    have := le_csSup hbR hmem
    rw [← hs] at this
    omega
  · push Not at hcase
    set r := sSup (valIndepSizes w l) with hr_def
    have hrmem : r ∈ valIndepSizes w l := Nat.sSup_mem ⟨0, zero_mem_valIndepSizes l⟩ (hbV.mono (valIndepSizes_mono hle))
    obtain ⟨x, hxl, hx⟩ := hrmem
    have hind : Desingularization.MultiplicativelyIndependentValues w (Fin.cons a x : Fin (r+1) → Ω) := by
      refine ⟨fun i => Fin.cases (by simpa using ha0) (fun j => by simpa using hx.1 j) i,
        fun b hb => ?_⟩
      rw [Fin.prod_univ_succ] at hb
      simp only [Fin.cons_zero, Fin.cons_succ] at hb
      by_cases hb0 : b 0 = 0
      · rw [hb0, zpow_zero, one_mul] at hb
        have := hx.2 (fun j => b j.succ) hb
        funext i; exact Fin.cases hb0 (fun j => congrFun this j) i
      · exfalso
        set y : Ω := ∏ j, x j ^ (b j.succ) with hy_def
        have hyl : y ∈ l := prod_mem fun j _ => zpow_mem (hxl j) _
        have hy0 : y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hx.1 j)
        have hwy : w y = ∏ j, w (x j) ^ (b j.succ) := by simp [hy_def, map_prod, map_zpow₀]
        rw [← hwy] at hb
        have hz : w a ^ (b 0) = w y⁻¹ := by rw [map_inv₀]; exact eq_inv_of_mul_eq_one_left hb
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
    obtain ⟨e, heK, he⟩ := exists_multiplicativelyIndependentValues_mem_of_approx K _ hind (fun i => exists_isIntegral_valuation_sub_lt K (hint i) (hind.1 i))
    have := le_csSup hbV (⟨e, heK, he⟩ : r + 1 ∈ valIndepSizes w K)
    rw [← hr] at this
    omega

end ValuationSubalgebraRanks

theorem ratRankResTrdegImmediateAndMonotone_of_abhyankarInequality {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : IsTrivialOnBase k Ω w) (hAbhyankar : LocalMonomialization.AbhyankarInequality k Ω w) :
    RatRankResTrdegImmediateAndMonotone k Ω w := by
  intro l K hle
  refine ⟨fun hden => ?_, fun hK => ?_, fun hK hsame a ha ha0 =>
    ValuationSubalgebraRanks.exists_isIntegral_approx_of_sameRatRankResTrdeg hw hAbhyankar l K hle hK hsame a ha ha0⟩
  · obtain ⟨h1, h2⟩ := ValuationSubalgebraRanks.valIndepSizes_eq_and_resIndepSizes_eq_of_approx hw l K hle hden
    unfold LocalMonomialization.SameRatRankResTrdeg
    rw [ValuationSubalgebraRanks.rationalRank_restrict_eq_sSup, ValuationSubalgebraRanks.rationalRank_restrict_eq_sSup, h1, ValuationSubalgebraRanks.residueTrdeg_restrict_eq_sSup, ValuationSubalgebraRanks.residueTrdeg_restrict_eq_sSup, h2]
    exact ⟨rfl, rfl⟩
  · rw [ValuationSubalgebraRanks.rationalRank_restrict_eq_sSup, ValuationSubalgebraRanks.rationalRank_restrict_eq_sSup, ValuationSubalgebraRanks.residueTrdeg_restrict_eq_sSup, ValuationSubalgebraRanks.residueTrdeg_restrict_eq_sSup]
    exact ⟨ValuationSubalgebraRanks.sSup_le_sSup_of_subset (ValuationSubalgebraRanks.valIndepSizes_mono hle) (ValuationSubalgebraRanks.bddAbove_valIndepSizes hAbhyankar hw K hK),
      ValuationSubalgebraRanks.sSup_le_sSup_of_subset (ValuationSubalgebraRanks.resIndepSizes_mono hle) (ValuationSubalgebraRanks.bddAbove_resIndepSizes hAbhyankar hw K hK)⟩

end Desingularization.SemistableReduction.ImmediateExtensions
