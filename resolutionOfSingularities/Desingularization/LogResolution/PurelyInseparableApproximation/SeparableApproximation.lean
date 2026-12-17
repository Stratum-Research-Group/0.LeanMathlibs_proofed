import Desingularization.LogResolution.PurelyInseparableApproximation.ClosureExtensionPartialSums
open Polynomial IntermediateField

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

lemma exists_pos_le_norm_sub_of_finite {C : Type*} [NormedField C] (s : Set C) (hs : s.Finite) :
    ∃ δ > (0 : ℝ), ∀ x ∈ s, ∀ x' ∈ s, x ≠ x' → δ ≤ ‖x - x'‖ := by
  classical
  set T := (hs.prod hs).toFinset.filter (fun q : C × C => q.1 ≠ q.2)
  by_cases hT : T.Nonempty
  · obtain ⟨q, hq, hmin⟩ := T.exists_min_image (fun q => ‖q.1 - q.2‖) hT
    have hq' := (Finset.mem_filter.1 hq).2
    refine ⟨‖q.1 - q.2‖, norm_pos_iff.2 (sub_ne_zero.2 hq'), fun x hx x' hx' hne => ?_⟩
    exact hmin (x, x') (Finset.mem_filter.2 ⟨by simp [hx, hx'], hne⟩)
  · refine ⟨1, one_pos, fun x hx x' hx' hne => absurd ⟨(x, x'), ?_⟩ hT⟩
    exact Finset.mem_filter.2 ⟨by simp [hx, hx'], hne⟩

section
variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {H : Type u} [NormedField H] [Algebra K H] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem mem_range_of_isSeparable_of_approx (hK : ∀ c : K, ‖algebraMap K H c‖ = ‖c‖) (d : H) (hd : IsSeparable K d)
    (happrox : ∀ ε > (0 : ℝ), ∃ a : H, (∃ e : ℕ, a ^ p ^ e ∈ (algebraMap K H).range) ∧
      ‖d - a‖ < ε) : d ∈ (algebraMap K H).range := by
  classical
  let C := AlgebraicClosure K
  let _ : NontriviallyNormedField C := spectralNorm.nontriviallyNormedField K C
  let _ : NormedAlgebra K C := spectralNorm.normedAlgebra K C
  have := IsKrasner.of_completeSpace_of_normal K C
  have hp := (Fact.out : p.Prime)
  have hdi : IsIntegral K d := hd.isIntegral
  obtain ⟨δ, hδ, hδs⟩ := exists_pos_le_norm_sub_of_finite ((minpoly K d).rootSet C) (rootSet_finite _ _)
  obtain ⟨a, ⟨e, k, hk⟩, hda⟩ := happrox δ hδ
  have hai : IsIntegral K a := by
    refine ⟨X ^ (p ^ e) - Polynomial.C k, monic_X_pow_sub_C _ (pow_ne_zero _ hp.ne_zero), ?_⟩
    simp [eval₂_sub, hk]
  set L0 := IntermediateField.adjoin K ({d, a} : Set H) with hL0
  have hdL : d ∈ L0 := subset_adjoin K _ (by simp)
  have haL : a ∈ L0 := subset_adjoin K _ (by simp)
  have : FiniteDimensional K L0 := IntermediateField.finiteDimensional_adjoin (fun x hx => by
    rcases hx with rfl | hx
    · exact hdi
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hai)
  have : Algebra.IsAlgebraic K L0 := Algebra.IsAlgebraic.of_finite K L0
  let ι : L0 →ₐ[K] C := IsAlgClosed.lift
  have hnorm : ∀ z : L0, ‖ι z‖ = ‖(z : H)‖ := by
    intro z
    have hz : IsIntegral K z := Algebra.IsIntegral.isIntegral z
    rw [NormedAlgebra.norm_eq_spectralNorm K, spectralNorm, minpoly.algHom_eq ι ι.injective,
      show (z : H) = L0.val z from rfl, norm_eq_spectralValue_minpoly hK _ (hz.map L0.val),
      minpoly.algHom_eq L0.val L0.val.injective]
  set x := ι ⟨d, hdL⟩ with hxdef
  set y := ι ⟨a, haL⟩ with hydef
  have hmx : minpoly K x = minpoly K d := by
    rw [hxdef, minpoly.algHom_eq ι ι.injective, IntermediateField.minpoly_eq]
  have hxint : IsIntegral K x := (Algebra.IsIntegral.isIntegral (⟨d, hdL⟩ : L0)).map ι
  have hxsep : (minpoly K x).Separable := by rw [hmx]; exact hd
  have hsp : ((minpoly K x).map (algebraMap K C)).Splits := IsAlgClosed.splits _
  have hyi : IsIntegral K y := (Algebra.IsIntegral.isIntegral (⟨a, haL⟩ : L0)).map ι
  have hkr : ∀ x' : C, IsConjRoot K x x' → x ≠ x' → ‖x - y‖ < ‖x - x'‖ := by
    intro x' hx' hne
    have hxr : x ∈ (minpoly K d).rootSet C := by
      rw [← hmx]; exact (isConjRoot_iff_mem_minpoly_rootSet hxint).1 IsConjRoot.refl
    have hx'r : x' ∈ (minpoly K d).rootSet C := by
      rw [← hmx]; exact (isConjRoot_iff_mem_minpoly_rootSet hxint).1 hx'
    have h1 : ‖x - y‖ = ‖d - a‖ := by rw [hxdef, hydef, ← map_sub, hnorm]; rfl
    rw [h1]; exact hda.trans_le (hδs x hxr x' hx'r hne)
  have hxy := IsKrasner.krasner hxsep hsp hyi hkr
  have hyp : y ∈ perfectClosure K C := by
    rw [mem_perfectClosure_iff]
    refine ⟨e, k, ?_⟩
    rw [ringExpChar.eq K p]
    have : (⟨a, haL⟩ : L0) ^ p ^ e = algebraMap K L0 k := Subtype.ext (by simp [hk])
    rw [hydef, ← map_pow, this, ι.commutes]
  have hxp : x ∈ perfectClosure K C := (adjoin_simple_le_iff.2 hyp) hxy
  have hxs : x ∈ separableClosure K C := (mem_separableClosure_iff).2 hxsep
  have hbot : x ∈ (⊥ : IntermediateField K C) := by
    rw [← separableClosure_inf_perfectClosure]; exact ⟨hxs, hxp⟩
  obtain ⟨k', hk'⟩ := IntermediateField.mem_bot.1 hbot
  refine ⟨k', ?_⟩
  have : algebraMap K L0 k' = ⟨d, hdL⟩ := ι.injective (by
    show ι (algebraMap K L0 k') = ι ⟨d, hdL⟩
    rw [ι.commutes]; exact hk')
  exact congrArg Subtype.val this

end

section
variable {K : Type u} [NormedField K] [CompleteSpace K] {H : Type u} [NormedField H]
  [IsUltrametricDist H] [Algebra K H] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem exists_pow_mem_range_of_isIntegral_of_approx (hK : ∀ c : K, ‖algebraMap K H c‖ = ‖c‖) (c : H) (hc : IsIntegral K c)
    (happrox : ∀ ε > (0 : ℝ), ∃ a : H, (∃ e : ℕ, a ^ p ^ e ∈ (algebraMap K H).range) ∧
      ‖c - a‖ < ε) : ∃ e : ℕ, c ^ p ^ e ∈ (algebraMap K H).range := by
  have hp := (Fact.out : p.Prime)
  haveI : CharP H p := charP_of_injective_algebraMap (algebraMap K H).injective p
  obtain ⟨n, g, hgs, hgf⟩ := exists_separable_of_irreducible p (minpoly.irreducible hc) hp.ne_zero
  set d := c ^ p ^ n with hd
  have hdg : aeval d g = 0 := by
    rw [hd, ← expand_aeval, hgf, minpoly.aeval]
  have hdi : IsIntegral K d := hc.pow _
  have hdsep : IsSeparable K d := hgs.of_dvd (minpoly.dvd K d hdg)
  have happ' : ∀ ε > (0 : ℝ), ∃ a : H, (∃ e : ℕ, a ^ p ^ e ∈ (algebraMap K H).range) ∧
      ‖d - a‖ < ε := by
    intro ε hε
    obtain ⟨a, ⟨e, he⟩, ha⟩ := happrox (min ε 1) (lt_min hε one_pos)
    refine ⟨a ^ p ^ n, ⟨e, ?_⟩, ?_⟩
    · rw [← pow_mul, mul_comm, pow_mul]; exact Subring.pow_mem _ he _
    · rw [hd, ← sub_pow_char_pow, norm_pow]
      have h1 : ‖c - a‖ < 1 := ha.trans_le (min_le_right _ _)
      calc ‖c - a‖ ^ p ^ n ≤ ‖c - a‖ :=
            pow_le_of_le_one (norm_nonneg _) h1.le (pow_ne_zero _ hp.ne_zero)
        _ < ε := ha.trans_le (min_le_left _ _)
  by_cases hnt : ∃ k : K, 1 < ‖k‖
  · let _ : NontriviallyNormedField K := { (inferInstance : NormedField K) with non_trivial := hnt }
    have : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      fun a b => by
        rw [← hK, ← hK, ← hK, map_add]; exact IsUltrametricDist.norm_add_le_max _ _
    exact ⟨n, mem_range_of_isSeparable_of_approx hK d hdsep happ'⟩
  · push Not at hnt
    obtain ⟨a, ⟨f, k, hk⟩, ha⟩ := happ' 1 one_pos
    have hai : IsIntegral K a := by
      refine ⟨X ^ (p ^ f) - Polynomial.C k, monic_X_pow_sub_C _ (pow_ne_zero _ hp.ne_zero), ?_⟩
      simp [eval₂_sub, hk]
    have hda : d = a := by
      by_contra hne
      have := norm_eq_one_of_isIntegral_of_ne_zero (fun k => (hK k).trans_le (hnt k)) (d - a) (hdi.sub hai)
        (sub_ne_zero.2 hne)
      linarith
    refine ⟨n + f, ?_⟩
    rw [pow_add, pow_mul, ← hd, hda]
    exact ⟨k, hk⟩

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation
