import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SeparableResidueExtensions.ResidueSubfieldSurjective
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.NilpotentDerivations.PrimitiveElements

open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  {σ : Type} [Fintype σ] [LinearOrder σ] {A : Type*} [Field A]

lemma norm_sub_le_max (a b : Q) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

theorem simpleRootsNearRange_of_series (B : Subfield Q) (N : Set Q) (ζ : MvPowerSeries σ Q → Q)
    (hadd : ∀ S ∈ boundedSeriesSubring B, ∀ T ∈ boundedSeriesSubring B, ζ (S + T) = ζ S + ζ T)
    (hmul : ∀ S ∈ boundedSeriesSubring B, ∀ T ∈ boundedSeriesSubring B, ζ (S * T) = ζ S * ζ T)
    (hC : ∀ c ∈ B, ζ (C c) = c) (hiso : ∀ S ∈ boundedSeriesSubring B, ‖ζ S‖ = Desingularization.NonarchimedeanAnalysis.supNorm S)
    (hden : ∀ x ∈ N, ∃ F ∈ boundedSeriesSubring (σ := σ) B, ∃ H ∈ boundedSeriesSubring (σ := σ) B, ‖x - ζ F / ζ H‖ < 1)
    (ι la : A →+* Q) (hnorm : ∀ a, ‖la a‖ = ‖ι a‖) (hιB : ∀ a, ι a ∈ B)
    (Λ : A → MvPowerSeries σ Q) (hΛ : ∀ a, Λ a ∈ boundedSeriesSubring B) (hΛζ : ∀ a, ζ (Λ a) = la a)
    (hΛ0 : ∀ a, constantCoeff (Λ a) = ι a) (hΛle : ∀ a I, ‖coeff I (Λ a)‖ ≤ ‖ι a‖)
    (hnorms : ∀ r : ℝ, 0 < r → r < 1 → ∃ a ∈ B, ‖a‖ = r)
    (hbig : ∃ u : Q, ‖u‖ = 1 ∧ Transcendental (residueSubfield B.subtype) (residue u))
    (hB : SimpleRootsNearRange ι B) : SimpleRootsNearRange la N := by
  classical
  intro x hxN g hg hx h1 h2
  have hsep := isSeparable_residue_of_approx_simple_root la g hg hx h1 h2
  obtain ⟨f₀, u₀, v₀, hmon, hf, hu, hv, hΔ, hroot⟩ := exists_lift_minpoly la (residue x) hsep
  have hfι : ∀ i, ‖ι (f₀.coeff i)‖ ≤ 1 := fun i => by rw [← hnorm]; exact hf i
  have hint : IsIntegral (residueSubfield la) (residue x) := hsep.isIntegral
  have hK2 : ‖(f₀.map la).eval x‖ < 1 := (hroot x hx).2 (minpoly.aeval (residueSubfield la) (residue x))
  obtain ⟨F, hF, H, hH, hxFH⟩ := hden x hxN
  by_cases hH0 : ζ H = 0
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]; rw [hH0, div_zero, sub_zero] at hxFH; exact hxFH
  set x' := ζ F / ζ H with hx'def
  have hx' : ‖x'‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (x' - x) x
    rw [sub_add_cancel] at this
    exact this.trans (max_le (by rw [← norm_neg, neg_sub]; exact hxFH.le) hx)
  have hfx' : ‖(f₀.map la).eval x'‖ < 1 :=
    norm_lt_one_of_norm_sub_lt_one hK2 (norm_eval_sub_eval_lt_one la f₀ hf hx' hx (by rw [← norm_neg, neg_sub]; exact hxFH))
  set e := f₀.natDegree with he
  have hcoe : f₀.coeff e = 1 := hmon.coeff_natDegree
  set Sf := ∑ i ∈ Finset.range (e + 1), Λ (f₀.coeff i) * F ^ i * H ^ (e - i) with hSfdef
  have hSf : Sf ∈ boundedSeriesSubring B := Subring.sum_mem _ fun i _ =>
    Subring.mul_mem _ (Subring.mul_mem _ (hΛ _) (Subring.pow_mem _ hF _)) (Subring.pow_mem _ hH _)
  set ζR := seriesMapRingHom (σ := σ) B ζ hadd hmul hC
  have hζapp : ∀ (S : MvPowerSeries σ Q) (hS : S ∈ boundedSeriesSubring B), ζR ⟨S, hS⟩ = ζ S := fun _ _ => rfl
  have hSfsub : (⟨Sf, hSf⟩ : boundedSeriesSubring (σ := σ) B) = ∑ i ∈ Finset.range (e + 1),
      ⟨Λ (f₀.coeff i), hΛ _⟩ * ⟨F, hF⟩ ^ i * ⟨H, hH⟩ ^ (e - i) := by
    apply Subtype.ext; simp [Sf]
  have hζSf : ζ Sf = ∑ i ∈ Finset.range (e + 1), la (f₀.coeff i) * ζ F ^ i * ζ H ^ (e - i) := by
    rw [← hζapp Sf hSf, hSfsub, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hζapp, hζapp, hζapp, hΛζ]
  have halg : ∀ (c : ℕ → Q) (Fv Hv : Q), Hv ≠ 0 →
      ∑ i ∈ Finset.range (e + 1), c i * Fv ^ i * Hv ^ (e - i) =
        Hv ^ e * ∑ i ∈ Finset.range (e + 1), c i * (Fv / Hv) ^ i := by
    intro c Fv Hv hHv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [div_pow, ← pow_sub_mul_pow Hv hi']
    field_simp
  have hevalx' : (f₀.map la).eval x' = ∑ i ∈ Finset.range (e + 1), la (f₀.coeff i) * x' ^ i := by
    rw [eval_eq_sum_range, natDegree_map]; simp only [Polynomial.coeff_map]; rfl
  have hSfN : Desingularization.NonarchimedeanAnalysis.supNorm Sf < Desingularization.NonarchimedeanAnalysis.supNorm H ^ e := by
    rw [← hiso Sf hSf, ← hiso H hH, hζSf, halg _ _ _ hH0, ← hevalx', norm_mul, norm_pow]
    have hpos : 0 < ‖ζ H‖ ^ e := pow_pos (norm_pos_iff.2 hH0) _
    calc ‖ζ H‖ ^ e * ‖(f₀.map la).eval x'‖ < ‖ζ H‖ ^ e * 1 := mul_lt_mul_of_pos_left hfx' hpos
      _ = ‖ζ H‖ ^ e := mul_one _
  have hHbdd := hH.1
  have hH0' : H ≠ 0 := by
    intro h; apply hH0; rw [h]; have := hC 0 B.zero_mem; rwa [map_zero] at this
  obtain ⟨r1, hr10, hr11, hr1⟩ := exists_pos_lt_one_lt_mul_pow e hSfN
  have hsH : Desingularization.NonarchimedeanAnalysis.supNorm H * r1 < Desingularization.NonarchimedeanAnalysis.supNorm H := mul_lt_of_lt_one_right (supNorm_pos hHbdd hH0') hr11
  obtain ⟨I₀, hI₀⟩ := exists_lt_norm_coeff_of_lt_supNorm hHbdd hsH
  have hI₀e : Desingularization.NonarchimedeanAnalysis.supNorm Sf < ‖coeff I₀ H‖ ^ e := by
    calc Desingularization.NonarchimedeanAnalysis.supNorm Sf < Desingularization.NonarchimedeanAnalysis.supNorm H ^ e * r1 ^ e := hr1
      _ = (Desingularization.NonarchimedeanAnalysis.supNorm H * r1) ^ e := (mul_pow _ _ _).symm
      _ ≤ ‖coeff I₀ H‖ ^ e := pow_le_pow_left₀ (mul_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hr10.le) hI₀.le e
  obtain ⟨r, hr0, hr1', hr⟩ := exists_pos_lt_one_lt_mul_pow (I₀.degree * e) hI₀e
  obtain ⟨a, haB, ha⟩ := hnorms r hr0 hr1'
  obtain ⟨u, hun, htr⟩ := hbig
  obtain ⟨TH, hTH⟩ := exists_residue_evalTsum_div_mem_adjoin B H hHbdd hH.2 hH0' hr0 hr1' a haB ha
  have hExistsSupportFinset : ∃ T : Finset (σ →₀ ℕ), ∀ (w : σ → ℕ), Set.InjOn (weightedDegree w) T →
      evalTsum (fun s => a * u ^ w s) F = 0 ∨ ∃ c ∈ B, c ≠ 0 ∧ ‖evalTsum (fun s => a * u ^ w s) F‖ = ‖c‖ ∧
        residue (evalTsum (fun s => a * u ^ w s) F / c) ∈ IntermediateField.adjoin (residueSubfield B.subtype) {residue u} := by
    by_cases hF0 : F = 0
    · exact ⟨∅, fun w _ => Or.inl (by rw [hF0]; exact evalTsum_zero _)⟩
    · obtain ⟨TF, hExistsSupportFinset⟩ := exists_residue_evalTsum_div_mem_adjoin B F hF.1 hF.2 hF0 hr0 hr1' a haB ha
      exact ⟨TF, fun w hw => Or.inr (hExistsSupportFinset u w hun htr hw).2⟩
  obtain ⟨TF, hExistsSupportFinset⟩ := hExistsSupportFinset
  obtain ⟨w, hw⟩ := exists_injOn_weightedDegree (TF ∪ TH)
  have hwF : Set.InjOn (weightedDegree w) TF := hw.mono (by intro I hI; simp [hI])
  have hwH : Set.InjOn (weightedDegree w) TH := hw.mono (by intro I hI; simp [hI])
  set t : σ → Q := fun s => a * u ^ w s with ht
  have htr' : ∀ s, ‖t s‖ ≤ r := fun s => by simp [ht, norm_mul, norm_pow, hun, ha]
  have ht1 : ∀ s, ‖t s‖ < 1 := fun s => (htr' s).trans_lt hr1'
  obtain ⟨hHlow, cH, hcHB, hcH0, hevH, hrsH⟩ := hTH u w hun htr hwH
  set evR := evalRingHom (σ := σ) B t ht1
  have hevapp : ∀ (S : MvPowerSeries σ Q) (hS : S ∈ boundedSeriesSubring B), evR ⟨S, hS⟩ = evalTsum t S := fun _ _ => rfl
  have hevSf : evalTsum t Sf = ∑ i ∈ Finset.range (e + 1),
      evalTsum t (Λ (f₀.coeff i)) * evalTsum t F ^ i * evalTsum t H ^ (e - i) := by
    rw [← hevapp Sf hSf, hSfsub, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hevapp, hevapp, hevapp]
  have hevSfle : ‖evalTsum t Sf‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm Sf := norm_evalTsum_le_supNorm (fun s => (ht1 s).le) Sf hSf.1
  have hHlow' : ‖coeff I₀ H‖ * r ^ I₀.degree ≤ ‖evalTsum t H‖ := hHlow I₀
  have hI₀pos : 0 < ‖coeff I₀ H‖ := lt_of_le_of_lt (mul_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hr10.le) hI₀
  have hevHpos : 0 < ‖evalTsum t H‖ := lt_of_lt_of_le (mul_pos hI₀pos (pow_pos hr0 _)) hHlow'
  have hevH0 : evalTsum t H ≠ 0 := norm_pos_iff.1 hevHpos
  have hSflt : ‖evalTsum t Sf‖ < ‖evalTsum t H‖ ^ e := by
    calc ‖evalTsum t Sf‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm Sf := hevSfle
      _ < ‖coeff I₀ H‖ ^ e * r ^ (I₀.degree * e) := hr
      _ = (‖coeff I₀ H‖ * r ^ I₀.degree) ^ e := by rw [mul_pow, pow_mul]
      _ ≤ ‖evalTsum t H‖ ^ e := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)) hHlow' e
  set y := evalTsum t F / evalTsum t H with hy
  set cc : ℕ → Q := fun i => evalTsum t (Λ (f₀.coeff i)) with hcc
  have hfy : ‖∑ i ∈ Finset.range (e + 1), cc i * y ^ i‖ < 1 := by
    have h := halg cc (evalTsum t F) (evalTsum t H) hevH0
    have hn : ‖evalTsum t Sf‖ = ‖evalTsum t H‖ ^ e * ‖∑ i ∈ Finset.range (e + 1), cc i * y ^ i‖ := by
      rw [hevSf, h, norm_mul, norm_pow]
    by_contra hc; push Not at hc
    have : ‖evalTsum t H‖ ^ e ≤ ‖evalTsum t Sf‖ := by
      rw [hn]; exact le_mul_of_one_le_right (pow_nonneg (norm_nonneg _) _) hc
    linarith
  have hΛev : ∀ b : A, ‖ι b‖ ≤ 1 → ‖evalTsum t (Λ b) - ι b‖ < 1 ∧ ‖evalTsum t (Λ b)‖ ≤ 1 := by
    intro b hb
    have hsub : evalTsum t (Λ b) - ι b = evalTsum t (Λ b - MvPowerSeries.C (ι b)) := by
      rw [evalTsum_sub ht1 (hΛ b).1 (hasBoundedCoeffs_C _), evalTsum_C]
    refine ⟨?_, ?_⟩
    · rw [hsub]
      refine lt_of_le_of_lt (norm_evalTsum_le hr0.le hr1'.le htr' ?_ ?_) hr1'
      · rw [map_sub, hΛ0, constantCoeff_C, sub_self]
      · intro I; rw [map_sub]
        refine (norm_sub_le_max _ _).trans (max_le ((hΛle b I).trans hb) ?_)
        rw [MvPowerSeries.coeff_C]; split_ifs
        · exact hb
        · simp
    · exact (norm_evalTsum_le_supNorm (fun s => (ht1 s).le) _ (hΛ b).1).trans
        (supNorm_le zero_le_one fun I => (hΛle b I).trans hb)
  have hcc1 : ∀ i, ‖cc i‖ ≤ 1 := fun i => (hΛev _ (hfι i)).2
  have hcce : ‖cc e‖ = 1 := by
    show ‖evalTsum t (Λ (f₀.coeff e))‖ = 1
    have h := (hΛev _ (hfι e)).1
    rw [hcoe] at h ⊢
    rw [map_one] at h
    exact norm_eq_one_of_norm_sub_lt_one (by simp) h
  have hyle : ‖y‖ ≤ 1 := norm_le_one_of_norm_sum_lt_one cc e hcc1 hcce y hfy
  have hev : (f₀.map ι).eval y = ∑ i ∈ Finset.range (e + 1), ι (f₀.coeff i) * y ^ i := by
    rw [eval_eq_sum_range, natDegree_map]; simp only [Polynomial.coeff_map]; rfl
  have hfιy : ‖(f₀.map ι).eval y‖ < 1 := by
    refine norm_lt_one_of_norm_sub_lt_one hfy ?_
    rw [hev, ← Finset.sum_sub_distrib]
    refine norm_sum_lt_one _ _ fun i _ => ?_
    rw [← sub_mul, norm_mul, norm_pow]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hyle)) ?_
    rw [norm_sub_rev]; exact (hΛev _ (hfι i)).1
  set Fu := IntermediateField.adjoin (residueSubfield B.subtype) {residue u} with hFu
  have hymem : residue y ∈ Fu := by
    rcases hExistsSupportFinset w hwF with hF0 | ⟨cF, hcFB, hcF0, hevF, hrsF⟩
    · rw [hy, hF0, zero_div, residue_zero]; exact Fu.zero_mem
    · have hcH1 : ‖evalTsum t H / cH‖ = 1 := by
        rw [norm_div, hevH, div_self (norm_ne_zero_iff.2 hcH0)]
      have hcF1 : ‖evalTsum t F / cF‖ = 1 := by
        rw [norm_div, hevF, div_self (norm_ne_zero_iff.2 hcF0)]
      have hq : y = cF / cH * ((evalTsum t F / cF) * (evalTsum t H / cH)⁻¹) := by
        rw [hy]; field_simp
      have hq1 : ‖cF / cH‖ ≤ 1 := by
        rw [norm_div, ← hevF, ← hevH, ← norm_div]; exact hyle
      have hinv1 : ‖(evalTsum t H / cH)⁻¹‖ = 1 := by rw [norm_inv, hcH1, inv_one]
      rw [hq, residue_mul hq1 (by rw [norm_mul, hcF1, hinv1, one_mul]), residue_mul hcF1.le hinv1.le, residue_inv hcH1]
      refine Fu.mul_mem ?_ (Fu.mul_mem hrsF (Fu.inv_mem hrsH))
      have hm : residue (cF / cH) ∈ residueSubfield B.subtype := residue_mem_residueSubfield B (B.div_mem hcFB hcHB)
      exact Fu.algebraMap_mem ⟨_, hm⟩
  have hιmem : ∀ i, residue (ι (f₀.coeff i)) ∈ residueSubfield B.subtype := fun i => residue_mem_residueSubfield B (hιB _)
  set PolB : (residueSubfield B.subtype)[X] := ∑ i ∈ Finset.range (e + 1),
    Polynomial.C (⟨residue (ι (f₀.coeff i)), hιmem i⟩ : residueSubfield B.subtype) * Polynomial.X ^ i with hPolBdef
  have hPolB : Polynomial.aeval (residue y) PolB = residue ((f₀.map ι).eval y) := by
    rw [hev, residue_sum _ _ (fun i _ => by
      rw [norm_mul, norm_pow]; exact mul_le_one₀ (hfι i) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hyle))]
    simp only [PolB, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [residue_mul (hfι i) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hyle), residue_pow hyle]; rfl
  have hPolB0 : PolB ≠ 0 := by
    intro h0
    have hc := congrArg (fun P => P.coeff e) h0
    simp only [PolB, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single e] at hc
    · simp only [if_true, mul_one] at hc
      have hc' := congrArg Subtype.val hc
      simp only [hcoe, map_one, residue_one, ZeroMemClass.coe_zero] at hc'
      exact one_ne_zero hc'
    · intro i _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.self_mem_range_succ e) h
  have halgy : IsAlgebraic (residueSubfield B.subtype) (residue y) :=
    ⟨PolB, hPolB0, by rw [hPolB, (residue_eq_zero_iff (norm_eval_le_one ι f₀ hfι hyle)).2 hfιy]⟩
  obtain ⟨⟨θ', hθ'⟩, hθ'eq⟩ := mem_range_algebraMap_of_isAlgebraic_of_mem_adjoin (residue u) htr (residue y) hymem halgy
  obtain ⟨⟨z, hzB⟩, hz1, hzθ⟩ := (mem_residueSubfield_iff B.subtype).1 hθ'
  have hz1' : ‖z‖ ≤ 1 := hz1
  have hrszy : residue z = residue y := by rw [← hθ'eq]; exact hzθ
  have hyz : ‖z - y‖ < 1 := (residue_eq_residue_iff hz1' hyle).1 hrszy
  have hfz : ‖(f₀.map ι).eval z‖ < 1 := norm_lt_one_of_norm_sub_lt_one hfιy (norm_eval_sub_eval_lt_one ι f₀ hfι hz1' hyle hyz)
  have hdz := norm_eval_derivative_eq_one ι f₀ u₀ v₀ hfι (fun i => by rw [← hnorm]; exact hu i)
    (fun i => by rw [← hnorm]; exact hv i) (fun i => by rw [← hnorm]; exact hΔ i) hz1' hfz
  obtain ⟨c, hc⟩ := hB z hzB f₀ hfι hz1' hfz hdz
  have hc1 : ‖ι c‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (ι c - z) z
    rw [sub_add_cancel] at this
    exact this.trans (max_le (by rw [norm_sub_rev]; exact hc.le) hz1')
  have hfc : ‖(f₀.map ι).eval (ι c)‖ < 1 :=
    norm_lt_one_of_norm_sub_lt_one hfz (norm_eval_sub_eval_lt_one ι f₀ hfι hc1 hz1' (by rw [norm_sub_rev]; exact hc))
  have hflc : ‖(f₀.map la).eval (la c)‖ < 1 := by
    rw [eval_map, eval₂_at_apply, hnorm, ← eval₂_at_apply, ← eval_map]; exact hfc
  have hlc1 : ‖la c‖ ≤ 1 := by rw [hnorm]; exact hc1
  have hroot' := (hroot (la c) hlc1).1 hflc
  set ρ : residueSubfield la := ⟨residue (la c), (mem_residueSubfield_iff la).2 ⟨c, hlc1, rfl⟩⟩ with hρdef
  have hρ : (minpoly (residueSubfield la) (residue x)).eval ρ = 0 := by
    apply Subtype.ext
    have : (residueSubfield la).subtype ((minpoly (residueSubfield la) (residue x)).eval ρ) = 0 := by
      rw [← Polynomial.eval₂_at_apply]; exact hroot'
    exact this
  have hθ := eq_algebraMap_of_minpoly_eval_eq_zero (residue x) hint ρ hρ
  exact ⟨c, (residue_eq_residue_iff hx hlc1).1 hθ⟩

end

end Desingularization.NilpotentDerivations.PrimitiveElements
