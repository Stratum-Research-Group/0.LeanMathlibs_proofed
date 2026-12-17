import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoeffsInSubalgebra
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace StandardEtaleLaw
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {D : ℕ}

def SatisfiesLawAt (τ : K →ₐ[k] PowerSeries K) (c : K) (x : K) : Prop :=
  ∀ e₁ e₂, seriesCoeff τ e₂ (PowerSeries.coeff e₁ (τ x)) =
    ∑ e ∈ Finset.range (e₁ + e₂ + 1), seriesCoeff τ e x * lawCoeff (c : Ω) e e₁ e₂

theorem seriesCoeff_of_eq_C (τ : K →ₐ[k] PowerSeries K) {z : K} (hz : τ z = PowerSeries.C z) (e : ℕ) :
    seriesCoeff τ e z = if e = 0 then (z : Ω) else 0 := by
  simp only [seriesCoeff, hz, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem satisfiesLawAt_of_eq_C (τ : K →ₐ[k] PowerSeries K) (c : K) {z : K} (hz : τ z = PowerSeries.C z) :
    SatisfiesLawAt τ c z := by
  intro n e2
  rw [Finset.sum_eq_single 0]
  · rw [seriesCoeff_of_eq_C τ hz, if_pos rfl, hz, PowerSeries.coeff_C]
    simp only [lawCoeff, pow_zero, MvPolynomial.coeff_one]
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl, seriesCoeff_of_eq_C τ hz]
      by_cases he : e2 = 0
      · subst he; simp
      · rw [if_neg he, if_neg]
        · simp
        intro h; apply he
        have := congrArg (fun x => x 1) h
        simpa using this.symm
    · rw [if_neg hn]
      have : seriesCoeff τ e2 0 = 0 := by simp [seriesCoeff]
      rw [this, if_neg]
      · simp
      intro h; apply hn
      have := congrArg (fun x => x 0) h
      simpa using this.symm
  · intro e _ he
    rw [seriesCoeff_of_eq_C τ hz, if_neg he, zero_mul]
  · intro h; simp at h

theorem satisfiesLawAt_of_satisfiesLawAt_coords (τ : K →ₐ[k] PowerSeries K) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f)
    (tt : Fin D → K) (θ : K) (G : Polynomial (MvPolynomial (Fin D) k))
    (hroot : (evalCoeffs G tt).eval θ = 0) (hder0 : (Polynomial.derivative (evalCoeffs G tt)).eval θ ≠ 0)
    (hfrac : ∀ x : K, ∃ p q, evalThetaCoords k tt θ q ≠ 0 ∧ x = evalThetaCoords k tt θ p / evalThetaCoords k tt θ q)
    (c : K) (htt : ∀ i, SatisfiesLawAt τ c (tt i)) (f : K) : SatisfiesLawAt τ c f := by
  set T := τ with hT
  let Lh : K →+* PowerSeries (PowerSeries K) := (PowerSeries.map T.toRingHom).comp T.toRingHom
  let Rh : K →+* PowerSeries (PowerSeries K) :=
    (MvPowerSeries.optionEquivLeft Unit K).toRingHom.comp
      ((PowerSeries.substAlgHom (hasSubst_lawPowerSeries c)).toRingHom.comp T.toRingHom)
  have hL : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh x)) : K) : Ω) =
      seriesCoeff T e2 (PowerSeries.coeff n (T x)) := by
    intro x n e2; simp [Lh, PowerSeries.coeff_map, seriesCoeff]
  have hR : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh x)) : K) : Ω) =
      ∑ e ∈ Finset.range (n + e2 + 1), seriesCoeff T e x * lawCoeff (c : Ω) e n e2 := by
    intro x n e2
    change ((MvPowerSeries.coeff (Finsupp.single () e2) (PowerSeries.coeff n
      (MvPowerSeries.optionEquivLeft Unit K (PowerSeries.substAlgHom (hasSubst_lawPowerSeries c) (T x)))) : K) : Ω) = _
    rw [MvPowerSeries.coeff_coeff_optionEquivLeft, PowerSeries.coe_substAlgHom,
      PowerSeries.coeff_subst (hasSubst_lawPowerSeries c)]
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + e2 + 1))]
    · refine (map_sum K.val _ _).trans ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [smul_eq_mul, map_mul, coeff_lawPowerSeries_pow, lawCoeff_eq_coeff_lawPolyOption_pow]
      congr 1
      exact map_coeff_lawPolyOption_pow K.val.toRingHom c d _
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hn
      apply hd
      rw [coeff_lawPowerSeries_pow_eq_zero_of_degree_lt c (by rw [degree_optionElim_single]; omega), smul_zero]
  have hLR : ∀ x, SatisfiesLawAt T c x → Lh x = Rh x := by
    intro x hx
    ext n e2
    change ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh x)) : K) : Ω) =
      ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh x)) : K) : Ω)
    rw [hL, hR]; exact hx n e2
  have hEq : Lh = Rh := by
    refine ringHom_ext_of_eq_on_coords_of_simple_root Lh Rh tt θ G
      (fun a => hLR _ (satisfiesLawAt_of_eq_C T c (by rw [AlgHom.commutes, PowerSeries.algebraMap_apply])))
      (fun i => hLR _ (htt i)) ((PowerSeries.constantCoeff).comp PowerSeries.constantCoeff) ?_ ?_
      hroot hder0 hfrac
    · intro p hp
      exact PowerSeries.isUnit_iff_constantCoeff.2 (PowerSeries.isUnit_iff_constantCoeff.2 hp)
    · apply Subtype.ext
      have h1 := hL θ 0 0
      have h2 := hR θ 0 0
      simp only [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      rw [h1, h2]
      simp [lawCoeff, seriesCoeff, hτ0]
  intro e₁ e₂
  have key := congrArg (fun F => ((PowerSeries.coeff e₂ (PowerSeries.coeff e₁ F) : K) : Ω))
    (RingHom.congr_fun hEq f)
  beta_reduce at key
  rw [hL, hR] at key
  exact key

theorem satisfiesLawAt_of_mul_prod_eq_algebraMap (τ : K →ₐ[k] PowerSeries K) (c : K) {ι : Type*} (s : Finset ι) {a : K} (b : ι → K)
    (hb0 : ∀ i ∈ s, b i ≠ 0) (hb : ∀ i ∈ s, SatisfiesLawAt τ c (b i)) (π : k)
    (hab : a * ∏ i ∈ s, b i = algebraMap k K π) :
    SatisfiesLawAt τ c a := by
  set T := τ with hT
  let Lh : K →+* PowerSeries (PowerSeries K) := (PowerSeries.map T.toRingHom).comp T.toRingHom
  let Rh : K →+* PowerSeries (PowerSeries K) :=
    (MvPowerSeries.optionEquivLeft Unit K).toRingHom.comp
      ((PowerSeries.substAlgHom (hasSubst_lawPowerSeries c)).toRingHom.comp T.toRingHom)
  have hL : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh x)) : K) : Ω) =
      seriesCoeff T e2 (PowerSeries.coeff n (T x)) := by
    intro x n e2; simp [Lh, PowerSeries.coeff_map, seriesCoeff]
  have hR : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh x)) : K) : Ω) =
      ∑ e ∈ Finset.range (n + e2 + 1), seriesCoeff T e x * lawCoeff (c : Ω) e n e2 := by
    intro x n e2
    change ((MvPowerSeries.coeff (Finsupp.single () e2) (PowerSeries.coeff n
      (MvPowerSeries.optionEquivLeft Unit K (PowerSeries.substAlgHom (hasSubst_lawPowerSeries c) (T x)))) : K) : Ω) = _
    rw [MvPowerSeries.coeff_coeff_optionEquivLeft, PowerSeries.coe_substAlgHom,
      PowerSeries.coeff_subst (hasSubst_lawPowerSeries c)]
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + e2 + 1))]
    · refine (map_sum K.val _ _).trans ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [smul_eq_mul, map_mul, coeff_lawPowerSeries_pow, lawCoeff_eq_coeff_lawPolyOption_pow]
      congr 1
      exact map_coeff_lawPolyOption_pow K.val.toRingHom c d _
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hn
      apply hd
      rw [coeff_lawPowerSeries_pow_eq_zero_of_degree_lt c (by rw [degree_optionElim_single]; omega), smul_zero]
  have hLR : ∀ x, SatisfiesLawAt T c x → Lh x = Rh x := by
    intro x hx
    ext n e2
    change ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh x)) : K) : Ω) =
      ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh x)) : K) : Ω)
    rw [hL, hR]; exact hx n e2
  have hRL : ∀ x, Lh x = Rh x → SatisfiesLawAt T c x := by
    intro x hx e₁ e₂
    have key := congrArg (fun F => ((PowerSeries.coeff e₂ (PowerSeries.coeff e₁ F) : K) : Ω)) hx
    beta_reduce at key
    rw [hL, hR] at key
    exact key
  apply hRL
  have hπ : Lh (algebraMap k K π) = Rh (algebraMap k K π) :=
    hLR _ (satisfiesLawAt_of_eq_C T c (by rw [AlgHom.commutes, PowerSeries.algebraMap_apply]))
  have hP : Lh (∏ i ∈ s, b i) = Rh (∏ i ∈ s, b i) := by
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun i hi => hLR _ (hb i hi)
  have hu : IsUnit (Rh (∏ i ∈ s, b i)) :=
    (isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 hb0)).map Rh
  rw [← hab, map_mul, map_mul, hP] at hπ
  exact hu.mul_left_inj.1 hπ

end StandardEtaleLaw
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
