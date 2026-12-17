import Desingularization.SemistableReduction.StableCharts.PowerSeriesCoefficientsIn
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace CompositionLaw
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LawPowerSeries
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {D : ℕ}

def CompositionLawAt (τ : K →ₐ[k] PowerSeries K) (c : K) (x : K) : Prop :=
  ∀ e₁ e₂, powerSeriesCoeff τ e₂ (PowerSeries.coeff e₁ (τ x)) =
    ∑ e ∈ Finset.range (e₁ + e₂ + 1), powerSeriesCoeff τ e x * groupLawCoeff (c : Ω) e e₁ e₂

theorem powerSeriesCoeff_of_eq_C (τ : K →ₐ[k] PowerSeries K) {z : K} (hz : τ z = PowerSeries.C z) (e : ℕ) :
    powerSeriesCoeff τ e z = if e = 0 then (z : Ω) else 0 := by
  simp only [powerSeriesCoeff, hz, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem compositionLawAt_of_eq_C (τ : K →ₐ[k] PowerSeries K) (c : K) {z : K} (hz : τ z = PowerSeries.C z) :
    CompositionLawAt τ c z := by
  intro n e2
  rw [Finset.sum_eq_single 0]
  · rw [powerSeriesCoeff_of_eq_C τ hz, if_pos rfl, hz, PowerSeries.coeff_C]
    simp only [groupLawCoeff, pow_zero, MvPolynomial.coeff_one]
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl, powerSeriesCoeff_of_eq_C τ hz]
      by_cases he : e2 = 0
      · subst he
        simp
      · rw [if_neg he, if_neg]
        · simp
        intro h
        apply he
        have := congrArg (fun x => x 1) h
        simpa using this.symm
    · rw [if_neg hn]
      have : powerSeriesCoeff τ e2 0 = 0 := by simp [powerSeriesCoeff]
      rw [this, if_neg]
      · simp
      intro h
      apply hn
      have := congrArg (fun x => x 0) h
      simpa using this.symm
  · intro e _ he
    rw [powerSeriesCoeff_of_eq_C τ hz, if_neg he, zero_mul]
  · intro h
    simp at h

theorem compositionLawAt_of_coords (τ : K →ₐ[k] PowerSeries K) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f)
    (tt : Fin D → K) (θ : K) (G : Polynomial (MvPolynomial (Fin D) k))
    (hroot : (mapAevalCoordinates G tt).eval θ = 0) (hder0 : (Polynomial.derivative (mapAevalCoordinates G tt)).eval θ ≠ 0)
    (hfrac : ∀ x : K, ∃ p q, evalPrimitiveCoordinates k tt θ q ≠ 0 ∧ x = evalPrimitiveCoordinates k tt θ p / evalPrimitiveCoordinates k tt θ q)
    (c : K) (htt : ∀ i, CompositionLawAt τ c (tt i)) (f : K) : CompositionLawAt τ c f := by
  set T := τ with hT
  let Lh : K →+* PowerSeries (PowerSeries K) := (PowerSeries.map T.toRingHom).comp T.toRingHom
  let Rh : K →+* PowerSeries (PowerSeries K) :=
    (MvPowerSeries.optionEquivLeft Unit K).toRingHom.comp
      ((PowerSeries.substAlgHom (hasSubst_lawPowerSeries c)).toRingHom.comp T.toRingHom)
  have hL : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh x)) : K) : Ω) =
      powerSeriesCoeff T e2 (PowerSeries.coeff n (T x)) := by
    intro x n e2
    simp [Lh, PowerSeries.coeff_map, powerSeriesCoeff]
  have hR : ∀ x n e2, ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh x)) : K) : Ω) =
      ∑ e ∈ Finset.range (n + e2 + 1), powerSeriesCoeff T e x * groupLawCoeff (c : Ω) e n e2 := by
    intro x n e2
    change ((MvPowerSeries.coeff (Finsupp.single () e2) (PowerSeries.coeff n
      (MvPowerSeries.optionEquivLeft Unit K (PowerSeries.substAlgHom (hasSubst_lawPowerSeries c) (T x)))) : K) : Ω) = _
    rw [MvPowerSeries.coeff_coeff_optionEquivLeft, PowerSeries.coe_substAlgHom,
      PowerSeries.coeff_subst (hasSubst_lawPowerSeries c)]
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + e2 + 1))]
    · refine (map_sum K.val _ _).trans ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [smul_eq_mul, map_mul, coeff_lawPowerSeries_pow, groupLawCoeff_eq_coeff_lawPolynomialOption_pow]
      congr 1
      exact map_coeff_lawPolynomialOption_pow K.val.toRingHom c d _
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hn
      apply hd
      rw [coeff_lawPowerSeries_pow_eq_zero_of_degree_lt c (by rw [degree_optionElim_single]; omega), smul_zero]
  have hLR : ∀ x, CompositionLawAt T c x → Lh x = Rh x := by
    intro x hx
    ext n e2
    change ((PowerSeries.coeff e2 (PowerSeries.coeff n (Lh x)) : K) : Ω) =
      ((PowerSeries.coeff e2 (PowerSeries.coeff n (Rh x)) : K) : Ω)
    rw [hL, hR]
    exact hx n e2
  have hEq : Lh = Rh := by
    refine ringHom_ext_of_separable_root Lh Rh tt θ G
      (fun a => hLR _ (compositionLawAt_of_eq_C T c (by rw [AlgHom.commutes, PowerSeries.algebraMap_apply])))
      (fun i => hLR _ (htt i)) ((PowerSeries.constantCoeff).comp PowerSeries.constantCoeff) ?_ ?_
      hroot hder0 hfrac
    · intro p hp
      exact PowerSeries.isUnit_iff_constantCoeff.2 (PowerSeries.isUnit_iff_constantCoeff.2 hp)
    · apply Subtype.ext
      have h1 := hL θ 0 0
      have h2 := hR θ 0 0
      simp only [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      rw [h1, h2]
      simp [groupLawCoeff, powerSeriesCoeff, hτ0]
  intro e₁ e₂
  have key := congrArg (fun F => ((PowerSeries.coeff e₂ (PowerSeries.coeff e₁ F) : K) : Ω))
    (RingHom.congr_fun hEq f)
  beta_reduce at key
  rw [hL, hR] at key
  exact key

end CompositionLaw
end Desingularization.SemistableReduction.FormalFlows
