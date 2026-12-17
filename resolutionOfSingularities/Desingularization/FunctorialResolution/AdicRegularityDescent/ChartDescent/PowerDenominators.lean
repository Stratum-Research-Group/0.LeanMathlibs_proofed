import Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.DenominatorInChart
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.AdicApproximation MvPolynomial

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {k : Type u} [Field k] {A₁ : Type u} [CommRing A₁] [Algebra k A₁] (c : ℕ) (σZ : Type)
  (s : MvPolynomial σZ k) (J : Ideal A₁) (j : A₁)

theorem chartPolynomialEval_localizedDenominator : chartPolynomialEval c σZ s j (localizedDenominator c σZ s j) = denominatorInChart c σZ s j := by
  exact congrArg (fun q => q (liftedDenominator (A₁ := A₁) c σZ s)) (chartPolynomialEval_comp_map c σZ s j)

theorem chartPolynomialEval_C_C (w : Localization.Away j) : chartPolynomialEval c σZ s j (C (C w)) = extendedChartMap c σZ s j w := by
  simp only [chartPolynomialEval, coe_eval₂Hom, eval₂_C]

theorem exists_pow_mul_eq_chartPolynomialEval (y : ExtendedChartLocalization c σZ s j) : ∃ (pL : LocalizedDoublePolynomialRing c σZ j) (m : ℕ), y * denominatorInChart c σZ s j ^ m = chartPolynomialEval c σZ s j pL := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (baseInclusion k A₁ c σZ s j) y
  obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj (liftedDenominator (A₁ := A₁) c σZ s) a
  refine ⟨MvPolynomial.map (MvPolynomial.map (algebraMap A₁ (Localization.Away j))) b *
    C (C (IsLocalization.Away.invSelf j ^ n)), m, ?_⟩
  have hcomp := congrArg (fun q => q b) (chartPolynomialEval_comp_map c σZ s j)
  simp only [RingHom.comp_apply] at hcomp
  rw [map_mul, hcomp, chartPolynomialEval_C_C, map_pow, extendedChartMap_invSelf, ← hb, map_mul, map_pow, ← ha]
  have hu := IsLocalization.Away.mul_invSelf (S := ExtendedChartLocalization c σZ s j) (baseInclusion k A₁ c σZ s j)
  calc y * denominatorInChart c σZ s j ^ m
      = y * denominatorInChart c σZ s j ^ m * ((algebraMap _ (ExtendedChartLocalization c σZ s j)) (baseInclusion k A₁ c σZ s j) *
          IsLocalization.Away.invSelf (baseInclusion k A₁ c σZ s j)) ^ n := by rw [hu, one_pow, mul_one]
    _ = _ := by simp only [denominatorInChart]; ring

section

variable [IsDomain A₁]

theorem liftedDenominator_ne_zero (hs : s ≠ 0) : liftedDenominator (A₁ := A₁) c σZ s ≠ 0 := by
  have hinj : Function.Injective (algebraMap k (MvPolynomial (Fin c) A₁)) := (algebraMap k (MvPolynomial (Fin c) A₁)).injective
  intro h
  apply hs
  apply MvPolynomial.map_injective _ hinj
  simpa using h

theorem isDomain_awayMvPolynomial (hs : s ≠ 0) : IsDomain (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) := by
  exact IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (liftedDenominator_ne_zero c σZ s hs))

theorem baseInclusion_injective (hs : s ≠ 0) : Function.Injective (baseInclusion k A₁ c σZ s) := by
  have h1 : Function.Injective (algebraMap (DoublePolynomialRing (A₁ := A₁) c σZ) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (liftedDenominator_ne_zero c σZ s hs))
  have h2 : Function.Injective ((C : MvPolynomial (Fin c) A₁ →+* DoublePolynomialRing (A₁ := A₁) c σZ).comp (C : A₁ →+* MvPolynomial (Fin c) A₁)) :=
    (C_injective _ _).comp (C_injective _ _)
  exact h1.comp h2

theorem isDomain_extendedChartLocalization (hj : j ≠ 0) (hs : s ≠ 0) : IsDomain (ExtendedChartLocalization c σZ s j) := by
  have := isDomain_awayMvPolynomial (A₁ := A₁) c σZ s hs
  have hne : baseInclusion k A₁ c σZ s j ≠ 0 := by
    intro h
    apply hj
    apply baseInclusion_injective c σZ s hs
    rw [h, map_zero]
  exact IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hne)

noncomputable abbrev denominatorInNormalizedChart : ExtendedNormalizedChart c σZ s J j :=
  algebraMap (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (ExtendedNormalizedChart c σZ s J j)
    (algebraMap (DoublePolynomialRing (A₁ := A₁) c σZ) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (liftedDenominator (A₁ := A₁) c σZ s))

theorem exists_pow_mul_eq_chartPolynomialEval_map (hj : j ≠ 0) (hs : s ≠ 0) (y : ExtendedNormalizedChart c σZ s J j) :
    ∃ (p : MvPolynomial σZ (MvPolynomial (Fin c) (normalizedBlowupChart J j))) (m : ℕ),
      chartPolynomialEval c σZ s j (MvPolynomial.map (MvPolynomial.map (algebraMap (normalizedBlowupChart J j) (Localization.Away j))) p) =
        (y : ExtendedChartLocalization c σZ s j) * denominatorInChart c σZ s j ^ m := by
  have hE : IsDomain (ExtendedChartLocalization c σZ s j) := isDomain_extendedChartLocalization c σZ s j hj hs
  have hy : IsIntegral (blowupChart (J.map (baseInclusion k A₁ c σZ s)) (baseInclusion k A₁ c σZ s j))
      (y : ExtendedChartLocalization c σZ s j) := (mem_normalizedChart_iff _ _ _).mp y.2
  have hB' := exists_pow_mul_mem_range_of_mem_blowupChart c σZ s J j
  have hu := denominatorInChart_mem_range c σZ s J j
  have hM := exists_monic_of_isIntegral_mul_pow _ _ hu (fun b => hB' _ b.2) _ hy
  obtain ⟨M, q, hq, hqy⟩ := hM
  obtain ⟨pL, m', hpL⟩ := exists_pow_mul_eq_chartPolynomialEval c σZ s j (y * denominatorInChart c σZ s j ^ M)
  obtain ⟨r, hr⟩ := denominatorInChart_mem_range c σZ s J j
  let _ : Algebra (MvPolynomial σZ (MvPolynomial (Fin c) (blowupChart J j))) (ExtendedChartLocalization c σZ s j) :=
    (blowupChartPolynomialEval c σZ s J j).toAlgebra
  have hw : IsIntegral (MvPolynomial σZ (MvPolynomial (Fin c) (blowupChart J j))) (y * denominatorInChart c σZ s j ^ M) :=
    ⟨q, hq, hqy⟩
  have hd : IsIntegral (MvPolynomial σZ (MvPolynomial (Fin c) (blowupChart J j))) (denominatorInChart c σZ s j ^ m') := by
    rw [← hr, ← map_pow]
    exact isIntegral_algebraMap
  have hint : IsIntegral (MvPolynomial σZ (MvPolynomial (Fin c) (blowupChart J j))) (chartPolynomialEval c σZ s j pL) := by
    rw [← hpL]
    exact hw.mul hd
  let φ : MvPolynomial σZ (MvPolynomial (Fin c) (Localization.Away j)) →ₐ[MvPolynomial σZ (MvPolynomial (Fin c) (blowupChart J j))]
      ExtendedChartLocalization c σZ s j :=
    { chartPolynomialEval c σZ s j with commutes' := fun _ => rfl }
  have hpI : IsIntegral (MvPolynomial σZ (MvPolynomial (Fin c) (blowupChart J j))) pL :=
    (isIntegral_algHom_iff φ (chartPolynomialEval_injective c σZ s j hj hs)).mp hint
  have hcoeff : ∀ n e, IsIntegral (blowupChart J j) ((pL.coeff n).coeff e) := fun n e =>
    MvPolynomial.isIntegral_iff_isIntegral_coeff.mp (MvPolynomial.isIntegral_iff_isIntegral_coeff.mp hpI n) e
  have hmem : pL ∈ Set.range (MvPolynomial.map (MvPolynomial.map (algebraMap (normalizedBlowupChart J j) (Localization.Away j)))) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hx
    rw [Set.mem_range, ← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro z hz
    obtain ⟨e, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hz
    exact ⟨⟨_, (mem_normalizedChart_iff J j _).mpr (hcoeff n e)⟩, rfl⟩
  obtain ⟨p, hp⟩ := hmem
  refine ⟨p, M + m', ?_⟩
  rw [hp, ← hpL, pow_add, mul_assoc]

theorem exists_pow_mul_eq_normalizedChartPolynomialEval (hj : j ≠ 0) (hs : s ≠ 0) (y : ExtendedNormalizedChart c σZ s J j) :
    ∃ (p : MvPolynomial σZ (MvPolynomial (Fin c) (normalizedBlowupChart J j))) (m : ℕ),
      y * denominatorInNormalizedChart c σZ s J j ^ m = normalizedChartPolynomialEval c σZ s J j p := by
  obtain ⟨p, m, hp⟩ := exists_pow_mul_eq_chartPolynomialEval_map c σZ s J j hj hs y
  refine ⟨p, m, Subtype.ext ?_⟩
  have hv : ((normalizedChartPolynomialEval c σZ s J j p : ExtendedNormalizedChart c σZ s J j) : ExtendedChartLocalization c σZ s j) =
      chartPolynomialEval c σZ s j (MvPolynomial.map (MvPolynomial.map (algebraMap (normalizedBlowupChart J j) (Localization.Away j))) p) :=
    congrArg (fun q => q p) (val_comp_normalizedChartPolynomialEval c σZ s J j)
  rw [hv, hp]
  push_cast
  rfl

end

end Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent
