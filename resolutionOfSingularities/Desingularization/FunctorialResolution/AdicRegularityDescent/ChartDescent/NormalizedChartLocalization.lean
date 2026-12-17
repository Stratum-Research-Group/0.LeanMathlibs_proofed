import Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.PowerDenominators
import Desingularization.FunctorialResolution.FormalTubes.NoetherianCharts.IntegralClosure
import Desingularization.FunctorialResolution.FormalTubes.PolynomialRegularity.LocalRings
import Desingularization.FunctorialResolution.FiniteNormalization.FinitenessOverFiniteType
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.AdicApproximation MvPolynomial

section

variable {k : Type u} [Field k] {A₁ : Type u} [CommRing A₁] [Algebra k A₁] (c : ℕ) (σZ : Type)
  (s : MvPolynomial σZ k) (J : Ideal A₁) (j : A₁)

noncomputable abbrev fieldToNormalizedChart : k →+* normalizedBlowupChart J j := (algebraMap A₁ (normalizedBlowupChart J j)).comp (algebraMap k A₁)

noncomputable abbrev denominatorOverNormalizedChart : MvPolynomial σZ (MvPolynomial (Fin c) (normalizedBlowupChart J j)) :=
  MvPolynomial.map (C.comp (fieldToNormalizedChart J j)) s

private theorem normalizedChartPolynomialEval_map_aux (p : MvPolynomial σZ k) :
    normalizedChartPolynomialEval c σZ s J j (MvPolynomial.map (C.comp (fieldToNormalizedChart J j)) p) =
      algebraMap (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (ExtendedNormalizedChart c σZ s J j)
        (algebraMap (DoublePolynomialRing (A₁ := A₁) c σZ) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)
          (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    apply Subtype.ext
    simp only [MvPolynomial.map_C, RingHom.comp_apply, normalizedChartPolynomialEval, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_C]
    show extendedChartMap c σZ s j (algebraMap A₁ (Localization.Away j) (algebraMap k A₁ a)) = _
    rw [extendedChartMap_algebraMap]
    rfl
  | add p q hp hq => simp only [RingHom.map_add, hp, hq]
  | mul_X p z hp =>
    have hX : normalizedChartPolynomialEval c σZ s J j (X z) =
        algebraMap (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (ExtendedNormalizedChart c σZ s J j)
          (algebraMap (DoublePolynomialRing (A₁ := A₁) c σZ) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)
            (X z)) := by
      simp only [normalizedChartPolynomialEval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    simp only [map_mul, MvPolynomial.map_X, hp, hX]

theorem normalizedChartPolynomialEval_denominator : normalizedChartPolynomialEval c σZ s J j (denominatorOverNormalizedChart c σZ s J j) = denominatorInNormalizedChart c σZ s J j := by
  exact normalizedChartPolynomialEval_map_aux c σZ s J j s

theorem isLocalization_normalizedChartPolynomialEval [IsDomain A₁] (hj : j ≠ 0) (hs : s ≠ 0) :
    letI := (normalizedChartPolynomialEval c σZ s J j).toAlgebra
    IsLocalization (Submonoid.powers (denominatorOverNormalizedChart c σZ s J j)) (ExtendedNormalizedChart c σZ s J j) := by
  let _ := (normalizedChartPolynomialEval c σZ s J j).toAlgebra
  have hden := normalizedChartPolynomialEval_denominator c σZ s J j
  have hunit : IsUnit (denominatorInNormalizedChart c σZ s J j) :=
    (IsLocalization.Away.algebraMap_isUnit (S := AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)
      (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s)).map
      (algebraMap (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (ExtendedNormalizedChart c σZ s J j))
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    show IsUnit (normalizedChartPolynomialEval c σZ s J j (denominatorOverNormalizedChart c σZ s J j ^ n))
    rw [map_pow, hden]
    exact hunit.pow n
  · intro y
    obtain ⟨p, m, hpm⟩ := exists_pow_mul_eq_normalizedChartPolynomialEval c σZ s J j hj hs y
    refine ⟨⟨p, ⟨_, m, rfl⟩⟩, ?_⟩
    show y * normalizedChartPolynomialEval c σZ s J j (denominatorOverNormalizedChart c σZ s J j ^ m) =
      normalizedChartPolynomialEval c σZ s J j p
    rw [map_pow, hden, hpm]
  · intro x y hxy
    exact ⟨1, by rw [normalizedChartPolynomialEval_injective c σZ s J j hj hs hxy]⟩

end

end Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent
