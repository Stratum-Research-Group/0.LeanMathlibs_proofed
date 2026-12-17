import Desingularization.FunctorialResolution.AdicRegularityDescent.Conditions
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.AdicApproximation MvPolynomial

section

variable {k : Type u} [Field k] {A₁ : Type u} [CommRing A₁] [Algebra k A₁] (c : ℕ) (σZ : Type)
  (s : MvPolynomial σZ k) (j : A₁)

abbrev DoublePolynomialRing := MvPolynomial σZ (MvPolynomial (Fin c) A₁)

noncomputable abbrev liftedDenominator : DoublePolynomialRing (A₁ := A₁) c σZ := MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s

abbrev ExtendedChartLocalization := Localization.Away (baseInclusion k A₁ c σZ s j)

noncomputable def extendedChartMap : Localization.Away j →+* ExtendedChartLocalization c σZ s j :=
  IsLocalization.Away.map (Localization.Away j) (ExtendedChartLocalization c σZ s j) (baseInclusion k A₁ c σZ s) j

theorem extendedChartMap_algebraMap (a : A₁) : extendedChartMap c σZ s j (algebraMap A₁ _ a) = algebraMap (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (ExtendedChartLocalization c σZ s j) (baseInclusion k A₁ c σZ s a) := by
  simp only [extendedChartMap, IsLocalization.Away.map, IsLocalization.map_eq]

theorem extendedChartMap_invSelf : extendedChartMap c σZ s j (IsLocalization.Away.invSelf j) = IsLocalization.Away.invSelf (baseInclusion k A₁ c σZ s j) := by
  simp only [extendedChartMap, IsLocalization.Away.map, IsLocalization.Away.invSelf, IsLocalization.map_mk', map_one]

noncomputable abbrev extendedCoordinate (i : Fin c) : ExtendedChartLocalization c σZ s j :=
  algebraMap (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (ExtendedChartLocalization c σZ s j) (algebraMap (DoublePolynomialRing (A₁ := A₁) c σZ) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (C (X i)))

noncomputable abbrev extendedParameter (z : σZ) : ExtendedChartLocalization c σZ s j :=
  algebraMap (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (ExtendedChartLocalization c σZ s j) (algebraMap (DoublePolynomialRing (A₁ := A₁) c σZ) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (X z))

noncomputable def chartPolynomialEval : MvPolynomial σZ (MvPolynomial (Fin c) (Localization.Away j)) →+* ExtendedChartLocalization c σZ s j :=
  eval₂Hom (eval₂Hom (extendedChartMap c σZ s j) (extendedCoordinate c σZ s j)) (extendedParameter c σZ s j)

theorem chartPolynomialEval_comp_map : (chartPolynomialEval c σZ s j).comp (MvPolynomial.map (MvPolynomial.map (algebraMap A₁ (Localization.Away j)))) =
    (algebraMap (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (ExtendedChartLocalization c σZ s j)).comp (algebraMap (DoublePolynomialRing (A₁ := A₁) c σZ) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)) := by
  apply MvPolynomial.ringHom_ext
  · intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [chartPolynomialEval, extendedChartMap_algebraMap, baseInclusion]
    | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul] at hp ⊢
      rw [hp]
      simp [chartPolynomialEval, extendedCoordinate]
  · intro z
    simp [chartPolynomialEval, extendedParameter]

end

section

variable {k : Type u} [Field k] {A₁ : Type u} [CommRing A₁] [IsDomain A₁] [Algebra k A₁] (c : ℕ) (σZ : Type)
  (s : MvPolynomial σZ k) (j : A₁)

noncomputable abbrev localizedDenominator : MvPolynomial σZ (MvPolynomial (Fin c) (Localization.Away j)) :=
  MvPolynomial.map (MvPolynomial.map (algebraMap A₁ (Localization.Away j))) (liftedDenominator (A₁ := A₁) c σZ s)

abbrev LocalizedDoublePolynomialRing := MvPolynomial σZ (MvPolynomial (Fin c) (Localization.Away j))

abbrev DenominatorLocalization := Localization.Away (localizedDenominator c σZ s j)

noncomputable def awayDenominatorMapOfBase : AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s →+* DenominatorLocalization c σZ s j :=
  IsLocalization.Away.lift (liftedDenominator (A₁ := A₁) c σZ s)
    (g := (algebraMap (LocalizedDoublePolynomialRing c σZ j) (DenominatorLocalization c σZ s j)).comp
      (MvPolynomial.map (MvPolynomial.map (algebraMap A₁ (Localization.Away j)))))
    (by
      show IsUnit (algebraMap (LocalizedDoublePolynomialRing c σZ j) (DenominatorLocalization c σZ s j) (localizedDenominator c σZ s j))
      exact IsLocalization.Away.algebraMap_isUnit _)

theorem awayDenominatorMapOfBase_algebraMap (p : DoublePolynomialRing (A₁ := A₁) c σZ) :
    awayDenominatorMapOfBase c σZ s j (algebraMap (DoublePolynomialRing (A₁ := A₁) c σZ) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) p) =
    algebraMap (LocalizedDoublePolynomialRing c σZ j) (DenominatorLocalization c σZ s j) (MvPolynomial.map (MvPolynomial.map (algebraMap A₁ (Localization.Away j))) p) := by
  simp only [awayDenominatorMapOfBase, IsLocalization.Away.lift, IsLocalization.lift_eq, RingHom.comp_apply]

theorem isUnit_awayDenominatorMapOfBase : IsUnit (awayDenominatorMapOfBase c σZ s j (baseInclusion k A₁ c σZ s j)) := by
  show IsUnit (awayDenominatorMapOfBase c σZ s j (algebraMap (DoublePolynomialRing (A₁ := A₁) c σZ) _ (C (C j))))
  rw [awayDenominatorMapOfBase_algebraMap]
  simp only [MvPolynomial.map_C]
  exact (((IsLocalization.Away.algebraMap_isUnit j).map C).map C).map _

noncomputable def awayDenominatorMap : ExtendedChartLocalization c σZ s j →+* DenominatorLocalization c σZ s j :=
  IsLocalization.Away.lift (baseInclusion k A₁ c σZ s j) (isUnit_awayDenominatorMapOfBase c σZ s j)

theorem awayDenominatorMap_algebraMap (x : AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) :
    awayDenominatorMap c σZ s j (algebraMap _ (ExtendedChartLocalization c σZ s j) x) = awayDenominatorMapOfBase c σZ s j x := by
  simp only [awayDenominatorMap, IsLocalization.Away.lift, IsLocalization.lift_eq]

theorem awayDenominatorMap_comp_chartPolynomialEval : (awayDenominatorMap c σZ s j).comp (chartPolynomialEval c σZ s j) = algebraMap (LocalizedDoublePolynomialRing c σZ j) (DenominatorLocalization c σZ s j) := by
  have hbase : ((awayDenominatorMap c σZ s j).comp (extendedChartMap c σZ s j)) =
      ((algebraMap (LocalizedDoublePolynomialRing c σZ j) (DenominatorLocalization c σZ s j)).comp C).comp C := by
    apply IsLocalization.ringHom_ext (Submonoid.powers j)
    ext a
    simp [extendedChartMap_algebraMap, awayDenominatorMap_algebraMap, baseInclusion,
      awayDenominatorMapOfBase_algebraMap]
  apply MvPolynomial.ringHom_ext
  · intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have := DFunLike.congr_fun hbase a
      simpa [chartPolynomialEval] using this
    | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul] at hp ⊢
      rw [hp]
      simp [chartPolynomialEval, extendedCoordinate, awayDenominatorMap_algebraMap,
        awayDenominatorMapOfBase_algebraMap]
  · intro z
    simp [chartPolynomialEval, extendedParameter, awayDenominatorMap_algebraMap,
      awayDenominatorMapOfBase_algebraMap]

theorem chartPolynomialEval_injective (hj : j ≠ 0) (hs : s ≠ 0) : Function.Injective (chartPolynomialEval c σZ s j) := by
  have : IsDomain (Localization.Away j) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hj)
  have hne : localizedDenominator c σZ s j ≠ 0 := by
    simp only [localizedDenominator, liftedDenominator, MvPolynomial.map_map]
    intro h
    apply hs
    have hinj : Function.Injective (MvPolynomial.map
        ((MvPolynomial.map (algebraMap A₁ (Localization.Away j))).comp
          (algebraMap k (MvPolynomial (Fin c) A₁))) : MvPolynomial σZ k → _) :=
      MvPolynomial.map_injective _ (RingHom.injective _)
    exact hinj (by rw [h, map_zero])
  have hinj : Function.Injective (algebraMap (LocalizedDoublePolynomialRing c σZ j) (DenominatorLocalization c σZ s j)) :=
    IsLocalization.injective (DenominatorLocalization c σZ s j)
      (M := Submonoid.powers (localizedDenominator c σZ s j))
      (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  rw [← awayDenominatorMap_comp_chartPolynomialEval, RingHom.coe_comp] at hinj
  exact hinj.of_comp

end

end Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent
