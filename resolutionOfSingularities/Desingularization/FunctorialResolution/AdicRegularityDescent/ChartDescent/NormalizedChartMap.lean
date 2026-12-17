import Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.ExtendedCharts
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.AdicApproximation MvPolynomial

variable {k : Type u} [Field k] {A₁ : Type u} [CommRing A₁] [Algebra k A₁] (c : ℕ) (σZ : Type)
  (s : MvPolynomial σZ k) (J : Ideal A₁) (j : A₁)

noncomputable abbrev ExtendedNormalizedChart := normalizedBlowupChart (J.map (baseInclusion k A₁ c σZ s)) (baseInclusion k A₁ c σZ s j)

theorem mem_normalizedChart_iff {S : Type u} [CommRing S] (I : Ideal S) (x : S) (y : Localization.Away x) :
    y ∈ normalizedBlowupChart I x ↔ IsIntegral (blowupChart I x) y := by
  rfl

theorem extendedChartMap_mem_blowupChart (y : Localization.Away j) (hy : y ∈ blowupChart J j) :
    extendedChartMap c σZ s j y ∈ blowupChart (J.map (baseInclusion k A₁ c σZ s)) (baseInclusion k A₁ c σZ s j) := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [map_mul, extendedChartMap_algebraMap, extendedChartMap_invSelf]
    exact Algebra.subset_adjoin ⟨baseInclusion k A₁ c σZ s a, Ideal.mem_map_of_mem _ ha, rfl⟩
  | algebraMap r =>
    rw [extendedChartMap_algebraMap]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

noncomputable def blowupChartMap : blowupChart J j →+* blowupChart (J.map (baseInclusion k A₁ c σZ s)) (baseInclusion k A₁ c σZ s j) :=
  ((extendedChartMap c σZ s j).comp (algebraMap (blowupChart J j) (Localization.Away j))).codRestrict _
    (fun y => extendedChartMap_mem_blowupChart c σZ s J j y y.2)

theorem extendedChartMap_mem_normalizedChart (y : Localization.Away j) (hy : y ∈ normalizedBlowupChart J j) :
    extendedChartMap c σZ s j y ∈ ExtendedNormalizedChart c σZ s J j := by
  rw [mem_normalizedChart_iff] at hy ⊢
  exact IsIntegral.map_of_comp_eq (blowupChartMap c σZ s J j) (extendedChartMap c σZ s j)
    (by ext x; rfl) hy

noncomputable def normalizedChartMap : normalizedBlowupChart J j →+* ExtendedNormalizedChart c σZ s J j :=
  ((extendedChartMap c σZ s j).comp (algebraMap (normalizedBlowupChart J j) (Localization.Away j))).codRestrict _
    (fun y => extendedChartMap_mem_normalizedChart c σZ s J j y y.2)

noncomputable def normalizedChartPolynomialEval : MvPolynomial σZ (MvPolynomial (Fin c) (normalizedBlowupChart J j)) →+* ExtendedNormalizedChart c σZ s J j :=
  eval₂Hom (eval₂Hom (normalizedChartMap c σZ s J j)
    (fun i => algebraMap (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (ExtendedNormalizedChart c σZ s J j)
      (algebraMap (DoublePolynomialRing (A₁ := A₁) c σZ) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (C (X i)))))
    (fun z => algebraMap (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (ExtendedNormalizedChart c σZ s J j)
      (algebraMap (DoublePolynomialRing (A₁ := A₁) c σZ) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (X z)))

theorem val_comp_normalizedChartPolynomialEval : (algebraMap (ExtendedNormalizedChart c σZ s J j) (ExtendedChartLocalization c σZ s j)).comp (normalizedChartPolynomialEval c σZ s J j) =
    (chartPolynomialEval c σZ s j).comp (MvPolynomial.map (MvPolynomial.map (algebraMap (normalizedBlowupChart J j) (Localization.Away j)))) := by
  apply MvPolynomial.ringHom_ext
  · intro p
    simp only [RingHom.comp_apply, map_C, normalizedChartPolynomialEval, chartPolynomialEval, eval₂Hom_C]
    refine DFunLike.congr_fun (f := (algebraMap (ExtendedNormalizedChart c σZ s J j)
      (ExtendedChartLocalization c σZ s j)).comp (eval₂Hom (normalizedChartMap c σZ s J j) _))
      (g := (eval₂Hom (extendedChartMap c σZ s j) (extendedCoordinate c σZ s j)).comp
        (MvPolynomial.map (algebraMap (normalizedBlowupChart J j) (Localization.Away j)))) ?_ p
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, eval₂Hom_C, map_C]
      rfl
    · intro i
      simp only [RingHom.comp_apply, eval₂Hom_X', map_X]
      rfl
  · intro z
    simp only [RingHom.comp_apply, map_X, normalizedChartPolynomialEval, chartPolynomialEval, eval₂Hom_X']
    rfl

theorem normalizedChartPolynomialEval_injective [IsDomain A₁] (hj : j ≠ 0) (hs : s ≠ 0) : Function.Injective (normalizedChartPolynomialEval c σZ s J j) := by
  have hinj : Function.Injective ((chartPolynomialEval c σZ s j).comp (MvPolynomial.map
      (MvPolynomial.map (algebraMap (normalizedBlowupChart J j) (Localization.Away j))))) := by
    rw [RingHom.coe_comp]
    exact (chartPolynomialEval_injective c σZ s j hj hs).comp
      (MvPolynomial.map_injective _ (MvPolynomial.map_injective _ (fun a b h => Subtype.ext h)))
  rw [← val_comp_normalizedChartPolynomialEval c σZ s J j, RingHom.coe_comp] at hinj
  exact hinj.of_comp

end Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent
