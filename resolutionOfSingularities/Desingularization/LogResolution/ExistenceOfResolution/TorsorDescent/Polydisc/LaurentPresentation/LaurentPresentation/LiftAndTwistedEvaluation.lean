import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentEvaluationSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentPresentationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PowerSeriesExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PowerSeriesExpansionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.LiftAndTwistedEvaluation
open scoped BigOperators
open NNReal
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

section
variable {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {l : ℕ} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation K P l)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.apply_lift_eq_twistedEval (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (h1 : ∀ x ∈ D.A, P.seminorm x ≤ 1) (θ : D.A →+* MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ))
    (hθ : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.mapPowerSeries P l (θ a) = D.powerSeriesExpansion (D.pre a)) (γ : Fin l → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ)
    (χ : MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)
    (hχC : ∀ o, χ (MvPowerSeries.C o) = algebraMap _ _ o) (hχU : ∀ i, χ (1 + MvPowerSeries.X i) = γ i)
    (a : D.A) : χ (θ a) = D.twistedEval γ a := by
  have ho : ∀ d, ∃ o : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ, algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) o = P.η ⟨D.homogeneousTerm a d, D.subalgebra_le_support (D.hterm a d)⟩ := by
    intro d
    have hle := h1 _ (D.hterm a d)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.seminorm_eq_untiltFieldNorm P (D.subalgebra_le_support (D.hterm a d))] at hle
    exact ((hC P.ξ P.dist).2.2.2.2.2.2 _).1 (by exact_mod_cast hle)
  choose o ho using ho
  set Y := ∑ d ∈ (D.pre a).coeff.support, MvPowerSeries.C (o d) *
    ((∏ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.oneAddXUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) i ^ d i : (MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ))ˣ) : MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ))
  have hmapU : ∀ (F : Type u) [CommRing F] (g : MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) →+* F) (d : Fin l →₀ ℤ),
      g ((∏ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.oneAddXUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) i ^ d i : (MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ))ˣ) : MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ)) =
        ((∏ i, (Units.map g.toMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.oneAddXUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) i)) ^ d i : Fˣ) : F) := by
    intro F _ g d
    have e : (∏ i, (Units.map g.toMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.oneAddXUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) i)) ^ d i) =
        Units.map g.toMonoidHom (∏ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.oneAddXUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) i ^ d i) := by
      rw [map_prod]; simp [map_zpow]
    rw [e, Units.coe_map]; rfl
  have hY : θ a = Y := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.mapPowerSeries_injective
    rw [hθ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.map_eq_sum_single_coeff, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.powerSeriesExpansion_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.laurentLift_eq_eval_of_mem D _ (D.subalgebra_le_support (D.hterm a d)), map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.mapPowerSeries, MvPowerSeries.map_C, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.mapPowerSeries, ho d]
    congr 1
    rw [hmapU _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.mapPowerSeries P l) d]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.units_map_mapPowerSeries_oneAddXUnit]
  have hγ : ∀ i, Units.map χ.toMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.oneAddXUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) i) = γ i := fun i => Units.ext (by
    rw [Units.coe_map]; exact hχU i)
  rw [hY, map_sum, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.twistedEval_eq_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, hχC, ho d, hmapU _ χ d]
  simp only [hγ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.algebraMap_constantCoeff_lift_eq_eval (θ : D.A →+* MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ)) (hθ : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.mapPowerSeries P l (θ a) = D.powerSeriesExpansion (D.pre a)) (a : D.A) :
    algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (MvPowerSeries.constantCoeff (θ a)) = P.η ⟨a, D.subalgebra_le_support a.2⟩ := by
  have h := congrArg MvPowerSeries.constantCoeff (hθ a)
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.mapPowerSeries at h
  rw [MvPowerSeries.constantCoeff_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.constantCoeff_powerSeriesExpansion] at h
  rw [h, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.twistedEval_one]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.twistedEval, mul_one]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.isUnit_lift_of_untiltFieldNorm_eq_one (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (θ : D.A →+* MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ))
    (hθ : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.mapPowerSeries P l (θ a) = D.powerSeriesExpansion (D.pre a)) (a : D.A) (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (P.η ⟨a, D.subalgebra_le_support a.2⟩) = 1) :
    IsUnit (θ a) := by
  haveI := (hC P.ξ P.dist).2.1
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  set o := MvPowerSeries.constantCoeff (θ a)
  have ho := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.algebraMap_constantCoeff_lift_eq_eval D θ hθ a
  set z := P.η ⟨a, D.subalgebra_le_support a.2⟩
  have hz0 : z ≠ 0 := by
    intro h; rw [h, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_zero hC P.dist] at ha; exact zero_ne_one ha
  have hzi : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ z⁻¹ ≤ 1 := by
    have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_mul hC P.dist z z⁻¹
    rw [mul_inv_cancel₀ hz0, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.untiltFieldNorm_one hC P.dist, ha, one_mul] at hm
    exact hm.symm.le
  obtain ⟨o', ho'⟩ := ((hC P.ξ P.dist).2.2.2.2.2.2 _).1 hzi
  refine IsUnit.of_mul_eq_one o' (IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) ?_)
  rw [map_mul, ho, ho', mul_inv_cancel₀ hz0, map_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.exists_lift_localizationAt [FaithfulSMul k K'] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (θ : D.A →+* MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ))
    (hθ : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.mapPowerSeries P l (θ a) = D.powerSeriesExpansion (D.pre a)) {𝔭 : Ideal D.A} (h𝔭 : 𝔭.IsPrime)
    (hu : ∀ b : D.A, b ∉ 𝔭 → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (P.η ⟨b, D.subalgebra_le_support b.2⟩) = 1) :
    ∃ θL : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭 →+* MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ),
      ∀ (r : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭) (a b : D.A), b ∉ 𝔭 → (r : K') = a / b → θL r * θ b = θ a := by
  let _ : Algebra D.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭) := (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt D.A 𝔭)).toRingHom.toAlgebra
  have hL : IsLocalization 𝔭.primeCompl (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt h𝔭 (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt D.A 𝔭)
  have hU : ∀ y : 𝔭.primeCompl, IsUnit (θ y) := fun y => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.isUnit_lift_of_untiltFieldNorm_eq_one D hC θ hθ y (hu y y.2)
  let g : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭 →+* MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) := IsLocalization.lift (M := 𝔭.primeCompl) hU
  have hg : ∀ a : D.A, g (algebraMap D.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭) a) = θ a := fun a =>
    IsLocalization.lift_eq (M := 𝔭.primeCompl) (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭) hU a
  refine ⟨g, fun r a b hb hr => ?_⟩
  have hb0 : (b : K') ≠ 0 := by
    intro h
    have hb' : b = 0 := Subtype.ext h
    exact hb (hb' ▸ 𝔭.zero_mem)
  have hm : r * algebraMap D.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭) b = algebraMap D.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭) a := Subtype.ext (by
    show (r : K') * b = a
    rw [hr, div_mul_cancel₀ _ hb0])
  rw [← hg b, ← map_mul, hm, hg]
end
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.LiftAndTwistedEvaluation
