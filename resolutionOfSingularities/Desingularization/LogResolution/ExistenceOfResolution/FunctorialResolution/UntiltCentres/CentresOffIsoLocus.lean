import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.CenteredValuations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.AffineValuationTest
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.UntiltPointUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.LiftUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.LiftsOfRestrictionIsomorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.NormalizedBlowupIsoOffCentreCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.TiltPointsOfColours
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.CentresOffIsoLocus
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.valuationRing_untiltRing (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)] :
    ValuationRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) := by
  obtain ⟨-, -, hmul, -, -, hιn, hint⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp ξ hξ
  rw [ValuationRing.iff_isInteger_or_isInteger (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ)]
  intro z
  by_cases hz : z = 0
  · left
    rw [hz]
    exact ⟨0, map_zero _⟩
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ z * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ z⁻¹ = 1 := by
    rw [← hmul, mul_inv_cancel₀ hz, ← map_one (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ)), hιn,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_one Vp ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hξ]
  by_cases hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ z ≤ 1
  · left
    obtain ⟨x, hx⟩ := (hint z).1 hle
    exact ⟨x, hx⟩
  · right
    have hle' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ z⁻¹ ≤ 1 := by
      by_contra hb
      push Not at hb hle
      have := mul_lt_mul'' hle hb (zero_le ..) (zero_le ..)
      rw [one_mul, h1] at this
      exact lt_irrefl _ this
    obtain ⟨x, hx⟩ := (hint _).1 hle'
    exact ⟨x, hx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.exists_centre_of_isIso_off_centre (hIso : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.NormalizedBlowupIsIsoOffCentre.{u}) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (K : X.V.IdealSheafData)
    (hK : (K.support : Set X.V) ⊆ X.π.support) (W : Scheme.{u}) (ν : W ⟶ X.V) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (hχ : χ.IsStrictWithColours X L γ)
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) :
    ∃ w : W, ν.base w ∈ Set.range χ.c.base ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift ν (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) w := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isNoetherianRing_intLocalization.{u} p
  have : LocallyOfFiniteType X.str := X.crs.2.1
  have : IsLocallyNoetherian X.V := LocallyOfFiniteType.isLocallyNoetherian X.str
  have hprop : IsProper ν := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hN
  have hiso : IsIso (ν ∣_ K.support.compl) := hIso X.V W K ν hN X.crs.2.2.2.2.1
  have hdist := hj.2
  have : IsDomain (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.isDomain Vp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hdist
  have : ValuationRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.valuationRing_untiltRing Vp _ hdist
  let g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) :=
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))
  have hg : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base g ∉ (X.π.support : Set X.V) := by
    intro hmem
    have h2 : g ∈ (X.π.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j)).support := by
      rw [Scheme.IdealSheafData.support_comap]
      exact hmem
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, Scheme.IdealSheafData.comap_comp,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.comap_eq_specIdealSheaf_span X.π χ hχ.2.2.2.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, Ideal.map_span,
      Set.image_singleton, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.mem_support_span_singleton_iff] at h2
    have h4 : Ideal.Quotient.mk (Ideal.span {j (χ.C.equation p)}) (j (∏ i, χ.C.coord i ^ χ.C.α i)) = 0 := h2
    rw [Ideal.Quotient.eq_zero_iff_mem] at h4
    have h5 := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hdist).2.2.2.2.1 _).2 h4
    obtain ⟨τ₀, hτ, hne0, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltNorm_monomial Vp χ j hj
    rw [hτ] at h5
    exact hne0 (Vp.eq_zero _ h5)
  let R := WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}
  have hgen : ∀ x : Spec (CommRingCat.of (FractionRing R)),
      (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base x ∈ K.support.compl := by
    intro x
    have hx : (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))).base x = g := by
      apply PrimeSpectrum.ext
      show Ideal.comap (algebraMap R (FractionRing R)) (show PrimeSpectrum (FractionRing R) from x).asIdeal = ⊥
      rw [Ideal.eq_bot_of_prime (show PrimeSpectrum (FractionRing R) from x).asIdeal]
      exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R (FractionRing R))
    rw [Scheme.Hom.comp_apply, hx]
    exact fun h => hg (hK h)
  obtain ⟨a, ha, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.exists_lift_of_isIso_restrict ν K.support.compl _ hgen
  have hex : ValuativeCriterion.Existence ν := by
    have h : UniversallyClosed ν := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let S : ValuativeCommSq ν :=
    { R := R, K := FractionRing R, i₁ := a, i₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j, commSq := ⟨ha⟩ }
  obtain ⟨l⟩ := (hex S).exists_lift
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  let m : Spec (CommRingCat.of R) := (⟨M, hM.isPrime⟩ : PrimeSpectrum R)
  have hm : IsClosed ({m} : Set (Spec (CommRingCat.of R))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hM
  have hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  refine ⟨l.l.base m, ?_, l.l, l.fac_right, fun x hx => ?_⟩
  · rw [← Scheme.Hom.comp_apply, l.fac_right]
    change (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j)) ≫ χ.c).base m ∈ _
    rw [Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  · have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.closed_point_eq_maximal_ideal Vp _ hC hdist x hx
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.closed_point_eq_maximal_ideal Vp _ hC hdist m hm
    have : x = m := PrimeSpectrum.ext (h1.trans h2.symm)
    rw [this]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.CentresOffIsoLocus
