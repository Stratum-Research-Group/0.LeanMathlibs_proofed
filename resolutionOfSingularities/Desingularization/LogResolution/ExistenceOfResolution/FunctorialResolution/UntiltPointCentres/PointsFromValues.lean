import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.MoveLiftUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.UntiltNormConstantTerm
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.BaseChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ValuationSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ChartDistanceProperties
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SamePointAndCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.PointsFromValues
open AlgebraicGeometry CategoryTheory Opposite NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.algebraMap_integers_injective (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    Function.Injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ)) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.isDomain Vp ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hξ
  exact IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.span_eq_span_of_values {S : Type u} [CommRing S] (j : S →+* WittVector p O) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (FF0 : S) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j FF0)) (σ : S →+* Kf) (hσ : σ FF0 = 0)
    (hv : ∃ h : σ FF0 ∈ P.R, P.η ⟨_, h⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (j FF0))) :
    Ideal.span {j FF0} = Ideal.span {P.ξ} := by
  obtain ⟨h, he⟩ := hv
  have h0 : (⟨σ FF0, h⟩ : P.R) = 0 := Subtype.ext hσ
  rw [h0, map_zero] at he
  have h1 : Ideal.Quotient.mk (Ideal.span {P.ξ}) (j FF0) = 0 :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.algebraMap_integers_injective P.ξ P.dist (by rw [← he, map_zero])
  rw [Ideal.Quotient.eq_zero_iff_mem] at h1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.span_eq_of_isDistinguished Vp P.dist hd h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.samePoint_of_values {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} {U U₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (c₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U₀)
    (j : c.S →+* WittVector p O) (j₀ : c₀.S →+* WittVector p O) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (hsp : Ideal.span {j (c.C.equation p)} = Ideal.span {P.ξ}) (hsp₀ : Ideal.span {j₀ (c₀.C.equation p)} = Ideal.span {P.ξ})
    (hv : ∀ s, ∃ h : ((c.σ s : c.A) : Kf) ∈ P.R,
      P.η ⟨_, h⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (j s)))
    (hv₀ : ∀ s, ∃ h : ((c₀.σ s : c₀.A) : Kf) ∈ P.R,
      P.η ⟨_, h⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (j₀ s))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DefinesSamePoint c c₀ j j₀ := by
  refine ⟨hsp.trans hsp₀.symm, fun s s₂ s₀ s₀' heq => ?_⟩
  rw [hsp, ← Ideal.Quotient.eq_zero_iff_mem]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.algebraMap_integers_injective P.ξ P.dist
  obtain ⟨h1, e1⟩ := hv s
  obtain ⟨h2, e2⟩ := hv s₂
  obtain ⟨h3, e3⟩ := hv₀ s₀
  obtain ⟨h4, e4⟩ := hv₀ s₀'
  rw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, ← e1, ← e2, ← e3, ← e4, ← map_mul, ← map_mul,
    map_zero]
  have : (⟨_, h1⟩ : P.R) * ⟨_, h4⟩ = ⟨_, h2⟩ * ⟨_, h3⟩ := Subtype.ext heq
  rw [this, sub_self]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_untiltNorm_of_values (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) {a : Kf} {x : WittVector p O}
    (hv : ∃ h : a ∈ P.R, P.η ⟨_, h⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (Ideal.Quotient.mk _ x)) :
    a ∈ P.R ∧ P.seminorm a = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp P.ξ x : ℝ) := by
  obtain ⟨h, he⟩ := hv
  refine ⟨h, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_norm_of_mem P h, he, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_algebraMap Vp P.ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) P.dist, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.norm_mk_eq_untiltNorm Vp P.ξ P.dist]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.untiltNorm_eq_one_iff (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (x : WittVector p O) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x : ℝ) = 1 ↔ ¬ Vp.v (WittVector.constantCoeff x) < 1 := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.untiltNorm_lt_one_iff_constantCoeff Vp hAC ξ hξ x]
  have hle := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.2.1 x
  constructor
  · intro h hlt
    have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x : ℝ) < 1 := by exact_mod_cast hlt
    linarith
  · intro h
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x = 1 := le_antisymm hle (not_lt.mp h)
    rw [this]; simp

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.PointsFromValues
