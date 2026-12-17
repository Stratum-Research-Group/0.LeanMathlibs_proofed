import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.ChartValuativeCriterion
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

section
variable {A : Type u} [CommRing A]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal (w : Valuation A ℝ≥0) (hw : ∀ a, w a ≤ 1) : Ideal A where
  carrier := {a | w a < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (w.map_add a b) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c a ha => by
    show w (c * a) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left bot_le (hw c)) ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.mem_valuationLtOneIdeal {w : Valuation A ℝ≥0} {hw : ∀ a, w a ≤ 1} {a : A} : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal w hw ↔ w a < 1 := Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal_isPrime (w : Valuation A ℝ≥0) (hw : ∀ a, w a ≤ 1) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal w hw).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.mem_valuationLtOneIdeal, map_one]
    exact lt_irrefl 1
  · intro a b hab
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.mem_valuationLtOneIdeal, map_mul] at hab
    by_contra h
    push Not at h
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.mem_valuationLtOneIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.mem_valuationLtOneIdeal, not_lt, not_lt] at h
    have ha : w a = 1 := le_antisymm (hw a) h.1
    have hb : w b = 1 := le_antisymm (hw b) h.2
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl 1 hab

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.fromSpec_mem_support_iff_ideal_le_of_isAffineOpen {V : Scheme.{u}} {U : V.Opens} (hU : IsAffineOpen U) (P : PrimeSpectrum Γ(V, U))
    (I : V.IdealSheafData) :
    hU.fromSpec.base P ∈ I.support ↔ I.ideal ⟨U, hU⟩ ≤ P.asIdeal := by
  have hxU : hU.fromSpec.base P ∈ U := by
    exact (hU.range_fromSpec).subset ⟨P, rfl⟩
  have key : ∀ f : Γ(V, U), hU.fromSpec.base P ∈ V.basicOpen f ↔ f ∉ P.asIdeal := by
    intro f
    have h := congrArg (fun W : (Spec Γ(V, U)).Opens => P ∈ W) (hU.fromSpec_preimage_basicOpen f)
    exact h.to_iff.trans (PrimeSpectrum.mem_basicOpen _ _)
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU, Scheme.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    by_contra hn
    exact h f hf ((key f).2 hn)
  · intro h f hf hx
    exact (key f).1 hx (h hf)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.fromSpec_mem_support_iff_ideal_le {V : Scheme.{u}} (U : V.affineOpens) (P : PrimeSpectrum Γ(V, U))
    (I : V.IdealSheafData) :
    U.2.fromSpec.base P ∈ (I.support : Set V) ↔ I.ideal U ≤ P.asIdeal :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.fromSpec_mem_support_iff_ideal_le_of_isAffineOpen U.2 P I

section
variable {V : Scheme.{u}} (U : V.affineOpens) {w : Valuation Γ(V, U) ℝ≥0}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm_le_one (hw : ∀ a, w a ≤ 1) (J : V.IdealSheafData) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm U w J ≤ 1 := by
  refine csSup_le ⟨_, 0, (J.ideal U).zero_mem, rfl⟩ ?_
  rintro _ ⟨a, -, rfl⟩
  exact_mod_cast hw a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.le_idealSupNorm (hw : ∀ a, w a ≤ 1) {J : V.IdealSheafData} {a : Γ(V, U)} (ha : a ∈ J.ideal U) :
    (w a : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm U w J := by
  refine le_csSup ⟨1, ?_⟩ ⟨a, ha, rfl⟩
  rintro _ ⟨b, -, rfl⟩
  exact_mod_cast hw b

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuative_criterion_of_charts_of_affine_test {p : ℕ} [Fact p.Prime] (hA1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.StrictChartsCoverBoundary.{u} p) (hA2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.RankOnePointsLiftToUntiltPoints.{u} p)
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IdealLeOfRankOneNormLe.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IntegrallyClosedIdealEqOfUntiltNormEq.{u} p := by
  intro V s π ι B hC J J' hJ hJ' _ hsJ' H
  have key : ∀ J J' : V.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf J' → (J'.support : Set V) ⊆ π.support →
      (∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
        ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O), χ.IsStrict π B → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j →
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J') → J ≤ J' := by
    intro J J' hJ' hsJ' H
    refine hB V s π B hC J J' hJ' fun U w hw => ?_
    let P : PrimeSpectrum Γ(V, U) := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal w hw.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal_isPrime w hw.1⟩
    by_cases hZ : π.ideal U ≤ P.asIdeal
    · have hx : U.2.fromSpec.base P ∈ (π.support : Set V) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.fromSpec_mem_support_iff_ideal_le U P π).2 hZ
      obtain ⟨χ, hχ, hxχ⟩ := hA1 V s π B hC _ hx
      obtain ⟨O, _, _, _, Vp, hAC, hF1, j, hj, hN⟩ :=
        hA2 V s π B hC χ hχ U w hw P (fun a => Iff.rfl) hZ hxχ
      rw [← hN J, ← hN J']
      exact le_of_eq (H O Vp hAC hF1 χ j hχ hj)
    · have hx : U.2.fromSpec.base P ∉ (J'.support : Set V) := fun h =>
        hZ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.fromSpec_mem_support_iff_ideal_le U P π).1 (hsJ' h))
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.fromSpec_mem_support_iff_ideal_le] at hx
      obtain ⟨g, hg, hgP⟩ := SetLike.not_le_iff_exists.1 hx
      have hg1 : w g = 1 := le_antisymm (hw.1 g) (not_lt.1 hgP)
      calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm U w J ≤ 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm_le_one U hw.1 J
        _ = (w g : ℝ) := by rw [hg1]; simp
        _ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm U w J' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.le_idealSupNorm U hw.1 hg
  exact le_antisymm (key J J' hJ' hsJ' H)
    (key J' J hJ (by assumption) fun O _ _ _ Vp hAC hF1 χ j hχ hj => (H O Vp hAC hF1 χ j hχ hj).symm)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.ChartValuativeCriterion
