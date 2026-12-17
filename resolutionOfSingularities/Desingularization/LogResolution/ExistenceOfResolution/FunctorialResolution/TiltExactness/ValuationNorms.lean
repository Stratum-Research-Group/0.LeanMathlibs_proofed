import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLemmaConstNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.ValuationNorms
section

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.valuation_unit_eq_one {x : O} (hx : IsUnit x) : V.v x = 1 := by
  obtain ⟨w, hw⟩ := hx.exists_right_inv
  have h := congrArg V.v hw
  rw [map_mul, map_one] at h
  by_contra hne
  have hlt : V.v x < 1 := lt_of_le_of_ne (V.le_one x) hne
  have : V.v x * V.v w < 1 := lt_of_le_of_lt (mul_le_of_le_one_right zero_le (V.le_one w)) hlt
  rw [h] at this
  exact lt_irrefl _ this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.isUnit_of_valuation_not_lt_one {x : O} (hx : ¬ V.v x < 1) : IsUnit x := by
  have h1 : V.v x = 1 := le_antisymm (V.le_one x) (not_lt.1 hx)
  exact isUnit_of_dvd_one (V.dvd_of_le 1 x (by rw [map_one, h1]))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.maximalValuationIdeal : Ideal O where
  carrier := {x | V.v x < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (V.v.map_add a b) (max_lt ha hb)
  zero_mem' := by show V.v 0 < 1; rw [map_zero]; exact zero_lt_one
  smul_mem' := fun c x hx => by
    show V.v (c * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one c)) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.mem_maximalValuationIdeal {x : O} : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.maximalValuationIdeal V ↔ V.v x < 1 := Iff.rfl

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.maximalValuationIdeal_isMaximal : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.maximalValuationIdeal V).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hle hx hxJ => ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.mem_maximalValuationIdeal, map_one] at h; exact lt_irrefl _ h
  · obtain ⟨y, hy⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.isUnit_of_valuation_not_lt_one V hx).exists_right_inv
    rw [← hy]; exact J.mul_mem_right _ hxJ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.uNorm_congr_span {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' := by
  funext x
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  have : ∀ c, Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) =
      Ideal.span {WittVector.teichmuller p c, ξ'} := fun c => by
    rw [Ideal.span_insert, Ideal.span_insert, h]
  simp only [this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.uNorm_sub_teichmuller_le {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (y - WittVector.teichmuller p (WittVector.constantCoeff y)) ≤
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O) := by
  obtain ⟨-, hmul, -, -, -, hle1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzConstantTerm.sub_teichmuller_coeff_zero_mem_span y)
  rw [WittVector.constantCoeff_apply, ← hw, hmul]
  exact mul_le_of_le_one_left zero_le (hle1 w)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.dvd_constantCoeff_of_uNorm_le {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {ϖ : O}
    (hp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O) ≤ V.v ϖ) {y : WittVector p O}
    (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y ≤ V.v ϖ) : ϖ ∣ WittVector.constantCoeff y := by
  obtain ⟨hT, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  apply V.dvd_of_le
  rw [← hT]
  have e : WittVector.teichmuller p (WittVector.constantCoeff y) =
      y - (y - WittVector.teichmuller p (WittVector.constantCoeff y)) := by ring
  rw [e]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzConstantTerm.untiltNorm_sub_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ _ _).trans
    (max_le hy ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.uNorm_sub_teichmuller_le V hξ y).trans hp))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.uNorm_le_of_dvd_constantCoeff {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {ϖ : O}
    (hp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O) ≤ V.v ϖ) {y : WittVector p O}
    (hy : ϖ ∣ WittVector.constantCoeff y) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y ≤ V.v ϖ := by
  obtain ⟨hT, hmul, hadd, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  obtain ⟨r, hr⟩ := hy
  have e : y = WittVector.teichmuller p (WittVector.constantCoeff y) +
      (y - WittVector.teichmuller p (WittVector.constantCoeff y)) := by ring
  rw [e]
  refine (hadd _ _).trans (max_le ?_ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.uNorm_sub_teichmuller_le V hξ y).trans hp))
  rw [hT, hr, map_mul]
  exact mul_le_of_le_one_right zero_le (V.le_one r)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.uNorm_transfer {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {ϖ t w : O} (hϖ : V.v ϖ < 1)
    (hw : V.v w = 1) {X e : WittVector p O}
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (X * e - WittVector.teichmuller p t * WittVector.teichmuller p w) ≤
      V.v ϖ * V.v t)
    (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (e - WittVector.teichmuller p w) ≤ V.v ϖ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (X - WittVector.teichmuller p t) ≤ V.v ϖ * V.v t := by
  obtain ⟨hT, hmul, hadd, -, -, hle1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have hsub := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzConstantTerm.untiltNorm_sub_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ
  have he : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ e = 1 := by
    refine le_antisymm (hle1 e) (not_lt.1 fun hlt => ?_)
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p w) ≤
        max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ e) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (e - WittVector.teichmuller p w)) := by
      have := hsub e (e - WittVector.teichmuller p w); rwa [sub_sub_cancel] at this
    rw [hT, hw] at this
    exact lt_irrefl _ (lt_of_le_of_lt this (max_lt hlt (lt_of_le_of_lt h2 hϖ)))
  have e2 : (X - WittVector.teichmuller p t) * e =
      (X * e - WittVector.teichmuller p t * WittVector.teichmuller p w) -
        WittVector.teichmuller p t * (e - WittVector.teichmuller p w) := by ring
  have := hsub (X * e - WittVector.teichmuller p t * WittVector.teichmuller p w)
    (WittVector.teichmuller p t * (e - WittVector.teichmuller p w))
  rw [← e2, hmul, he, mul_one, hmul, hT] at this
  refine this.trans (max_le h1 ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h2 zero_le

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltExactness.ValuationNorms
