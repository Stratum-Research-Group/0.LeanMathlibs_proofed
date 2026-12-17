import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.CenterValuation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.FractionsOutsideSupport
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.SpanOfCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.ResidueMaps

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.valuationMaximalIdeal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Ideal O where
  carrier := {x | Vp.v x < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (Vp.v.map_add a b) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    show Vp.v (c * x) < 1
    rw [Vp.v.map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one c)) hx

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : WittVector p O →+* O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.valuationMaximalIdeal Vp :=
  (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.valuationMaximalIdeal Vp)).comp WittVector.constantCoeff

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap_eq_zero_iff (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp x = 0 ↔ Vp.v (WittVector.constantCoeff x) < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap_eq_iff (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (x y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp y ↔ Vp.v (WittVector.constantCoeff (x - y)) < 1 := by
  rw [← sub_eq_zero, ← map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap_eq_zero_iff]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap_eq_zero_of_mem {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {ξ x : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (hx : x ∈ Ideal.span {ξ}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp x = 0 :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap_eq_zero_iff Vp x).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.valuation_constantCoeff_lt_one_of_mem hξ hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap_teichmuller (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (b : O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp (WittVector.teichmuller p b) = Ideal.Quotient.mk _ b := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMapQuotient (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    WittVector p O ⧸ Ideal.span {ξ} →+* O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.valuationMaximalIdeal Vp :=
  Ideal.Quotient.lift _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp) (fun _ hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap_eq_zero_of_mem hξ hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMapQuotient_mk (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMapQuotient Vp ξ hξ (Ideal.Quotient.mk _ x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp x := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.hasSameCenter_iff {S : Type*} [CommRing S] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j j' : S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j' ↔ ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp (j' s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp (j s) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter
  exact forall_congr' fun s => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap_eq_iff Vp _ _).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.exists_teichmuller_correction (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {π₀ ρ₀ ε : O}
    {w : WittVector p O} (hw : IsUnit w) (hv : Vp.v ρ₀ = Vp.v π₀) (hε : Vp.v ε < 1) :
    ∃ β : O, Vp.v β < 1 ∧
      WittVector.teichmuller p π₀ * w * WittVector.teichmuller p β - WittVector.teichmuller p (ρ₀ * ε) ∈
        Ideal.span {ξ} := by
  obtain ⟨c, hc⟩ : π₀ ∣ ρ₀ := Vp.dvd_of_le _ _ (le_of_eq hv)
  obtain ⟨β, hβ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed Vp hAC ξ hξ (↑hw.unit⁻¹ * WittVector.teichmuller p (c * ε))
  refine ⟨β, ?_, ?_⟩
  · have e : WittVector.teichmuller p β = ↑hw.unit⁻¹ * WittVector.teichmuller p (c * ε) -
        (↑hw.unit⁻¹ * WittVector.teichmuller p (c * ε) - WittVector.teichmuller p β) := by ring
    have hcβ : WittVector.constantCoeff (WittVector.teichmuller p β) = β := by
      rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    have hcx : WittVector.constantCoeff (WittVector.teichmuller p (c * ε)) = c * ε := by
      rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    rw [← hcβ, e, map_sub, map_mul, hcx]
    refine lt_of_le_of_lt (Vp.v.map_sub _ _) (max_lt ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallCenter.valuation_constantCoeff_lt_one_of_mem hξ hβ))
    rw [Vp.v.map_mul, Vp.v.map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one _)) ?_
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one _)) hε
  · have e : WittVector.teichmuller p π₀ * w * WittVector.teichmuller p β - WittVector.teichmuller p (ρ₀ * ε) =
        -(WittVector.teichmuller p π₀ * w) *
          (↑hw.unit⁻¹ * WittVector.teichmuller p (c * ε) - WittVector.teichmuller p β) := by
      have h1 : w * ↑hw.unit⁻¹ = 1 := hw.mul_val_inv
      rw [hc, mul_assoc, map_mul, map_mul, map_mul]
      linear_combination (WittVector.teichmuller p π₀ * WittVector.teichmuller p c * WittVector.teichmuller p ε) * h1
    rw [e]
    exact Ideal.mul_mem_left _ _ hβ

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.ResidueMaps
