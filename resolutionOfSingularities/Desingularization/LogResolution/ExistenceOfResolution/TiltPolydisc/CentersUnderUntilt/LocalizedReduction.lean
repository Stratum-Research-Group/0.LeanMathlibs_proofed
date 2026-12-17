import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalizedQuotientMap
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ChartSection
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.LocalizedReduction
set_option synthInstance.maxHeartbeats 400000
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.isUnit_of_valuation_eq_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {o : O} (h : V.v o = 1) : IsUnit o :=
  isUnit_of_dvd_one (V.dvd_of_le 1 o (by rw [h, map_one]))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.valuation_eq_one_of_not_mem (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S' : Type u} [CommRing S'] (z : Ideal S') (τ : S' →+* O)
    (hn : ∀ s, V.v (τ s) < 1 ↔ s ∈ z) (m : S') (hm : m ∉ z) : V.v (τ m) = 1 :=
  le_antisymm (V.le_one _) (not_lt.1 (fun h => hm ((hn m).1 h)))

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S' : Type u} [CommRing S'] (z : Ideal S')
  [hz : (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).IsPrime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.reductionModP (τ : S' →+* O) : (S' ⧸ Ideal.span {(p : S')}) →+* O :=
  Ideal.Quotient.lift _ τ (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero])

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localizedReduction (hpz : (p : S') ∈ z) (τ : S' →+* O) (hu : ∀ m, m ∉ z → V.v (τ m) = 1) :
    Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))) →+* O :=
  IsLocalization.lift (M := (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).primeCompl)
    (g := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.reductionModP (p := p) τ) (fun ⟨y, hy⟩ => by
      obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hm : m ∉ z := fun h => hy ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.mk_mem_map_iff _ z hpz m).2 h)
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.isUnit_of_valuation_eq_one V (hu m hm))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localizedReduction_mk (hpz : (p : S') ∈ z) (τ : S' →+* O) (hu : ∀ m, m ∉ z → V.v (τ m) = 1) (y : S') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localizedReduction V z hpz τ hu (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z y) = τ y := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localizedReduction _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap
  rw [RingHom.comp_apply, IsLocalization.lift_eq]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.valuation_localizedReduction_lt_one_iff [z.IsPrime] (hpz : (p : S') ∈ z) (τ : S' →+* O) (hu : ∀ m, m ∉ z → V.v (τ m) = 1)
    (hn : ∀ s, V.v (τ s) < 1 ↔ s ∈ z)
    (b : Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')})))) :
    V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localizedReduction V z hpz τ hu b) < 1 ↔ b ∈ maximalIdeal _ := by
  obtain ⟨-, -, -, hmax, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isLocalizedQuotientHom_localizedQuotient (p : S') z hpz
  obtain ⟨y, m, hm, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.exists_localizedQuotient_mul_eq _ z hpz b
  have hum := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isUnit_localizedQuotient _ z hpz m hm
  have hθ := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localizedReduction V z hpz τ hu) he
  rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localizedReduction_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localizedReduction_mk] at hθ
  have hv : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localizedReduction V z hpz τ hu b) = V.v (τ y) := by
    rw [← hθ, map_mul, hu m hm, one_mul]
  rw [hv, hn y, ← hmax y, ← he]
  constructor
  · intro h
    rcases (maximalIdeal.isMaximal _).isPrime.mem_or_mem h with h1 | h1
    · exact absurd hum ((mem_maximalIdeal _).1 h1)
    · exact h1
  · intro h
    exact Ideal.mul_mem_left _ _ h

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.LocalizedReduction
