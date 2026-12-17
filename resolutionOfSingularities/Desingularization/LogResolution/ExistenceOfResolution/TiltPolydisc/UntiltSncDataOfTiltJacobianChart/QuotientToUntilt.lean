import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalizedQuotientMap
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.QuotientToUntilt
set_option synthInstance.maxHeartbeats 400000
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (z : Ideal S')
  [hz : (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))).IsPrime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.quotientToUntilt (j : S' →+* WittVector p O) :
    (S' ⧸ Ideal.span {C'.equation p}) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j (C'.equation p)) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp j) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp only [RingHom.comp_apply, map_mul]
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self (j (C'.equation p))), mul_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isUnit_mk_of_untiltNorm_eq_one (j : S' →+* WittVector p O) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C'.equation p))) (m : S')
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C'.equation p)) (j m) = 1) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {j (C'.equation p)}) (j m)) := by
  obtain ⟨-, -, -, -, -, hle, -, hdiv, -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd
  obtain ⟨c, hc⟩ := hdiv 1 (j m) (by rw [h1]; exact hle 1)
  refine isUnit_iff_exists_inv.2 ⟨Ideal.Quotient.mk _ c, ?_⟩
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {j (C'.equation p)})), Ideal.Quotient.eq]
  have e : j m * c - 1 = -(1 - j m * c) := by ring
  rw [e]
  exact (Ideal.neg_mem_iff _).2 hc

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotientToUntilt (hFz : C'.equation p ∈ z) (j : S' →+* WittVector p O) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C'.equation p)))
    (hn : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C'.equation p)) (j s) < 1 ↔ s ∈ z) :
    Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j (C'.equation p)) :=
  IsLocalization.lift (M := (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))).primeCompl)
    (g := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.quotientToUntilt V C' j) (fun ⟨y, hy⟩ => by
      obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hm : m ∉ z := fun h => hy ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.mk_mem_map_iff _ z hFz m).2 h)
      have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C'.equation p)) (j m) = 1 := by
        obtain ⟨-, -, -, -, -, hle, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd
        exact le_antisymm (hle _) (not_lt.1 (fun h => hm ((hn m).1 h)))
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isUnit_mk_of_untiltNorm_eq_one V C' j hd m h1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotientToUntilt_apply (hFz : C'.equation p ∈ z) (j : S' →+* WittVector p O) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C'.equation p)))
    (hn : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C'.equation p)) (j s) < 1 ↔ s ∈ z) (y : S') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotientToUntilt V C' z hFz j hd hn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z y) = Ideal.Quotient.mk _ (j y) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotientToUntilt _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap
  rw [RingHom.comp_apply, IsLocalization.lift_eq]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.untiltRingNorm_localizedQuotientToUntilt_lt_one_iff (hFz : C'.equation p ∈ z) (j : S' →+* WittVector p O) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C'.equation p)))
    (hn : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C'.equation p)) (j s) < 1 ↔ s ∈ z)
    (b : Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V (j (C'.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotientToUntilt V C' z hFz j hd hn b) < 1 ↔ b ∈ maximalIdeal _ := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨-, hmul, -, -, -, hle, -⟩ := hN _ hd
  obtain ⟨y, m, hm, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.exists_localizedQuotient_mul_eq _ z hFz b
  have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isUnit_localizedQuotient _ z hFz m hm
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C'.equation p)) (j m) = 1 :=
    le_antisymm (hle _) (not_lt.1 (fun h => hm ((hn m).1 h)))
  have hθ := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotientToUntilt V C' z hFz j hd hn) he
  rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotientToUntilt_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotientToUntilt_apply] at hθ
  have hnb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V (j (C'.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizedQuotientToUntilt V C' z hFz j hd hn b) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C'.equation p)) (j y) := by
    have h2 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V (j (C'.equation p))) hθ
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mul V _ hN hd, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk V _ hN hd, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk V _ hN hd,
      h1, one_mul] at h2
    exact h2
  rw [hnb, hn]
  have hbm : b ∈ maximalIdeal _ ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z y ∈ maximalIdeal _ := by
    rw [← he]
    constructor
    · intro h
      exact Ideal.mul_mem_left _ _ h
    · intro h
      rcases (IsLocalRing.maximalIdeal.isMaximal _).isPrime.mem_or_mem h with h' | h'
      · exact absurd h' ((mem_maximalIdeal _).not.2 (not_not.2 hu))
      · exact h'
  rw [hbm]
  haveI hloc : IsLocalization.AtPrime
      (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))))
      (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))) := Localization.isLocalization
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap
  rw [RingHom.comp_apply, IsLocalization.AtPrime.to_map_mem_maximal_iff
      (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))))
      (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p}))),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.mk_mem_map_iff _ z hFz]

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.QuotientToUntilt
