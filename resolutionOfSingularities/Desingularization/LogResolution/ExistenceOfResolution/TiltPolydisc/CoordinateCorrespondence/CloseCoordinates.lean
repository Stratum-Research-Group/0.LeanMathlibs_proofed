import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.SameCenterMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.UltrametricNorms
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.CloseCoordinates
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.val_eq_one_of_not_lt_one {a : O} (h : ¬ V.v a < 1) : V.v a = 1 :=
  le_antisymm (V.le_one a) (not_lt.1 h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.coordinate_close_iff_tilt {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (τP τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb)
    (Rb : Subalgebra kb Kb) {S' : Type u} [CommRing S'] (z : Ideal S')
    [(z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).IsPrime]
    (ιK : Kb →+* FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (x : Kb) (hxR : x ∈ Rb) (hPR : Rb ≤ τP.R) (hQR : Rb ≤ τQ.R) (t : S')
    (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (hwu : IsUnit w)
    (hιx : ιK x = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z t * w)) (σP σQ : S' →+* O)
    (hlP : ∀ (x : Kb) (hx : x ∈ τP.R), x ∈ Rb → ∀ s m : S', m ∉ z →
      ιK x * algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z m) =
        algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s) →
      τP.η ⟨x, hx⟩ * algebraMap O (FractionRing O) (σP m) = algebraMap O (FractionRing O) (σP s))
    (hlQ : ∀ (x : Kb) (hx : x ∈ τQ.R), x ∈ Rb → ∀ s m : S', m ∉ z →
      ιK x * algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z m) =
        algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s) →
      τQ.η ⟨x, hx⟩ * algebraMap O (FractionRing O) (σQ m) = algebraMap O (FractionRing O) (σQ s))
    (hcP : ∀ s, s ∈ z ↔ V.v (σP s) < 1) (hcQ : ∀ s, s ∈ z ↔ V.v (σQ s) < 1)
    (hres : ∀ s, V.v (σQ s - σP s) < 1) :
    (∃ (h : x ∈ τP.R) (h' : x ∈ τQ.R), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V (τQ.η ⟨x, h'⟩ - τP.η ⟨x, h⟩) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V (τP.η ⟨x, h⟩)) ↔
      V.v (σQ t - σP t) < V.v (σP t) := by
  set I := z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))
  obtain ⟨⟨a, m⟩, hmk⟩ := IsLocalization.mk'_surjective I.primeCompl (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) w
  simp only at hmk
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨m', hm'⟩ := Ideal.Quotient.mk_surjective (m : S' ⧸ Ideal.span {(p : S')})
  have hm'z : m' ∉ z := by
    intro h
    apply m.2
    rw [← hm']
    exact Ideal.mem_map_of_mem _ h
  have ha'z : a' ∉ z := by
    intro h
    rw [← hmk] at hwu
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) I _ m).1 hwu) (Ideal.mem_map_of_mem _ h)
  have hψ : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s =
      algebraMap (S' ⧸ Ideal.span {(p : S')}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (Ideal.Quotient.mk _ s) :=
    fun s => rfl
  have key : ιK x * algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z m') =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (t * a')) := by
    rw [hιx, ← map_mul, hψ m', hm', ← hmk, mul_assoc, IsLocalization.mk'_spec,
      map_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z), hψ a']
  have hF : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.isDomain V
  have eP := hlP x (hPR hxR) hxR (t * a') m' hm'z key
  have eQ := hlQ x (hQR hxR) hxR (t * a') m' hm'z key
  have vPm := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.val_eq_one_of_not_lt_one V (fun h => hm'z ((hcP m').2 h))
  have vQm := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.val_eq_one_of_not_lt_one V (fun h => hm'z ((hcQ m').2 h))
  have vPa := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.val_eq_one_of_not_lt_one V (fun h => ha'z ((hcP a').2 h))
  have vQa := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.val_eq_one_of_not_lt_one V (fun h => ha'z ((hcQ a').2 h))
  set ι := algebraMap O (FractionRing O)
  set X := τQ.η ⟨x, hQR hxR⟩
  set Y := τP.η ⟨x, hPR hxR⟩
  set M := ι (σP m') * ι (σQ m')
  have hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V M = 1 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_algebraMap, vPm, vQm, one_mul]
  have e1 : (X - Y) * M = ι (σQ t * (σQ a' * σP m') - σP t * (σP a' * σQ m')) := by
    rw [map_mul] at eP eQ
    simp only [ι, map_sub, map_mul] at eP eQ ⊢
    linear_combination (algebraMap O (FractionRing O) (σP m')) * eQ -
      (algebraMap O (FractionRing O) (σQ m')) * eP
  have e2 : Y * M = ι (σP t * (σP a' * σQ m')) := by
    rw [map_mul] at eP
    simp only [ι, map_mul] at eP ⊢
    linear_combination (algebraMap O (FractionRing O) (σQ m')) * eP
  have hnX : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V (X - Y) = V.v (σQ t * (σQ a' * σP m') - σP t * (σP a' * σQ m')) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_algebraMap V, ← e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_mul, hM, mul_one]
  have hnY : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V Y = V.v (σP t * (σP a' * σQ m')) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_algebraMap V, ← e2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_mul, hM, mul_one]
  have hu : V.v (σQ a' * σP m' - σP a' * σQ m') < 1 := by
    have e : σQ a' * σP m' - σP a' * σQ m' =
        (σQ a' - σP a') * σP m' + σP a' * -(σQ m' - σP m') := by ring
    rw [e]
    refine (V.v.map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul, vPm, mul_one]
      exact hres a'
    · rw [map_mul, vPa, one_mul, Valuation.map_neg]
      exact hres m'
  have hiff := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_mul_unit_sub_lt_iff V.v (fun x y => V.v.map_add x y) (fun x => V.v.map_neg x)
    (fun x y => V.v.map_mul x y)
    (dP := σP t) (dQ := σQ t) (by rw [map_mul, vPa, vQm, one_mul])
    (by rw [map_mul, vQa, vPm, one_mul]) hu
  constructor
  · rintro ⟨h, h', hlt⟩
    exact hiff.1 (by rw [← hnX, ← hnY]; exact hlt)
  · intro hlt
    exact ⟨hPR hxR, hQR hxR, by rw [hnX, hnY]; exact hiff.2 hlt⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.CloseCoordinates
