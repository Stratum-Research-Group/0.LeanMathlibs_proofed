import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.TiltPairEstimate
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.UntiltPointRestrictionToBase
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.SameCenter
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.MoveLiftOfBaseMap
section
section

open NNReal

universe u w w'

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
  {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {N : ℕ} {S₁ : Type w} [CommRing S₁]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.isMoveLift_comp_baseMap (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (hN : 1 ≤ N) (J : S₁ →+* WittVector p O)
    (β : Fin nB → O) (τ : Fin n → O)
    (hbv : ∀ b, J (G.bv b) = WittVector.teichmuller p (β b)) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C (J.comp G.ι₁) τ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V CB N ((J.comp G.ι₁).comp B.L.Φ) β (J.comp G.ψ) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB (J.comp G.ψ) (fun i => ∏ l, τ l ^ B.L.a i l) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (J (G.ψ (CB.equation p))) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V CB ((J.comp G.ι₁).comp B.L.Φ) (J.comp G.ψ) =
        V.v (∏ i, (fun i => ∏ l, τ l ^ B.L.a i l) i ^ CB.α i) ^ N *
          Finset.univ.sup (fun i => V.v (β i)) := by
  set j := J.comp G.ι₁ with hjdef
  set τB : Fin nB → O := fun i => ∏ l, τ l ^ B.L.a i l with hτB
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB (j.comp B.L.Φ) τB := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isPointLift_comp V B.L hj
  obtain ⟨W, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.exists_units_map_prod_coord_pow_eq V CB N (j.comp B.L.Φ) τB hB
  set c := (∏ i, τB i ^ CB.α i) ^ N with hc
  have hlt : V.v c < 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.v_prod_pow_exponent_pow_lt_one V CB _ τB hB N hN
  let I : Ideal (WittVector p O) := Ideal.span {WittVector.teichmuller p c}
  have hT : j (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) ∈ I := Ideal.mem_span_singleton.mpr ⟨(W : WittVector p O), hW⟩
  have hJs : ∀ s, J (G.ι₁ s) = j s := fun s => rfl
  have hmemI : ∀ sB, J (G.ψ sB) - j (B.L.Φ sB) ∈ I := fun sB => by
    have hle : Ideal.span (Set.range fun i => G.ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * G.bv i) ≤ I.comap J := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, map_mul, hJs, hbv]
      exact I.mul_mem_right _ hT
    have h := hle (G.hψΦ sB)
    rw [Ideal.mem_comap, map_sub, hJs] at h
    exact h
  have hsc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V (j.comp B.L.Φ) (J.comp G.ψ) := by
    intro sB
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (hmemI sB)
    change V.v (WittVector.constantCoeff (J (G.ψ sB) - j (B.L.Φ sB))) < 1
    rw [← hd, map_mul]
    have e : WittVector.constantCoeff (WittVector.teichmuller p c) = c :=
      WittVector.teichmuller_coeff_zero (p := p) _
    rw [e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one _)) hlt
  have hmt : ∀ i, (J.comp G.ψ) (CB.coord i) = (j.comp B.L.Φ) (CB.coord i) + (j.comp B.L.Φ) (CB.logCoordOrOne i) *
      (j.comp B.L.Φ) (∏ l, CB.coord l ^ (N * CB.α l)) * WittVector.teichmuller p (β i) := fun i => by
    simp only [RingHom.comp_apply]
    rw [G.hψ i, map_add, map_mul, map_mul, hJs, hJs, hJs, hbv]
  have hmv : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V CB N (j.comp B.L.Φ) β (J.comp G.ψ) := ⟨hsc, hmt⟩
  have hlift : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB (J.comp G.ψ) τB := by
    refine ⟨fun i hi => ?_, hB.2.1, hB.2.2⟩
    obtain ⟨w, hw, he⟩ := hB.1 i hi
    refine ⟨w * (1 + WittVector.teichmuller p c * ((W : WittVector p O) * WittVector.teichmuller p (β i))),
      hw.mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V _ hlt _), ?_⟩
    rw [hmt i, hW]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
    rw [if_pos hi, he]
    ring
  have hD := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V nB SB CB (J.comp G.ψ) τB hlift
  have hprops := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.moveLift_isPointLift_and_chartDist V CB N hN hB hmv hD
  exact ⟨hmv, hlift, hD, hprops.2⟩

end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.MoveLiftOfBaseMap
