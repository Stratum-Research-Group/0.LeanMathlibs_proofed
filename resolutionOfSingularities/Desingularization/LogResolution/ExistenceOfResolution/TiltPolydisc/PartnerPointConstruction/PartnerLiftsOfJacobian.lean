import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.DistancePreservation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.TeichmullerSpans
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogLiftAndSncTheorems
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NewtonLiftTilt
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.ChartLiftOfUntiltPoint
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RigidityCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.SameCenterOfCongruence
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.UntiltPointCenter
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.NewtonLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.PartnerLiftsOfJacobian
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
  [CommRing kb] [Field Kb] [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.partner_value_eq_one_off_prime (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S')
    (A' : Subalgebra Λ K) (σ' : S' →+* A') (hker : RingHom.ker σ' = Ideal.span {C'.equation p})
    (z : Ideal S') (hFFz : C'.equation p ∈ z) (R R' : Subalgebra Λ K) (hAR : A' ≤ R) (hRR' : R ≤ R')
    (hNonU : ∀ a : A', (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R ↔ ∃ s ∈ z, σ' s = a)
    (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm Λ K) (hOver : Q.LiesOver w) (hcent : w.IsCentredAt R')
    (j' : S' →+* WittVector p O) (hD' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C'.equation p)))
    (hsp' : Ideal.span {j' (C'.equation p)} = Ideal.span {Q.ξ})
    (hA'Q : A' ≤ Q.R)
    (hjη' : ∀ s : S', algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j' s)) =
        Q.η ⟨((σ' s : A') : K), hA'Q (σ' s).2⟩)
    (sQ : S' →+* O) (hcQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C' j' sQ) (m : S') (hm : m ∉ z) : V.v (sQ m) = 1 := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R ((σ' m : A') : K) := by
    by_contra hnu
    obtain ⟨s, hs, hse⟩ := (hNonU (σ' m)).1 ⟨hAR (σ' m).2, hnu⟩
    have hk : m - s ∈ RingHom.ker σ' := by rw [RingHom.mem_ker, map_sub, hse, sub_self]
    rw [hker] at hk
    have hp : Ideal.span {C'.equation p} ≤ z := Ideal.span_le.2 (Set.singleton_subset_iff.2 hFFz)
    exact hm (by simpa using z.add_mem (hp hk) hs)
  have hU' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' ((σ' m : A') : K) := ⟨hRR' hU.1, hU.2.1, hRR' hU.2.2⟩
  have hw1 : w.v ((σ' m : A') : K) = 1 :=
    le_antisymm (hcent.2 _ hU'.1).1 (not_lt.1 fun h => ((hcent.2 _ hU'.1).2.1 h) hU')
  have hQ1 : Q.seminorm ((σ' m : A') : K) = 1 := by rw [← hOver.2]; exact hw1
  have hun : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' m) = 1 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_congr V hsp', ← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk V Q.ξ hN Q.dist,
      ← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_algebraMap V Q.ξ hN Q.dist, hjη']
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm, dif_pos (hA'Q (σ' m).2)] at hQ1
    exact_mod_cast hQ1
  have hnl : ¬ V.v (sQ m) < 1 := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltNorm_lt_one_iff_of_corresponds V hD' hcQ m, hun]; exact lt_irrefl _
  exact le_antisymm (V.le_one _) (not_lt.1 hnl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.exists_partner_lifts_of_jacobian (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hRig : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LiftsModDistinguishedUnique V Λ) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (hιs : Function.Surjective D.ι) {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (hΦeq : L.Φ = Lb.Φ)
    (A' : Subalgebra Λ K) (σ' : S' →+* A') (hker : RingHom.ker σ' = Ideal.span {C'.equation p})
    (hι : ∀ (s : D.S) (x : D.R), D.ι x = Ideal.Quotient.mk _ s → ((σ' (L.Φ s) : A') : K) = (x : K))
    (z : Ideal S') (hFFz : C'.equation p ∈ z) (R R' : Subalgebra Λ K) (hAR : A' ≤ R) (hRR' : R ≤ R')
    (hNonU : ∀ a : A', (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R ↔ ∃ s ∈ z, σ' s = a)
    (Del : S') (μ : Fin D.n → ℕ)
    (hJac : ∀ (j' : S' →+* WittVector p O) (τ' : Fin D.n → O)
      (J' : S' →+* MvPowerSeries (Fin D.n) (WittVector p O))
      (E : Fin D.n → MvPowerSeries (Fin D.n) (WittVector p O)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
      (∀ i, J' (Lb.Φ (D.C.coord i)) = algebraMap (WittVector p O) _ (j' (Lb.Φ (D.C.coord i))) +
        algebraMap (WittVector p O) _ (j' (Lb.Φ (D.C.logCoordOrOne i))) * E i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j' Del)
    (hDelμ : ∃ a b : S', a ∉ z ∧ b ∉ z ∧ Del * a - (∏ l, C'.coord l ^ μ l) * b ∈ Ideal.span {(p : S')})
    (hnorms : ∀ (j' : S' →+* WittVector p O) (τ' : Fin D.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') j' τ' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)) (j' (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').coord l ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').α l)) <
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)) (j' (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').coord l ^ μ l)) ^ 2)
    (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (hCU : D.Corresponds V Q τQ) (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm Λ K) (hOver : Q.LiesOver w)
    (hcent : w.IsCentredAt R') :
    ∃ (j' : S' →+* WittVector p O) (τ₀' : Fin D.n → O) (sQ σQ : S' →+* O) (τ : D.S →+* O),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ₀' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C'.equation p)) ∧ D.IsChartLiftOf V Q (j'.comp L.Φ) ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C' j' sQ ∧
        D.IsChartTiltOf V τQ τ ∧ σQ.comp Lb.Φ = τ ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V sQ σQ ∧
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') sQ σQ : ℝ) * V.v (sQ Del) ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' sQ) ∧
        (∀ m, m ∉ z → V.v (σQ m) = 1) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') σQ := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hA'R' : A' ≤ R' := hAR.trans hRR'
  have hA'Q : A' ≤ Q.R := fun x hx => hOver.1 ▸ hcent.1 (hA'R' hx)
  have hv1 : ∀ a : A', Q.seminorm (a : K) ≤ 1 := fun a => by rw [← hOver.2]; exact (hcent.2 _ (hA'R' a.2)).1
  obtain ⟨j, τ, hjQ, hτQ, hcorr⟩ := hCU
  obtain ⟨j', τ₀', hL', hD', hsp', hjη', hjΦ, hcong⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.exists_chart_lift_of_untilt_point V hAC hRig D hιs C' L A' σ' hker hι Q hA'Q hv1 j hjQ
  have hsh := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hAC (j' (C'.equation p)) hD'
  choose σ hσ using fun i => hsh (j' (C'.coord i))
  obtain ⟨sQ, -, hcQ, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondenceExists_of_untiltNormIsValuation V D.n S' hN (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V D.n S') hAC C' j' τ₀' σ hL' hD' hσ
  have hcQΦ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V D.C (j'.comp L.Φ) (sQ.comp L.Φ) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePullsBackAlongLogLift V D.n D.n D.S S' hAC D.C C' L j' τ₀' sQ hL' hD' hcQ
  have hjΦ0 := hjΦ
  obtain ⟨-, -, ⟨τa, hLa⟩, hDa, -, -⟩ := hjΦ
  obtain ⟨-, -, ⟨τb, hLb⟩, hDb, hspb, -⟩ := hjQ
  have hcgj : ∀ s, j s - (j'.comp L.Φ) s ∈ Ideal.span {j (D.C.equation p)} := by rw [hspb]; exact hcong
  have hsc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V (j'.comp L.Φ) j := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.hasSameCenter_of_sub_mem_span V hDb hcgj
  have hdv0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V D.C (j'.comp L.Φ) j = 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.chartDist_eq_zero_of_sub_mem_span V hDb hcgj
  obtain ⟨hiff, hmax⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.correspondencePreservesDist V D.S hAC D.C (j'.comp L.Φ) j τa τb (sQ.comp L.Φ) τ hLa hLb hDa hDb hcQΦ hcorr
  obtain ⟨hscB, -⟩ := hiff.1 ⟨hsc, by rw [hdv0]; exact zero_lt_one⟩
  have hdB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V D.C (sQ.comp L.Φ) τ ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C (sQ.comp L.Φ)) := by
    have := hmax hsc (by rw [hdv0]; exact zero_lt_one)
    rw [hdv0, max_eq_right zero_le] at this
    exact le_of_max_le_left this.symm.le
  have hxal := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.v_tiltUniformizer_comp V L sQ
  have hone := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.partner_value_eq_one_off_prime V D C' A' σ' hker z hFFz R R' hAR hRR' hNonU Q w hOver hcent j' hD' hsp' hA'Q hjη' sQ hcQ
  have hsQp : sQ (p : S') = 0 := by rw [map_natCast]; exact CharP.cast_eq_zero O p
  obtain ⟨a, b, ha, hb, hab⟩ := hDelμ
  have hDelv : V.v (sQ Del) = V.v (sQ (∏ l, C'.coord l ^ μ l)) := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hab
    have h1 := congrArg sQ hc
    rw [map_mul, hsQp, mul_zero, map_sub, map_mul, map_mul] at h1
    have e := sub_eq_zero.1 h1.symm
    have h2 := congrArg V.v e
    rw [map_mul, map_mul, hone a ha, hone b hb, mul_one, mul_one] at h2
    exact h2
  have htiltQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') sQ := hcQ.1
  obtain ⟨jT, hT, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) D.n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') sQ
  obtain ⟨hLT, hDT⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V D.n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') sQ jT htiltQ hT
  have hteq : ∀ l, jT ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').coord l) - WittVector.teichmuller p (sQ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').coord l)) ∈
      Ideal.span {jT ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)} := fun l => by
    rw [hT.2 l, sub_self]; exact Ideal.zero_mem _
  have hmono := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_apply_prod_pow_coord V hDT hteq
  have hlt := hnorms jT _ hLT hDT
  rw [hmono, hmono] at hlt
  have hxalQ : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' sQ) < V.v (sQ Del) ^ 2 := by
    rw [hDelv]
    have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' sQ = sQ (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').coord l ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').α l) := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer; rw [map_prod]; simp only [map_pow]; rfl
    rw [e1]; exact hlt
  have hτQ0 := hτQ
  obtain ⟨-, -, hτt, -⟩ := hτQ
  have hscB' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V (sQ.comp Lb.Φ) τ := by rw [← hΦeq]; exact hscB
  have hdBle : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (sQ.comp Lb.Φ) τ ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' sQ) := by
    rw [← hΦeq]; exact hdB.trans hxal.le
  have hdist : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (sQ.comp Lb.Φ) τ : ℝ) < (V.v (sQ Del) : ℝ) ^ 2 := by
    have := hdBle.trans_lt hxalQ
    exact_mod_cast this
  obtain ⟨σQ, hσt, hσΦ, hscσ, hdσ⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsNewtonLiftTilt V D.n D.S S' hAC D.C C' Lb Del hJac sQ htiltQ τ hτt hscB' hdist
  refine ⟨j', τ₀', sQ, σQ, τ, hL', hD', hjΦ0, hcQ, hτQ0, hσΦ, hscσ, ?_, fun m hm => ?_, hσt⟩
  · calc _ ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (sQ.comp Lb.Φ) τ : ℝ) := hdσ
      _ ≤ _ := by exact_mod_cast hdBle
  · have e : σQ m = sQ m + (σQ m - sQ m) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hone m hm]; exact hscσ m), hone m hm]

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.PartnerLiftsOfJacobian
