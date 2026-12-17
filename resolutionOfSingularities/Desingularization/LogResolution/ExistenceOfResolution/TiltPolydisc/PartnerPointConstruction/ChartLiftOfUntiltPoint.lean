import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.DistancePreservation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartLiftOfUntiltPoint
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.UntiltNormMatchingUpward
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RigidityCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrecompleteLifting
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctorialitySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.ChartLiftOfUntiltPoint
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
  [CommRing kb] [Field Kb] [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.exists_ringHom_to_untilt_ring (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (A' : Subalgebra Λ K) (hA'Q : A' ≤ Q.R) (hv1 : ∀ a : A', Q.seminorm (a : K) ≤ 1) :
    ∃ η' : A' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ, ∀ a : A',
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (η' a) = Q.η ⟨(a : K), hA'Q a.2⟩ := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  let f₀ : A' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ := Q.η.toRingHom.comp (Subalgebra.inclusion hA'Q).toRingHom
  have hf₀ : ∀ a : A', f₀ a = Q.η ⟨(a : K), hA'Q a.2⟩ := fun a => rfl
  have hinj : Function.Injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ)) := IsFractionRing.injective _ _
  have hrange : ∀ a, f₀ a ∈ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ)).range := by
    intro a
    have h1 := hv1 a
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm, dif_pos (hA'Q a.2)] at h1
    obtain ⟨y, hy⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_le_one_iff V Q.ξ hN Q.dist (f₀ a)).1 (by rw [hf₀]; exact_mod_cast h1)
    exact ⟨y, hy⟩
  obtain ⟨η', hη'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrecompleteLifting.exists_ringHom_comp_eq_of_forall_mem_range _ hinj f₀ hrange
  exact ⟨η', fun a => by rw [hη', hf₀]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.untiltRingNorm_of_isUnit {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {u : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ} (hu : IsUnit u) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ u = 1 := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ u * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ w = 1 := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mul V ξ hN hξ, hw, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_one V ξ hN hξ]
  have hu1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_le_one V ξ hN hξ u
  have hw1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_le_one V ξ hN hξ w
  refine le_antisymm hu1 ?_
  by_contra hlt
  have : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ u * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ w < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right zero_le' hw1) (not_le.1 hlt)
  rw [h1] at this; exact lt_irrefl _ this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.exists_chart_lift_of_untilt_point (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hRig : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LiftsModDistinguishedUnique V Λ) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (hιs : Function.Surjective D.ι) {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (A' : Subalgebra Λ K) (σ' : S' →+* A') (hker : RingHom.ker σ' = Ideal.span {C'.equation p})
    (hι : ∀ (s : D.S) (x : D.R), D.ι x = Ideal.Quotient.mk _ s → ((σ' (L.Φ s) : A') : K) = (x : K))
    (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (hA'Q : A' ≤ Q.R) (hv1 : ∀ a : A', Q.seminorm (a : K) ≤ 1)
    (j : D.S →+* WittVector p O) (hj : D.IsChartLiftOf V Q j) :
    ∃ (j' : S' →+* WittVector p O) (τ₀' : Fin D.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ₀' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C'.equation p)) ∧
      Ideal.span {j' (C'.equation p)} = Ideal.span {Q.ξ} ∧
      (∀ s : S', algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j' s)) =
        Q.η ⟨((σ' s : A') : K), hA'Q (σ' s).2⟩) ∧
      D.IsChartLiftOf V Q (j'.comp L.Φ) ∧ (∀ s, j s - j' (L.Φ s) ∈ Ideal.span {Q.ξ}) := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hξ := Q.dist
  haveI : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.isDomain V Q.ξ hN hξ
  obtain ⟨η', hη'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.exists_ringHom_to_untilt_ring V Q A' hA'Q hv1
  have hinj : Function.Injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ)) := IsFractionRing.injective _ _
  obtain ⟨hjR, hjΛ, ⟨τ₀, hL⟩, hjD, hjsp, hjη⟩ := hj
  let η2 : S' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ := η'.comp σ'
  have hΦx : ∀ (s : D.S) (x : D.R), D.ι x = Ideal.Quotient.mk _ s →
      η2 (L.Φ s) = Ideal.Quotient.mk _ (j s) := by
    intro s x hx
    apply hinj
    show algebraMap _ _ (η' (σ' (L.Φ s))) = _
    rw [hη', ← hjη x s hx.symm]
    congr 1
    exact Subtype.ext (hι s x hx)
  have hΦ : ∀ s : D.S, η2 (L.Φ s) = Ideal.Quotient.mk _ (j s) := by
    intro s
    obtain ⟨x, hx⟩ := hιs (Ideal.Quotient.mk _ s)
    exact hΦx s x hx
  set s0 : D.S := ∏ i, D.C.coord i ^ D.C.α i with hs0
  have hπ2 : η2 (∏ l, C'.coord l ^ C'.α l) * η2 L.wπ = Ideal.Quotient.mk _ (j s0) := by
    rw [← map_mul, ← L.hπ, hΦ]
  have hnj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V Q.ξ (Ideal.Quotient.mk _ (j s0)) = V.v (∏ i, τ₀ i ^ D.C.α i) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk V Q.ξ hN hξ]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_monomial_of_isLift V hL hξ
  have hwπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V Q.ξ (η2 L.wπ) = 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.untiltRingNorm_of_isUnit V hξ (L.wπ_unit.map η2)
  have hnα : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V Q.ξ (η2 (∏ l, C'.coord l ^ C'.α l)) = V.v (∏ i, τ₀ i ^ D.C.α i) := by
    rw [← hnj, ← hπ2, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mul V Q.ξ hN hξ, hwπ, mul_one]
  have hpos : 0 < V.v (∏ i, τ₀ i ^ D.C.α i) := pos_iff_ne_zero.2 (fun h => hL.2.1 (V.eq_zero _ h))
  have hFF : η2 (C'.equation p) = 0 := by
    have : σ' (C'.equation p) = 0 := by
      rw [← RingHom.mem_ker, hker]; exact Ideal.mem_span_singleton_self _
    show η' (σ' (C'.equation p)) = 0
    rw [this, map_zero]
  have hxs : ∀ i ∈ C'.xs, η2 (C'.coord i) ≠ 0 := by
    intro i hi h0
    have : η2 (∏ l, C'.coord l ^ C'.α l) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [map_pow, h0, zero_pow (by have := C'.α_pos i hi; omega)])
    rw [this, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_eq_zero_iff V Q.ξ hN hξ 0).2 rfl] at hnα
    exact (ne_of_lt hpos) hnα
  obtain ⟨j', τ₀', hL', hjη', hsp'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsLiftOfUntiltPoint V D.n S' hAC C' Q.ξ η2 hξ hFF hxs
    (by rw [hnα]; exact hL.2.2)
  have hD' := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V D.n S' C' j' τ₀' hL'
  have hcong : ∀ s, j s - j' (L.Φ s) ∈ Ideal.span {Q.ξ} := by
    intro s
    rw [← Ideal.Quotient.eq, hjη', hΦ]
  have e3 : (j'.comp L.Φ) (D.C.equation p) = j' L.v * j' (C'.equation p) := by
    simp [RingHom.comp_apply, L.map_relation, map_mul]
  refine ⟨j', τ₀', hL', hD', hsp', fun s => by rw [hjη']; exact hη' (σ' s), ⟨hjR, ?_, ?_, ?_, ?_, ?_⟩, hcong⟩
  · have hr := hRig Q.ξ hξ ((j'.comp L.Φ).comp D.algΛ) (algebraMap Λ (WittVector p O)) (fun a => by
      have h1 := hcong (D.algΛ a)
      rw [hjΛ a] at h1
      have h2 := (Ideal.neg_mem_iff _).2 h1
      rw [neg_sub] at h2
      exact h2)
    intro a
    exact RingHom.congr_fun hr a
  · obtain ⟨τ, hτ, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.exists_isPointLift_comp_toRingHom V D.C C' L j' τ₀' hL'
    exact ⟨τ, hτ⟩
  · rw [e3]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.isDistinguished_isUnit_mul V (L.v_unit.map j') hD'
  · rw [e3, Ideal.span_singleton_mul_left_unit (L.v_unit.map j'), hsp']
  · intro x s hs
    rw [hjη x s hs]
    congr 1
    rw [Ideal.Quotient.eq]
    exact hcong s

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.ChartLiftOfUntiltPoint
