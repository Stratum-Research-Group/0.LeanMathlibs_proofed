import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveBallInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.DominationNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SeminormPointCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SeparatedBallLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedBallNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

namespace BoundaryIdealNormUnderMoves

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

theorem eq_of_dominates_of_standingHypotheses {F₀ : InvertibleBoundaryVariety k K 0 p tt} {N l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace k K'}
    (hS : StandingHypotheses p F₀ X' V Vp N) :
    ∀ R ∈ V, ∀ R' ∈ V, ∀ O : Subalgebra k K', (∀ x : K', x ∈ O ∨ x⁻¹ ∈ O) → Dominates O R → Dominates O R' →
      R = R' := by
  obtain ⟨-, -, -, M, ⟨J, -, rfl⟩, hVM⟩ := hS
  have nV : ∀ R ∈ V, ∀ x : K', IsIntegral R x → x ∈ R := fun R hR x hx => by
    obtain ⟨A, hAc, hRA, -⟩ := hVM.2 R hR
    exact LiftSpecialization.mem_of_isIntegral_of_mem_spec hAc hRA hx
  intro R hR R' hR' O' hO d d'
  haveI : IsLocalRing O' := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    by_cases h0 : (a : K') = 0
    · right; rw [show a = 0 from Subtype.ext h0, sub_zero]; exact isUnit_one
    by_cases h1 : 1 - (a : K') = 0
    · left; rw [show a = 1 from Subtype.ext (sub_eq_zero.1 h1).symm]; exact isUnit_one
    rcases hO ((1 - (a : K')) / (a : K')) with h | h
    · left
      exact (LiftSpecialization.isUnitIn_iff_isUnit a).1 ⟨a.2, h0, by
        rw [show (a : K')⁻¹ = (1 - (a : K')) / (a : K') + 1 by field_simp; ring]; exact add_mem h (one_mem _)⟩
    · right
      exact (LiftSpecialization.isUnitIn_iff_isUnit (1 - a)).1 ⟨(1 - a).2, h1, by
        rw [show ((1 - a : O') : K')⁻¹ = ((1 - (a : K')) / (a : K'))⁻¹ + 1 by push_cast; field_simp; ring]; exact add_mem h (one_mem _)⟩
  exact SupportRestriction.eq_of_mem_normalizedBlowup_of_dominates X'.F.var (hVM.1 hR) (hVM.1 hR') (nV R hR) (nV R' hR') d d'

theorem untiltIdealNorm_eq_of_isCenter_of_seminorm_eq (hCy : UntiltFieldIsValued Vp) {V : PointSpace k K'}
    (sep : ∀ R ∈ V, ∀ R' ∈ V, ∀ O : Subalgebra k K', (∀ x : K', x ∈ O ∨ x⁻¹ ∈ O) → Dominates O R →
      Dominates O R' → R = R') {P Q : UntiltPoint Vp k K' tt} {R : Subalgebra k K'}
    (hRV : R ∈ V) (hPR : IsCenter P R) (hQR : IsCenter Q R) {J : IdealSheaf k K'} {g : K'} (hg : g ∈ R)
    (hJR : J R = spanIn R {g}) (he : Q.seminorm g = P.seminorm g) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J P := by
  have key : ∀ T : UntiltPoint Vp k K' tt, IsCenter T R → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J T = T.seminorm g := fun T hT => by
    have uT : ∀ R' ∈ V, IsCenter T R' → R' = R := fun R' hR' hc => by
      haveI := LiftSpecialization.isLocalRing_unitBall hCy T
      let L : LocalSubring K' := ⟨(LiftSpecialization.unitBall hCy T).toSubring⟩
      obtain ⟨B, hle, hloc⟩ := L.exists_le_valuationSubring
      let O' : Subalgebra k K' := { B.toSubring with algebraMap_mem' := fun r => hle ((LiftSpecialization.unitBall hCy T).algebraMap_mem r) }
      have hd : Dominates O' (LiftSpecialization.unitBall hCy T) := by
        refine ⟨fun x hx => hle hx, fun x hx => ⟨hle hx.1, fun hu => hx.2 ?_⟩⟩
        have hu' : IsUnit (Subring.inclusion hle ⟨x, hx.1⟩) :=
          IsUnit.of_mul_eq_one (⟨x⁻¹, hu.2.2⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hu.2.1))
        exact ⟨hx.1, hu.2.1, LiftSpecialization.inv_mem_of_isUnit (hloc.map_nonunit _ hu')⟩
      have d1 := LiftSpecialization.dominates_unitBall_of_isCenter hCy T hc
      have d2 := LiftSpecialization.dominates_unitBall_of_isCenter hCy T hT
      exact sep R' hR' R hRV O' (fun x => B.mem_or_inv_mem x) ⟨d1.1.trans hd.1, d1.2.trans hd.2⟩
        ⟨d2.1.trans hd.1, d2.2.trans hd.2⟩
    have ub : ∀ x ∈ {r | ∃ R ∈ V, IsCenter T R ∧ ∃ f ∈ J R, r = T.seminorm f}, x ≤ T.seminorm g := by
      rintro x ⟨R', hR', hc, f, hf, rfl⟩
      rw [uT R' hR' hc, hJR] at hf
      exact LiftSpecialization.seminorm_le_of_mem_spanIn hCy T hT.1 (fun f hf => (hT.2 f hf).1) (T := {g}) (by rintro _ rfl; exact hT.1 hg)
        (LiftSpecialization.seminorm_nonneg hCy T g) (by rintro _ rfl; exact le_rfl) f hf
    exact IsGreatest.csSup_eq ⟨⟨R, hRV, hT, g, by rw [hJR]; exact Submodule.subset_span rfl, rfl⟩, ub⟩
  rw [key P hPR, key Q hQR, he]

theorem spanIn_subset {R : Subalgebra k K'} {T : Set K'} (hT : T ⊆ R) : spanIn R T ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul c y _ hy =>
    change (c : K') * y ∈ R
    exact R.mul_mem c.2 hy

theorem idealSheaf_subset_of_mem {W : PointSpace k K'} (hW : IsNormalVariety W) {J : IdealSheaf k K'} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K'}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨⟨s, -, -, hs, hWe⟩, -⟩ := hW
  rw [hWe] at hR hJ
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A (hs A hA) (Set.subset_biUnion_of_mem hA)
  rw [hJS R hRA]
  have hAR : A ≤ R := by
    obtain ⟨q, -, rfl⟩ := hRA
    intro x hx; exact Algebra.subset_adjoin (Or.inl hx)
  exact spanIn_subset (hSA.trans hAR)

theorem pullback_boundaryIdeal_subset {j : ℕ} (F : EquivariantBoundaryVariety k K' j) (R : Subalgebra k K') : pullback F.X F.π R ⊆ R := by
  apply spanIn_subset
  rintro f ⟨R0, hR0, hd, hf⟩
  exact hd.1 (idealSheaf_subset_of_mem F.var F.idl hR0 hf)

theorem untiltIdealNorm_pullback_boundaryIdeal_eq_of_isMove {F₀ : InvertibleBoundaryVariety k K 0 p tt} {N l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace k K'}
    (hS : StandingHypotheses p F₀ X' V Vp N) {P Q : UntiltPoint Vp k K' tt} (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V) (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q true) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback X'.F.X X'.F.π) Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback X'.F.X X'.F.π) P := by
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨R, hRV, ⟨hPR, hQR, -⟩, hm⟩ := hS.2.2.1.2 P hP Q hM
  obtain ⟨-, g, hg⟩ := hS.1 R hRV
  have hgR : g ∈ R := pullback_boundaryIdeal_subset X'.F R (by rw [hg]; exact Submodule.subset_span rfl)
  refine untiltIdealNorm_eq_of_isCenter_of_seminorm_eq hCy (eq_of_dominates_of_standingHypotheses hS) hRV hPR hQR hgR hg ?_
  by_cases g0 : g = 0
  · rw [g0, LiftSpecialization.seminorm_zero hCy Q, LiftSpecialization.seminorm_zero hCy P]
  · exact hm g ⟨hgR, g0, fun f hf => ⟨pullback_boundaryIdeal_subset X'.F R hf, 1, by rw [pow_one, ← hg]; exact hf⟩⟩

end

end BoundaryIdealNormUnderMoves

theorem monomialNormConstantAlongMove (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : MonomialNormConstantAlongMove Λ p κ red s t φ := by
  intro hW K K' _ _ _ _ _ _ _ _ F₀ N l X' V hN O _ _ _ Vp hTC hAC hS P Q J hP hM hJ
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨R, hRV, ⟨hPR, hQR, -⟩, hm⟩ := hS.2.2.1.2 P hP Q hM
  obtain ⟨m, hmM, hJR⟩ := hJ R hRV
  exact BoundaryIdealNormUnderMoves.untiltIdealNorm_eq_of_isCenter_of_seminorm_eq hCy (BoundaryIdealNormUnderMoves.eq_of_dominates_of_standingHypotheses hS) hRV hPR hQR hmM.1 hJR (hm m hmM)

theorem ballEqOfMemBall_of_existsLiftNearOfMemBall (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hBR : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) : BallEqOfMemBall Λ p κ red s t φ := by
  intro hW K K' _ _ _ _ _ _ _ _ F₀ N l X' V hN O _ _ _ Vp hTC hAC hS P Q Q' r hP hr hPQ
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hsep : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace V := BoundaryIdealNormUnderMoves.eq_of_dominates_of_standingHypotheses hS
  obtain ⟨c, j, j', τ, τ', hChartLiftP, hLQ, hTiltUniformlyNear, hd⟩ := hPQ
  simp only [Bool.false_eq_true, if_false] at hd
  have hr1 : r ≤ 1 := hr.le
  have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j j' < 1 := lt_of_le_of_lt hd hr
  have hsym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j' j = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j j' :=
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric Vp c.n c.S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap c.n c.S) hAC c.C j j' j' τ τ' τ' hChartLiftP.2.1 hLQ.2.1 hLQ.2.1 hTiltUniformlyNear hTiltUniformlyNear hd1 hd1).1
  constructor
  · intro hPQ'
    obtain ⟨j'', τ'', hLQ', hSC', hd'⟩ := hBR K' K' p O Vp hAC hCy _ V hsep (AlgHom.id Λ K') c P Q' j τ r false
      hChartLiftP hr1 (fun _ => hr) hPQ'
    simp only [Bool.false_eq_true, if_false] at hd'
    have hd1' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j j'' < 1 := lt_of_le_of_lt hd' hr
    have hu := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric Vp c.n c.S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap c.n c.S) hAC c.C j j' j'' τ τ' τ'' hChartLiftP.2.1 hLQ.2.1 hLQ'.2.1 hTiltUniformlyNear hSC' hd1 hd1').2
    refine ⟨c, j', j'', τ', τ'', hLQ, hLQ', ClosedMoveSupremum.isNear_trans (ClosedMoveSupremum.isNear_symm_of_isLift hChartLiftP.2.1 hLQ.2.1 hTiltUniformlyNear) hSC', ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact hu.trans (max_le hd hd')
  · intro hQQ'
    obtain ⟨j'', τ'', hLQ', hSC', hd'⟩ := hBR K' K' p O Vp hAC hCy _ V hsep (AlgHom.id Λ K') c Q Q' j' τ' r false
      hLQ hr1 (fun _ => hr) hQQ'
    simp only [Bool.false_eq_true, if_false] at hd'
    have hd1s : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j' j < 1 := by rw [hsym]; exact hd1
    have hd1' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j' j'' < 1 := lt_of_le_of_lt hd' hr
    have hu := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric Vp c.n c.S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap c.n c.S) hAC c.C j' j j'' τ' τ τ'' hLQ.2.1 hChartLiftP.2.1 hLQ'.2.1
      (ClosedMoveSupremum.isNear_symm_of_isLift hChartLiftP.2.1 hLQ.2.1 hTiltUniformlyNear) hSC' hd1s hd1').2
    refine ⟨c, j, j'', τ, τ'', hChartLiftP, hLQ', ClosedMoveSupremum.isNear_trans hTiltUniformlyNear hSC', ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact hu.trans (max_le (by rw [hsym]; exact hd) hd')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
