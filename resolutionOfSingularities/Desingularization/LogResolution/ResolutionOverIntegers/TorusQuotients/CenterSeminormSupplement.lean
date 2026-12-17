import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.ClosedUnitBallRing
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.EquivarianceOfStableIdeals
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.UntiltNormOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryNormBoundSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CenterSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTubeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CenterSeminormSupplement
open scoped BigOperators
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.dominates_comapBase {R' R0 : Subalgebra k K'} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' R0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) R') (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) R0) := by
  refine ⟨fun _ hx => h.1 hx, ?_⟩
  rintro f ⟨hf, hnu⟩
  have h0 : algebraMap K K' f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R0 := ⟨hf, fun hu => hnu (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.isUnitIn_comapBase_iff.2 hu)⟩
  obtain ⟨h1, h2⟩ := h.2 h0
  exact ⟨h1, fun hu => h2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.isUnitIn_comapBase_iff.1 hu)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.seminorm_eq_one_of_isUnitIn {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {R : Subalgebra k K'} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R) {x : K'} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x) :
    P.seminorm x = 1 :=
  le_antisymm (hc.2 x hx.1).1 (not_lt.1 fun h => (hc.2 x hx.1).2.1 h hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.seminorm_eq_of_sameValueAt (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) {P Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} (hsp : Ideal.span {P.ξ} = Ideal.span {Q.ξ}) {x : K'}
    (hP : x ∈ P.R) (hQ : x ∈ Q.R) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SameValueAt P Q x hP hQ) : Q.seminorm x = P.seminorm x := by
  obtain ⟨a, b, hb1, hb2, e1, e2⟩ := h
  obtain ⟨hP1, -, hPm, -, hP0, hP6, -⟩ := hCy P.ξ P.dist
  obtain ⟨hQ1, -, hQm, -, hQ0, hQ6, -⟩ := hCy Q.ξ Q.dist
  have f1 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ) e1
  have f2 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V Q.ξ) e2
  rw [hPm, hP6, hP6, hP1, hP1] at f1
  rw [hQm, hQ6, hQ6, hQ1, hQ1] at f2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_congr_of_span_eq V hsp.symm b, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_congr_of_span_eq V hsp.symm a] at f2
  have hbne : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V P.ξ b ≠ 0 := by
    intro h0
    rw [← hP1, ← hP6] at h0
    exact hb1 ((IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)) (by rw [(hP0 _).1 h0, map_zero]))
  have : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V Q.ξ (Q.η ⟨x, hQ⟩) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (P.η ⟨x, hP⟩) := by
    have := f2.trans f1.symm
    exact mul_left_cancel₀ hbne this
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos hQ, dif_pos hP, this]

end
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.exists_boundaryIdeal_eq_spanIn_of_isCenterOf (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hNP : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExistsPosNormOfCenter k) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExistsSeminormPointUnder k) (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V)
    {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (hprin : ∀ R ∈ F₀.X, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsPrincipalAt F₀.π R)
    {J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K'} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {R : Subalgebra k K'} (hP : P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube X'.F X'.F.X) (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup X'.F.X J)
    (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R) :
    ∃ R1 ∈ F₀.X, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) R) R1 ∧ ∃ g : K, F₀.π R1 = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R1 {g} ∧ g ∈ R1 ∧
      algebraMap K K' g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π R ∧ 0 < P.seminorm (algebraMap K K' g) := by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := hR
  obtain ⟨-, R1, hR1, hd1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hB K K' F₀ l X' R0 hR0
  have hdR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) R) R1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.dominates_trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.dominates_comapBase hdom) hd1
  obtain ⟨g, hg⟩ := hprin R1 hR1
  have hgR1 : g ∈ F₀.π R1 := by rw [hg]; exact Submodule.subset_span rfl
  have hgin : g ∈ R1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.apply_subset_of_isCoherentIdeal F₀.var F₀.idl hR1 hgR1
  refine ⟨R1, hR1, hdR, g, hg, hgin, ?_, ?_⟩
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
    apply Submodule.subset_span
    refine ⟨R0, hR0, hdom, ?_⟩
    rw [X'.piEq R0 hR0]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullToExtension _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
    apply Submodule.subset_span
    exact ⟨g, ⟨R1, hR1, hd1, hgR1⟩, rfl⟩
  · obtain ⟨w', hw'⟩ := hT K' p O V hCy P
    have ht : w' ∈ X'.F.tube X'.F.X := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.mem_boundaryTube_of_mem_untiltTube hw' hP).1
    obtain ⟨-, w, hres, hwt, -⟩ := (X'.tube w').1 ht
    have hwv : ∀ f : K, w.v f = P.seminorm (algebraMap K K' f) := fun f => by rw [hres.2 f, hw'.2]
    have hcen : w.IsCentredAt R1 := by
      refine ⟨fun x hx => ?_, fun f hf => ?_⟩
      · rw [hres.1, hw'.1]
        show (IsScalarTower.toAlgHom k K K') x ∈ P.R
        exact hc.1 (hdR.1 hx)
      · have hfR : algebraMap K K' f ∈ R := hdR.1 hf
        rw [hwv]
        refine ⟨(hc.2 _ hfR).1, ⟨fun hlt hu => ?_, fun hnu => ?_⟩⟩
        · have hu' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) R) f := ⟨hdR.1 hu.1, hu.2.1, hdR.1 hu.2.2⟩
          exact (hc.2 _ hfR).2.1 hlt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.isUnitIn_comapBase_iff.1 hu')
        · have h2 := (hdR.2 ⟨hf, hnu⟩).2
          exact (hc.2 _ hfR).2.2 (fun hu => h2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.isUnitIn_comapBase_iff.2 hu))
    obtain ⟨f, hf, hfpos⟩ := hNP K 0 F₀ F₀.π (hM.self F₀).2 w hwt R1 hR1 hcen
    rw [hg] at hf
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn at hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 hf)
    rw [Subalgebra.smul_def, smul_eq_mul, w.mul _ (hcen.1 a.2) _ (hcen.1 hgin)] at hfpos
    rw [← hwv]
    rcases (w.nonneg g).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hfpos; exact absurd hfpos (lt_irrefl 0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.le_ballRing_of_mem_spec {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U} {P Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'}
    {R : Subalgebra k K'} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R) {R1 : Subalgebra k K} (hR1c : R1 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A)
    (hdR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) R) R1)
    {j j' : c.S →+* WittVector p O} {τ τ' : Fin c.n → O}
    (hl : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) (hl' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (IsScalarTower.toAlgHom k K K') Q j' τ')
    (hsc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j') {RQ : Subalgebra k K'} (hQc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf Q RQ) : R1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.closedUnitBallRing Q hQc := by
  have hCy := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨pr, hpr, rfl⟩ := hR1c
  have hA : ∀ a ∈ c.A, a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.closedUnitBallRing (K := K) Q hQc := fun a ha => hl'.1 a ha
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt
  refine Algebra.adjoin_le (Set.union_subset (fun a ha => hA a ha) ?_)
  rintro x ⟨b, hb, rfl⟩
  have hbU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A pr) (b : K) := by
    refine ⟨Algebra.subset_adjoin (Or.inl b.2), fun h0 => hb ?_, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩
    rw [show b = 0 from Subtype.ext h0]; exact pr.zero_mem
  have hbR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (algebraMap K K' b) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.isUnitIn_comapBase_iff.1 ⟨hdR.1 hbU.1, hbU.2.1, hdR.1 hbU.2.2⟩
  have hPb : P.seminorm (algebraMap K K' b) = 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.seminorm_eq_one_of_isUnitIn hc hbR
  obtain ⟨s, hs⟩ := c.surj b
  have eP := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.seminorm_eq_untiltNorm_lift hCy hl s
  have eQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.seminorm_eq_untiltNorm_lift hCy hl' s
  rw [hs] at eP eQ
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V P.ξ (j s) = 1 := by
    have : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V P.ξ (j s) : NNReal) : ℝ) = 1 := by rw [← eP]; exact hPb
    exact_mod_cast this
  have h2 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials.untiltNorm_eq_one_iff hN P.dist (j s)).1 h1
  have h3 : V.v ((j' s).coeff 0) = 1 := by
    have hd := hsc s
    rw [map_sub] at hd
    simp only [WittVector.constantCoeff_apply] at hd
    have e : (j' s).coeff 0 = (j s).coeff 0 + ((j' s).coeff 0 - (j s).coeff 0) := by ring
    rw [e, V.v.map_add_eq_of_lt_left (by rw [h2]; exact hd), h2]
  have h4 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials.untiltNorm_eq_one_iff hN Q.dist (j' s)).2 h3
  have hQb : Q.seminorm (algebraMap K K' b) = 1 := by
    have e2 : Q.seminorm (algebraMap K K' b) = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V Q.ξ (j' s) : NNReal) : ℝ) := eQ
    rw [e2, h4]; rfl
  have hbB : (b : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.closedUnitBallRing (K := K) Q hQc := hA b b.2
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.isUnitIn_of_seminorm_eq_one hQc hbB hQb).2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.seminorm_algebraMap_eq_one_of_mul_eq_one {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {RX : Subalgebra k K'} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf X RX) {R1 : Subalgebra k K}
    (hle : R1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.closedUnitBallRing X hX) {u u' : K} (hu : u ∈ R1) (hu' : u' ∈ R1) (h : u * u' = 1) :
    X.seminorm (algebraMap K K' u) = 1 := by
  have hCy := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V
  obtain ⟨a1, a2⟩ := hle hu
  obtain ⟨b1, b2⟩ := hle hu'
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_mul hCy X a1 b1
  rw [← map_mul, h, map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_one hCy] at hm
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_nonneg X (algebraMap K K' u); have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_nonneg X (algebraMap K K' u')
  nlinarith
end

section
variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.of_existsPosNormOfCenter_of_modelProperties (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVr : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hNP : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExistsPosNormOfCenter k) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExistsSeminormPointUnder k) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ExistsBoundaryElementConstOnOpenMoves k := by
  intro hloc K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V _ hAC hCy F₀ N? l X' hp hbase J P R hJ hP hR hc hst
  have hprin : ∀ R ∈ F₀.X, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsPrincipalAt F₀.π R := by
    cases N? with
    | none => exact hbase
    | some N => exact fun R hR => (hbase.2 R hR).2
  obtain ⟨R1, hR1, hdR, g, hg, hgin, hmem, hpos⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.exists_boundaryIdeal_eq_spanIn_of_isCenterOf hB hNP hM hT hCy X' hprin hP hR hc
  refine ⟨algebraMap K K' g, hmem, hpos, fun Q hQ => ?_⟩
  have hgP : algebraMap K K' g ∈ P.R := hc.1 (hdR.1 hgin)
  obtain ⟨-, hQt, hmv, -⟩ := hQ
  cases N? with
  | none =>
    obtain ⟨hsp, hK⟩ := hmv
    have hgQ := (hK g).1.1 hgP
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.seminorm_eq_of_sameValueAt hCy hsp hgP hgQ ((hK g).2 hgP hgQ)
  | some N =>
    obtain ⟨c, j, j', τ, τ', hl, hl', hsc, hd⟩ := hmv
    simp only [↓reduceIte] at hd
    have hd1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c.C j j' : ℝ) < 1 := by
      have hr : Real.toNNReal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π P ^ N) ≤ 1 := by
        rw [Real.toNNReal_le_one]
        exact pow_le_one₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.untiltIdealNorm_nonneg _ _ _) hP.2.2.2.le
      exact_mod_cast hd.trans_le hr
    have hR1c : R1 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.mem_spec_of_isCenterOf_of_dominates hB hVr F₀.var c.sub (fun a ha => hl.1 a ha) hc hR1 hdR
    have hπ := c.pi R1 hR1c
    have hg1 : g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R1 {((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K)} := by
      rw [← hπ, hg]; exact Submodule.subset_span rfl
    have hx1 : ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R1 {g} := by
      rw [← hg, hπ]; exact Submodule.subset_span rfl
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 hg1)
    obtain ⟨u', hu'⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 hx1)
    rw [Subalgebra.smul_def, smul_eq_mul] at hu hu'
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [map_zero] at hpos
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm at hpos
      have h0 : (⟨(0 : K'), P.R.zero_mem⟩ : P.R) = 0 := rfl
      rw [dif_pos P.R.zero_mem, h0, map_zero, ((hCy P.ξ P.dist).2.2.2.2.1 0).2 rfl] at hpos
      exact lt_irrefl _ hpos
    have huu : (u : K) * u' = 1 := by
      refine mul_right_cancel₀ hg0 ?_
      calc (u : K) * u' * g = u * (u' * g) := mul_assoc _ _ _
        _ = g := by rw [hu', hu]
        _ = 1 * g := (one_mul g).symm
    obtain ⟨RQ, -, hQc⟩ := hQt.2.2.1
    have hsc0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j := fun s => by
      rw [sub_self, map_zero, map_zero]; exact zero_lt_one
    have hleQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.le_ballRing_of_mem_spec hc hR1c hdR hl hl' hsc hQc
    have hleP := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.le_ballRing_of_mem_spec hc hR1c hdR hl hl hsc0 hc
    have hQu := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.seminorm_algebraMap_eq_one_of_mul_eq_one hQc hleQ u.2 u'.2 huu
    have hPu := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.seminorm_algebraMap_eq_one_of_mul_eq_one hc hleP u.2 u'.2 huu
    have hmc := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.monomialNormConstOnOpenBall k K K' p O V hCy F₀.π F₀.X c P Q j j' τ τ' hl hl' hsc hd1
    have hxQ : algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) ∈ Q.R := (hl'.1 _ (c.σ _).2).1
    have hxP : algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) ∈ P.R := (hl.1 _ (c.σ _).2).1
    rw [← hu, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_mul hCy Q (hleQ u.2).1 hxQ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_mul hCy P (hleP u.2).1 hxP, hQu, hPu, hmc]
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CenterSeminormSupplement
