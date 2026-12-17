import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedUnitBallSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltTubeLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CenterSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.AdmissiblePullToExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.seminorm_eq_one_of_isUnitIn {P : UntiltPoint V k K' t} {R : Subalgebra k K'} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) {x : K'} (hx : IsUnitIn R x) :
    P.seminorm x = 1 :=
  le_antisymm (hc.2 x hx.1).1 (not_lt.1 fun h => (hc.2 x hx.1).2.1 h hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.seminorm_eq_of_sameValueAt (hCy : UntiltFieldIsValued V) {P Q : UntiltPoint V k K' t} (hsp : Ideal.span {P.ξ} = Ideal.span {Q.ξ}) {x : K'}
    (hP : x ∈ P.R) (hQ : x ∈ Q.R) (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameValueAt P Q x hP hQ) : Q.seminorm x = P.seminorm x := by
  obtain ⟨a, b, hb1, hb2, e1, e2⟩ := h
  obtain ⟨hP1, -, hPm, -, hP0, hP6, -⟩ := hCy P.ξ P.dist
  obtain ⟨hQ1, -, hQm, -, hQ0, hQ6, -⟩ := hCy Q.ξ Q.dist
  have f1 := congrArg (untiltFieldNorm V P.ξ) e1
  have f2 := congrArg (untiltFieldNorm V Q.ξ) e2
  rw [hPm, hP6, hP6, hP1, hP1] at f1
  rw [hQm, hQ6, hQ6, hQ1, hQ1] at f2
  rw [UntiltChartLift.untiltNorm_congr_of_span_eq V hsp.symm b, UntiltChartLift.untiltNorm_congr_of_span_eq V hsp.symm a] at f2
  have hbne : untiltNorm V P.ξ b ≠ 0 := by
    intro h0
    rw [← hP1, ← hP6] at h0
    exact hb1 ((IsFractionRing.injective (UntiltRing V P.ξ) (UntiltField V P.ξ)) (by rw [(hP0 _).1 h0, map_zero]))
  have : untiltFieldNorm V Q.ξ (Q.η ⟨x, hQ⟩) = untiltFieldNorm V P.ξ (P.η ⟨x, hP⟩) := by
    have := f2.trans f1.symm
    exact mul_left_cancel₀ hbne this
  unfold UntiltPoint.seminorm
  rw [dif_pos hQ, dif_pos hP, this]

end
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.exists_dominated_generator_seminorm_pos [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hNP : ExistsPosNormOfCenter k) (hM : ModelProperties k) (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hCy : UntiltFieldIsValued V)
    {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') (hprin : ∀ R ∈ F₀.X, IsPrincipalAt F₀.π R)
    {J : IdealSheaf k K'} {P : UntiltPoint V k K' t} {R : Subalgebra k K'} (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F X'.F.X) (hR : R ∈ normalizedBlowup X'.F.X J)
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) :
    ∃ R1 ∈ F₀.X, Dominates (comapBase (K := K) R) R1 ∧ ∃ g : K, F₀.π R1 = spanIn R1 {g} ∧ g ∈ R1 ∧
      algebraMap K K' g ∈ pullback X'.F.X X'.F.π R ∧ 0 < P.seminorm (algebraMap K K' g) := by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := hR
  obtain ⟨-, R1, hR1, hd1⟩ := FrameOverBase.framePointsLieOverBase_of_chartAxioms k hB K K' F₀ l X' R0 hR0
  have hdR : Dominates (comapBase (K := K) R) R1 := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.dominates_comapBase hdom) hd1
  obtain ⟨g, hg⟩ := hprin R1 hR1
  have hgR1 : g ∈ F₀.π R1 := by rw [hg]; exact Submodule.subset_span rfl
  have hgin : g ∈ R1 := TubeSupremum.apply_subset_of_isCoherentIdeal F₀.var F₀.idl hR1 hgR1
  refine ⟨R1, hR1, hdR, g, hg, hgin, ?_, ?_⟩
  · unfold pullback spanIn
    apply Submodule.subset_span
    refine ⟨R0, hR0, hdom, ?_⟩
    rw [X'.piEq R0 hR0]
    unfold pullToExtension spanIn
    apply Submodule.subset_span
    exact ⟨g, ⟨R1, hR1, hd1, hgR1⟩, rfl⟩
  · obtain ⟨w', hw'⟩ := hT m t K' p O V hCy P
    have ht : w' ∈ X'.F.tube X'.F.X := (GaussPoint.mem_boundaryTube_of_mem_untiltTube hw' hP).1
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
        · have hu' : IsUnitIn (comapBase (K := K) R) f := ⟨hdR.1 hu.1, hu.2.1, hdR.1 hu.2.2⟩
          exact (hc.2 _ hfR).2.1 hlt (isUnitIn_comapBase_iff.1 hu')
        · have h2 := (hdR.2 ⟨hf, hnu⟩).2
          exact (hc.2 _ hfR).2.2 (fun hu => h2 (isUnitIn_comapBase_iff.2 hu))
    obtain ⟨f, hf, hfpos⟩ := hNP K 0 F₀ F₀.π (hM.self F₀).2 w hwt R1 hR1 hcen
    rw [hg] at hf
    unfold spanIn at hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 hf)
    rw [Subalgebra.smul_def, smul_eq_mul, w.mul _ (hcen.1 a.2) _ (hcen.1 hgin)] at hfpos
    rw [← hwv]
    rcases (w.nonneg g).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hfpos; exact absurd hfpos (lt_irrefl 0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.v_coeff_zero_sub_lt_one_of_isNear {n : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j j' : S →+* WittVector p O}
    (hy' : IsDistinguished V (j' (C.definingEquation p))) (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j') (s : S) :
    V.v ((j' s).coeff 0 - (j s).coeff 0) < 1 := by
  obtain ⟨ϖ, hϖ, hs⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_sub_mem_span_of_isNear h
  obtain ⟨a, w, ha, hw, he⟩ := hy'
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 (hs s)
  have e := congrArg (WittVector.constantCoeff (p := p) (R := O)) hxy
  rw [map_sub, map_add, map_mul, map_mul, he, map_add, map_mul, map_natCast] at e
  simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, CharP.cast_eq_zero, zero_mul,
    add_zero] at e
  rw [← e]
  refine lt_of_le_of_lt (V.v.map_add _ _) (max_lt ?_ ?_)
  · rw [V.v.map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (V.le_one _)) hϖ
  · rw [V.v.map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (V.le_one _)) ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.isNear_refl {n : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} (j : S →+* WittVector p O) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span 0 (by rw [map_zero]; exact zero_lt_one) fun s => by rw [sub_self]; exact Ideal.zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.le_closedUnitBallRing_of_isNear {π : IdealSheaf k K} {U : PointSpace k K} {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {P Q : UntiltPoint V k K' t}
    {R : Subalgebra k K'} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) {R1 : Subalgebra k K} (hR1c : R1 ∈ spec c.A)
    (hdR : Dominates (comapBase (K := K) R) R1)
    {j j' : c.S →+* WittVector p O} {τ τ' : Fin c.n → O}
    (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) (hl' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (IsScalarTower.toAlgHom k K K') Q j' τ')
    (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j') {RQ : Subalgebra k K'} (hQc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q RQ) : R1 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.closedUnitBallRing Q hQc := by
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨pr, hpr, rfl⟩ := hR1c
  have hA : ∀ a ∈ c.A, a ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.closedUnitBallRing (K := K) Q hQc := fun a ha => hl'.1 a ha
  unfold localizationAt
  refine Algebra.adjoin_le (Set.union_subset (fun a ha => hA a ha) ?_)
  rintro x ⟨b, hb, rfl⟩
  have hbU : IsUnitIn (localizationAt c.A pr) (b : K) := by
    refine ⟨Algebra.subset_adjoin (Or.inl b.2), fun h0 => hb ?_, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩
    rw [show b = 0 from Subtype.ext h0]; exact pr.zero_mem
  have hbR : IsUnitIn R (algebraMap K K' b) := isUnitIn_comapBase_iff.1 ⟨hdR.1 hbU.1, hbU.2.1, hdR.1 hbU.2.2⟩
  have hPb : P.seminorm (algebraMap K K' b) = 1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.seminorm_eq_one_of_isUnitIn hc hbR
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (c.fch.ι b)
  have eP := UntiltChartLift.seminorm_eq_untiltNorm_lift hCy hl b s hs
  have eQ := UntiltChartLift.seminorm_eq_untiltNorm_lift hCy hl' b s hs
  simp only [IsScalarTower.coe_toAlgHom'] at eP eQ
  have h1 : untiltNorm V P.ξ (j s) = 1 := by
    have : ((untiltNorm V P.ξ (j s) : NNReal) : ℝ) = 1 := by rw [← eP]; exact hPb
    exact_mod_cast this
  have h2 := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials.untiltNorm_eq_one_iff hN P.dist (j s)).1 h1
  have h3 : V.v ((j' s).coeff 0) = 1 := by
    have hd := v_coeff_zero_sub_lt_one_of_isNear (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V c.n c.S c.C j' τ' hl'.2.1) hsc s
    have e : (j' s).coeff 0 = (j s).coeff 0 + ((j' s).coeff 0 - (j s).coeff 0) := by ring
    rw [e, V.v.map_add_eq_of_lt_left (by rw [h2]; exact hd), h2]
  have h4 := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials.untiltNorm_eq_one_iff hN Q.dist (j' s)).2 h3
  have hQb : Q.seminorm (algebraMap K K' b) = 1 := by
    have e2 : Q.seminorm (algebraMap K K' b) = ((untiltNorm V Q.ξ (j' s) : NNReal) : ℝ) := eQ
    rw [e2, h4]; rfl
  have hbB : (b : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.closedUnitBallRing (K := K) Q hQc := hA b b.2
  exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.isUnitIn_of_seminorm_eq_one hQc hbB hQb).2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.seminorm_algebraMap_eq_one_of_mul_eq_one {X : UntiltPoint V k K' t} {RX : Subalgebra k K'} (hX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X RX) {R1 : Subalgebra k K}
    (hle : R1 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.closedUnitBallRing X hX) {u u' : K} (hu : u ∈ R1) (hu' : u' ∈ R1) (h : u * u' = 1) :
    X.seminorm (algebraMap K K' u) = 1 := by
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V
  obtain ⟨a1, a2⟩ := hle hu
  obtain ⟨b1, b2⟩ := hle hu'
  have hm := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_mul hCy X a1 b1
  rw [← map_mul, h, map_one, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_one hCy] at hm
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_nonneg X (algebraMap K K' u)
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_nonneg X (algebraMap K K' u')
  nlinarith
end

section
variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.existsBoundaryElementConstOnOpenMoves [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVr : VarietyProperties k) (hNP : ExistsPosNormOfCenter k) (hM : ModelProperties k) (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ExistsBoundaryElementConstOnOpenMoves k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hBlowupModel hAC hCy F₀ N? l X' hbase J P R hJ hP hR hc hst
  have hp : F₀.p = p := F₀.pe
  have hprin : ∀ R ∈ F₀.X, IsPrincipalAt F₀.π R := by
    cases N? with
    | none => exact hbase
    | some N => exact fun R hR => (hbase.2 R hR).2
  obtain ⟨R1, hR1, hdR, g, hg, hgin, hmem, hpos⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.exists_dominated_generator_seminorm_pos hB hNP hM hT hCy X' hprin hP hR hc
  refine ⟨algebraMap K K' g, hmem, hpos, fun Q hQ => ?_⟩
  have hgP : algebraMap K K' g ∈ P.R := hc.1 (hdR.1 hgin)
  obtain ⟨-, hQt, hmv, -⟩ := hQ
  cases N? with
  | none =>
    obtain ⟨hsp, hK⟩ := hmv
    have hgQ := (hK g).1.1 hgP
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.seminorm_eq_of_sameValueAt hCy hsp hgP hgQ ((hK g).2 hgP hgQ)
  | some N =>
    obtain ⟨c, j, j', τ, τ', hl, hl', hsc, hd⟩ := hmv
    simp only [↓reduceIte] at hd
    have hd1 : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) < 1 := by
      have hr : Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P ^ N) ≤ 1 := by
        rw [Real.toNNReal_le_one]
        exact pow_le_one₀ (MoveSeminorm.untiltIdealNorm_nonneg _ _ _) hP.2.2.2.le
      exact_mod_cast hd.trans_le hr
    have hR1c : R1 ∈ spec c.A := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.mem_spec_of_isCenter_of_dominates hB hVr F₀.var c.sub (fun a ha => hl.1 a ha) hc hR1 hdR
    have hπ := c.pi R1 hR1c
    have hg1 : g ∈ spanIn R1 {((∏ i, c.xA i ^ c.C.α i : c.A) : K)} := by
      rw [← hπ, hg]; exact Submodule.subset_span rfl
    have hx1 : ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ∈ spanIn R1 {g} := by
      rw [← hg, hπ]; exact Submodule.subset_span rfl
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 hg1)
    obtain ⟨u', hu'⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 hx1)
    rw [Subalgebra.smul_def, smul_eq_mul] at hu hu'
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [map_zero] at hpos
      unfold UntiltPoint.seminorm at hpos
      have h0 : (⟨(0 : K'), P.R.zero_mem⟩ : P.R) = 0 := rfl
      rw [dif_pos P.R.zero_mem, h0, map_zero, ((hCy P.ξ P.dist).2.2.2.2.1 0).2 rfl] at hpos
      exact lt_irrefl _ hpos
    have huu : (u : K) * u' = 1 := by
      refine mul_right_cancel₀ hg0 ?_
      calc (u : K) * u' * g = u * (u' * g) := mul_assoc _ _ _
        _ = g := by rw [hu', hu]
        _ = 1 * g := (one_mul g).symm
    obtain ⟨RQ, -, hQc⟩ := hQt.2.2.1
    have hsc0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j := isNear_refl j
    have hleQ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.le_closedUnitBallRing_of_isNear hc hR1c hdR hl hl' hsc hQc
    have hleP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.le_closedUnitBallRing_of_isNear hc hR1c hdR hl hl hsc0 hc
    have hQu := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.seminorm_algebraMap_eq_one_of_mul_eq_one hQc hleQ u.2 u'.2 huu
    have hPu := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.seminorm_algebraMap_eq_one_of_mul_eq_one hc hleP u.2 u'.2 huu
    have hmc := UntiltChartLift.monomialNormConstOnOpenBall k K K' p O V mt t hCy F₀.π F₀.X c P Q j j' τ τ' hl hl' hsc hd1
    have hxQ : algebraMap K K' ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ∈ Q.R := (hl'.1 _ (∏ i, c.xA i ^ c.C.α i : c.A).2).1
    have hxP : algebraMap K K' ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ∈ P.R := (hl.1 _ (∏ i, c.xA i ^ c.C.α i : c.A).2).1
    rw [← hu, map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_mul hCy Q (hleQ u.2).1 hxQ, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_mul hCy P (hleP u.2).1 hxP, hQu, hPu, hmc]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing
