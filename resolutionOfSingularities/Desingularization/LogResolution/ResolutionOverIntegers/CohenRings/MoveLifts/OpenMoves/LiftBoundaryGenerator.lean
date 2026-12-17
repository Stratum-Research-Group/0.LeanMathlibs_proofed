import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.BoundaryIdealPullback
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.LiesUnder

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued untiltNorm UntiltRing UntiltField)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

theorem boundaryGenerator_eq_prod_pow {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {tl : Fin mt → Λ} {KV : Type u}
    [Field KV] [Algebra Λ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l} {TD : TiltProductData Vp Λ kb red KV tl l FV}
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ TD.Kh kb TD.Kb) (hD : D ∈ TD.T.ch) :
    ((D.πRb : D.Rb) : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := TD.clauses
  exact (h D hD).2.2.2.1

variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
  {mt : ℕ} {tl : Fin mt → Λ}

theorem isLocalRing_R (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp Λ K tl) : IsLocalRing P.R := by
  haveI : IsDomain (UntiltRing Vp P.ξ) := (hC P.ξ P.dist).2.1
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : P.η a = 0
  · right
    have h1 : P.η (1 - a) ≠ 0 := by
      rw [map_sub, map_one, h, sub_zero]
      exact one_ne_zero
    exact (isU_coe_iff (1 - a)).1 (not_not.1 (_root_.mt (P.ker (1 - a)).2 h1))
  · left
    exact (isU_coe_iff a).1 (not_not.1 (_root_.mt (P.ker a).2 h))

theorem v_eq_uNorm_of_isLift (hC : UntiltFieldIsValued Vp) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} {P : UntiltPoint Vp Λ K tl} {j : D.S →+* WittVector p O}
    (hL : D.IsChartLift Vp P j) (x : D.R) (s : D.S) (hs : Ideal.Quotient.mk _ s = D.ι x) :
    P.seminorm (x : K) = untiltNorm Vp P.ξ (j s) := by
  obtain ⟨h, -, -, -, hη⟩ := hL
  have e := hη x s hs
  unfold UntiltPoint.seminorm
  rw [dif_pos (h x), e, (hC P.ξ P.dist).2.2.2.2.2.1, (hC P.ξ P.dist).1]

theorem mem_and_v_le_one_of_isLift (hC : UntiltFieldIsValued Vp) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} {P : UntiltPoint Vp Λ K tl}
    {j : D.S →+* WittVector p O} (hL : D.IsChartLift Vp P j) : ∀ x ∈ D.R, x ∈ P.R ∧ P.seminorm x ≤ 1 := by
  intro x hx
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨x, hx⟩)
  refine ⟨hL.1 ⟨x, hx⟩, ?_⟩
  have hv := v_eq_uNorm_of_isLift hC hL ⟨x, hx⟩ s hs
  simp only at hv
  rw [hv]
  exact_mod_cast Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_le_one Vp _ _

theorem v_ne_zero_and_lt_one_of_isLift (hC : UntiltFieldIsValued Vp) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} {P : UntiltPoint Vp Λ K tl}
    {j : D.S →+* WittVector p O} (hL : D.IsChartLift Vp P j) :
    P.seminorm ((D.πR : D.R) : K) ≠ 0 ∧ P.seminorm ((D.πR : D.R) : K) < 1 := by
  obtain ⟨τ₀, hτ⟩ := hL.2.1
  rw [v_eq_uNorm_of_isLift hC hL D.πR _ D.hπ.symm, StrictLogChart.monomial, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_boundaryMonomial_eq_valuation Vp D.C hτ P.dist]
  exact ⟨NNReal.coe_ne_zero.2 (fun h0 => hτ.2.1 (Vp.eq_zero _ h0)), by exact_mod_cast hτ.2.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.LiesUnder
