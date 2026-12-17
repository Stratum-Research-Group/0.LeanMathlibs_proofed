import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.ChartRingToQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.TeichmullerMonomialLift
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {m : ℕ} {t : Fin m → k}
  {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t}

theorem varTilt_ne_zero (hCy : UntiltFieldIsValued V) (S : PolydiscData V F₀ N X' P) (i : Fin l) : S.vb i ≠ 0 := by
  intro h0
  obtain ⟨hm, he⟩ := S.tilt i
  apply S.vne i
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm
  rw [dif_pos hm, he, h0, WittVector.teichmuller_zero, map_zero, map_zero]
  exact_mod_cast ((hCy _ P.dist).2.2.2.2.1 0).2 rfl

theorem laurentSubalgebra_le_support (hCy : UntiltFieldIsValued V) (S : PolydiscData V F₀ N X' P) (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t) (q : PolydiscPoint p O S.c.n l)
    (hq : IsOpenUnitBallPoint V q.1 q.2.1) (hPolydiscPoint : IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v Q q) : laurentSubalgebra (k := k) S.c X'.v ≤ Q.R := by
  have hlift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V S.c.C S.j S.τ := S.lift.2.1
  have hπ0 : S.tiltUniformizer ≠ 0 := hlift.2.1
  have hbl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V S.c.C (q.2.1.toRingHom.comp S.J) S.τ :=
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointIsLiftWithDistEqRadius V S.c.n S.c.S S.c.C S.j S.τ S.J q.1 q.2.1 hlift S.isFormalExpansionMap hq).1
  have hv : ∀ i, X'.v i ∈ Q.R ∧ (X'.v i)⁻¹ ∈ Q.R := by
    intro i
    obtain ⟨hm, he⟩ := hPolydiscPoint.2.2 i
    refine ⟨hm, inv_mem_support_of_eval_ne_zero Q hm ?_⟩
    rw [he]
    apply algebraMap_mk_ne_zero_of_not_mem_span
    have := teichmuller_mul_not_mem_span V Q.dist (c := S.vb i * (q.2.2 i : O))
      (fun h => varTilt_ne_zero hCy S i ((Units.mul_left_eq_zero _).1 h)) isUnit_one
    simpa using this
  have hpi : (toExtensionField (K' := K') S.c (boundaryMonomial S.c))⁻¹ ∈ Q.R := by
    obtain ⟨hm, he⟩ := hPolydiscPoint.2.1 (boundaryMonomial S.c) S.c.C.monomial (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toQuotient_boundaryMonomial S.c).symm
    refine inv_mem_support_of_eval_ne_zero Q hm ?_
    rw [he]
    obtain ⟨w, hw, hwe⟩ := exists_isUnit_lift_monomial_eq_teichmuller_mul V S.c.C _ S.τ hbl
    apply algebraMap_mk_ne_zero_of_not_mem_span
    have h2 : q.2.1 (S.J S.c.C.monomial) = WittVector.teichmuller p S.tiltUniformizer * w := hwe
    rw [h2]
    exact teichmuller_mul_not_mem_span V Q.dist hπ0 hw
  rw [laurentSubalgebra, Algebra.adjoin_le_iff]
  rintro x (((⟨a, rfl⟩ | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact (hPolydiscPoint.2.1 a (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.liftFromChartRing S.c a) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.mk_liftFromChartRing S.c a)).1
  · exact hpi
  · exact (hv i).1
  · exact (hv i).2

theorem eval_eq_mk_laurentExpansion (hCy : UntiltFieldIsValued V) (S : PolydiscData V F₀ N X' P) (E : K' → LaurentPowerSeries p O S.c.n l) (hE : IsLaurentRepresentation S E)
    (hRaL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v) (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t) (q : PolydiscPoint p O S.c.n l)
    (hq : IsOpenUnitBallPoint V q.1 q.2.1) (hPolydiscPoint : IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v Q q)
    (ψ' : MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hc : ∀ g, ψ' (scaledEmbedding S.c.n l S.ρ g) = q.2.1 g)
    (hγ : ∀ j, Ideal.Quotient.mk (Ideal.span {Q.ξ}) (WittVector.teichmuller p (q.2.2 j : O)) =
      Ideal.Quotient.mk (Ideal.span {Q.ξ}) (ψ' (1 + MvPowerSeries.X (Fin.natAdd S.c.n j)))) (a : S.chartRing) :
    Q.η ⟨a, laurentSubalgebra_le_support hCy S Q q hq hPolydiscPoint (hRaL a.2)⟩ =
      algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (ψ' (laurentExpansion S.c.n l S.ρ (E a)))) := by
  have hLQ := laurentSubalgebra_le_support hCy S Q q hq hPolydiscPoint
  let e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V Q.ξ := Q.η.comp (Subalgebra.inclusion hLQ).toRingHom
  have hev : IsEvalAt V S.c S.J S.vb X'.v q Q.ξ e := by
    refine ⟨fun a s hs hL => ?_, fun i hi => ?_⟩
    · obtain ⟨hm, he⟩ := hPolydiscPoint.2.1 a s hs
      exact he
    · obtain ⟨hm, he⟩ := hPolydiscPoint.2.2 i
      exact he
  have hmem : q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {Q.ξ} := by
    rw [← hPolydiscPoint.1]
    exact Ideal.mem_span_singleton_self _
  have h1 := hE a a.2 (hRaL a.2) q hq _ Q.dist hmem e hev
  have h2 := mk_evalLaurent_eq_mk_laurentExpansion S.c.n l S.ρ ψ' q hc _ hγ (E a)
  exact h1.trans (by rw [h2])

theorem isPolydiscPointOf_basePoint (S : PolydiscData V F₀ N X' P) :
    IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v P (((0 : Fin S.c.n → O), constantCoeffAlgHom S.c.n, fun _ => 1) : PolydiscPoint p O S.c.n l) := by
  have hlift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V S.c.C S.j S.τ := S.lift.2.1
  have hcc : ∀ s, constantCoeffAlgHom (p := p) (O := O) S.c.n (S.J s) = S.j s := S.isFormalExpansionMap.1
  refine ⟨?_, fun a s hs => ?_, fun i => ?_⟩
  · have e1 : constantCoeffAlgHom (p := p) (O := O) S.c.n (distinguishedPowerSeries S.tiltUniformizer S.h) = S.j (S.c.C.definingEquation p) := by
      rw [← hcc, S.phi]
      rfl
    show Ideal.span {constantCoeffAlgHom (p := p) (O := O) S.c.n (distinguishedPowerSeries S.tiltUniformizer S.h)} = _
    rw [e1]
    obtain ⟨hm, he⟩ := S.lift.2.2 0 (S.c.C.definingEquation p)
      (by rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl)
    have h0 : Ideal.Quotient.mk (Ideal.span {P.ξ}) (S.j (S.c.C.definingEquation p)) = 0 := by
      apply IsFractionRing.injective (UntiltRing V P.ξ) (UntiltField V P.ξ)
      rw [map_zero, he]
      have : (⟨_, hm⟩ : P.R) = 0 := Subtype.ext (by simp)
      rw [this, map_zero]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    have hu := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd V P.ξ _ c P.dist (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V _ _ S.c.C S.j S.τ hlift)
      (by rw [← hc, mul_comm])
    rw [← hc, mul_comm, Ideal.span_singleton_mul_right_unit hu]
  · obtain ⟨hm, he⟩ := S.lift.2.2 a s hs
    exact ⟨hm, he.symm.trans (congrArg _ (congrArg _ (hcc s).symm))⟩
  · simpa using S.tilt i
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding
