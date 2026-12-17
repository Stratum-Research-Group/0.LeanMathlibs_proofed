import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.UnitLiftOfMonomial
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.OpenUnitBallPoints
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.ScaledDistinguishedPowerSeries
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.ScaledEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.LaurentExpansionEvaluation
open scoped BigOperators
open NNReal
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  [Algebra k (WittVector p O)]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.varTilt_ne_zero (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) (i : Fin l) : S.vb i ≠ 0 := by
  intro h0
  obtain ⟨hm, he⟩ := S.tilt i
  apply S.vne i
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos hm, he, h0, WittVector.teichmuller_zero, map_zero, map_zero]
  exact_mod_cast ((hCy _ P.dist).2.2.2.2.1 0).2 rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.laurentSubalgebra_le_support (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l)
    (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V q.1 q.2.1) (hLP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CorrespondsToPolydiscPoint S.c S.J S.boundaryValue S.h S.vb X'.v Q q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v ≤ Q.R := by
  have hlift : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V S.c.C S.j S.τ := S.lift.2.1
  have hπ0 : S.boundaryValue ≠ 0 := hlift.2.1
  have hbl : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V S.c.C (q.2.1.toRingHom.comp S.J) S.τ :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius V S.c.n S.c.S S.c.C S.j S.τ S.J q.1 q.2.1 hlift S.powerSeriesExt_compatible hq).1
  have hv : ∀ i, X'.v i ∈ Q.R ∧ (X'.v i)⁻¹ ∈ Q.R := by
    intro i
    obtain ⟨hm, he⟩ := hLP.2.2 i
    refine ⟨hm, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.inv_mem_support_of_eval_ne_zero Q hm ?_⟩
    rw [he]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.algebraMap_mk_ne_zero_of_not_mem_span
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.teichmuller_mul_not_mem_span V Q.dist (c := S.vb i * (q.2.2 i : O))
      (fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.varTilt_ne_zero hCy S i ((Units.mul_left_eq_zero _).1 h)) isUnit_one
    simpa using this
  have hpi : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField (K' := K') S.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c))⁻¹ ∈ Q.R := by
    obtain ⟨hm, he⟩ := hLP.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c)
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.inv_mem_support_of_eval_ne_zero Q hm ?_
    rw [he]
    obtain ⟨w, hw, hwe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.exists_isUnit_lift_monomial_eq_teichmuller_mul V S.c.C _ S.τ hbl
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.algebraMap_mk_ne_zero_of_not_mem_span
    have h2 : q.2.1 (S.J (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c)) = WittVector.teichmuller p S.boundaryValue * w := hwe
    rw [h2]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.teichmuller_mul_not_mem_span V Q.dist hπ0 hw
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra, Algebra.adjoin_le_iff]
  rintro x (((⟨s, rfl⟩ | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact (hLP.2.1 s).1
  · exact hpi
  · exact (hv i).1
  · exact (hv i).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.eval_eq_mk_laurentExpansion (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) (E : K' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.LaurentPowerSeries p O S.c.n l) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsLaurentRepresentation S E)
    (hRaL : S.toricChartRing ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v) (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l)
    (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V q.1 q.2.1) (hLP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CorrespondsToPolydiscPoint S.c S.J S.boundaryValue S.h S.vb X'.v Q q)
    (ψ' : MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hc : ∀ g, ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding S.c.n l S.ρ g) = q.2.1 g)
    (hγ : ∀ j, Ideal.Quotient.mk (Ideal.span {Q.ξ}) (WittVector.teichmuller p (q.2.2 j : O)) =
      Ideal.Quotient.mk (Ideal.span {Q.ξ}) (ψ' (1 + MvPowerSeries.X (Fin.natAdd S.c.n j)))) (a : S.toricChartRing) :
    Q.η ⟨a, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.laurentSubalgebra_le_support hCy S Q q hq hLP (hRaL a.2)⟩ =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (Ideal.Quotient.mk _ (ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.laurentExpansion S.c.n l S.ρ (E a)))) := by
  have hLQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.laurentSubalgebra_le_support hCy S Q q hq hLP
  let e : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ := Q.η.toRingHom.comp (Subalgebra.inclusion hLQ).toRingHom
  have hev : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsEvalAt V S.c S.J S.vb X'.v q Q.ξ e := by
    refine ⟨fun s hs => ?_, fun i hi => ?_⟩
    · obtain ⟨hm, he⟩ := hLP.2.1 s
      exact he
    · obtain ⟨hm, he⟩ := hLP.2.2 i
      exact he
  have hmem : q.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h) ∈ Ideal.span {Q.ξ} := by
    rw [← hLP.1]
    exact Ideal.mem_span_singleton_self _
  have h1 := hE a a.2 (hRaL a.2) q hq _ Q.dist hmem e hev
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.mk_laurentValue_eq_mk_laurentExpansion S.c.n l S.ρ ψ' q hc _ hγ (E a)
  exact h1.trans (by rw [h2])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.correspondsToPolydiscPoint_basePoint (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CorrespondsToPolydiscPoint S.c S.J S.boundaryValue S.h S.vb X'.v P (((0 : Fin S.c.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.constantCoeffAlgHom S.c.n, fun _ => 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l) := by
  have hlift : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V S.c.C S.j S.τ := S.lift.2.1
  have hcc : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.constantCoeffAlgHom (p := p) (O := O) S.c.n (S.J s) = S.j s := S.powerSeriesExt_compatible.1
  refine ⟨?_, fun s => ?_, fun i => ?_⟩
  · have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.constantCoeffAlgHom (p := p) (O := O) S.c.n (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h) = S.j (S.c.C.equation p) := by
      rw [← hcc, S.phi]
      rfl
    show Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.constantCoeffAlgHom (p := p) (O := O) S.c.n (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h)} = _
    rw [e1]
    obtain ⟨hm, he⟩ := S.lift.2.2 (S.c.C.equation p)
    have hσ : S.c.σ (S.c.C.equation p) = 0 := by
      rw [← RingHom.mem_ker, S.c.ker]
      exact Ideal.subset_span rfl
    have h0 : Ideal.Quotient.mk (Ideal.span {P.ξ}) (S.j (S.c.C.equation p)) = 0 := by
      apply IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)
      rw [map_zero, he]
      have : (⟨_, hm⟩ : P.R) = 0 := Subtype.ext (by simp [hσ])
      rw [this, map_zero]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd V P.ξ _ c P.dist (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V _ _ S.c.C S.j S.τ hlift)
      (by rw [← hc, mul_comm])
    rw [← hc, mul_comm, Ideal.span_singleton_mul_right_unit hu]
  · obtain ⟨hm, he⟩ := S.lift.2.2 s
    exact ⟨hm, he.symm.trans (congrArg _ (congrArg _ (hcc s).symm))⟩
  · simpa using S.tilt i
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.LaurentExpansionEvaluation
