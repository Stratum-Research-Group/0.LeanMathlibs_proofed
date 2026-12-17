import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallPointCorrespondenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.UnitLiftOfMonomial
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.LaurentExpansionEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.ScaledDistinguishedPowerSeries
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.ScaledEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.BallPointOfLocalization
open scoped BigOperators
open NNReal
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  [Algebra k (WittVector p O)]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.correspondsToBallPoint_localizationAt (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) (E : K' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.LaurentPowerSeries p O S.c.n l) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsLaurentRepresentation S E)
    (hRaL : S.toricChartRing ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v) {𝔭 : Ideal S.toricChartRing} (hp : 𝔭.IsPrime)
    (th : S.toricChartRing →+* (MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries S}))
    (hth : ∀ a, th a = Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.laurentExpansion S.c.n l S.ρ (E a)))
    (hthu : ∀ b : S.toricChartRing, b ∉ 𝔭 → IsUnit (th b))
    (ι : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt S.toricChartRing 𝔭 →+* (MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries S}))
    (hι : ∀ (r : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt S.toricChartRing 𝔭) (a b : S.toricChartRing), b ∉ 𝔭 → (r : K') * b = a → ι r * th b = th a)
    (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l)
    (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V q.1 q.2.1) (hLP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CorrespondsToPolydiscPoint S.c S.J S.boundaryValue S.h S.vb X'.v Q q)
    (ψ' : MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hc : ∀ g, ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding S.c.n l S.ρ g) = q.2.1 g)
    (hγ : ∀ j, Ideal.Quotient.mk (Ideal.span {Q.ξ}) (WittVector.teichmuller p (q.2.2 j : O)) =
      Ideal.Quotient.mk (Ideal.span {Q.ξ}) (ψ' (1 + MvPowerSeries.X (Fin.natAdd S.c.n j)))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CorrespondsToBallPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt S.toricChartRing 𝔭) ι Q ψ' := by
  have hΦ : ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries S) = q.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding_distinguishedPowerSeries, hc]
  have hspan : Ideal.span {ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries S)} = Ideal.span {Q.ξ} := by rw [hΦ]; exact hLP.1
  have hLQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.laurentSubalgebra_le_support hCy S Q q hq hLP
  have hval := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.eval_eq_mk_laurentExpansion hCy S E hE hRaL Q q hq hLP ψ' hc hγ
  have hoy : ∀ x y, Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries S}) x = Ideal.Quotient.mk _ y →
      Ideal.Quotient.mk (Ideal.span {Q.ξ}) (ψ' x) = Ideal.Quotient.mk _ (ψ' y) := by
    intro x y hxy
    apply Ideal.Quotient.eq.2
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hxy)
    rw [← map_sub, ← hc', map_mul, ← hspan]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hcy : ∀ x y, Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries S}) x = Ideal.Quotient.mk _ y →
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (Ideal.Quotient.mk _ (ψ' x)) =
        algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (Ideal.Quotient.mk _ (ψ' y)) := fun x y hxy => by rw [hoy x y hxy]
  have hOyU : ∀ b : S.toricChartRing, b ∉ 𝔭 → ∃ y, Ideal.Quotient.mk (Ideal.span {Q.ξ}) (ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.laurentExpansion S.c.n l S.ρ (E b))) * y = 1 := by
    intro b hb
    obtain ⟨u, hu⟩ := hthu b hb
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective
      ((↑u⁻¹ : MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries S}))
    have h1 : Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledDistinguishedPowerSeries S}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.laurentExpansion S.c.n l S.ρ (E b) * g) = Ideal.Quotient.mk _ 1 := by
      rw [map_mul, hg, ← hth, ← hu, Units.mul_inv, map_one]
    have h2 := hoy _ _ h1
    rw [map_mul, map_mul, map_one, map_one] at h2
    exact ⟨_, h2⟩
  have h10 : (1 : O) ≠ 0 := fun h => by
    have := V.v.map_one
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hne : ∀ b : S.toricChartRing, b ∉ 𝔭 → Q.η ⟨b, hLQ (hRaL b.2)⟩ ≠ 0 := by
    intro b hb
    obtain ⟨y, h2⟩ := hOyU b hb
    rw [hval b]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.algebraMap_mk_ne_zero_of_not_mem_span V
    intro hmem
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem, zero_mul] at h2
    have h3 : (1 : WittVector p O) ∈ Ideal.span {Q.ξ} := Ideal.Quotient.eq_zero_iff_mem.1 h2.symm
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.teichmuller_mul_not_mem_span V Q.dist h10 isUnit_one (by simpa using h3)
  have hunitCy : ∀ b : S.toricChartRing, b ∉ 𝔭 → IsUnit (Q.η ⟨b, hLQ (hRaL b.2)⟩) := by
    intro b hb
    rw [hval b]
    obtain ⟨y, h2⟩ := hOyU b hb
    exact (Units.mkOfMulEqOne _ _ h2).isUnit.map _
  refine ⟨hspan, ?_, ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hLQ (hRaL hx)
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.inv_mem_support_of_eval_ne_zero Q (hLQ (hRaL b.2)) (hne b hb)
  · intro r g hg hQ
    obtain ⟨a, b, hb, hr⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_localizationAt_iff hp).1 r.2
    have hb0 : (b : K') ≠ 0 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.isUnitIn_localizationAt hb).2.1
    have hrb : (r : K') * b = a := by rw [hr, div_mul_cancel₀ _ hb0]
    have h1 := hι r a b hb hrb
    rw [← hg, hth, hth, ← map_mul] at h1
    have h2 := hcy _ _ h1
    rw [map_mul, map_mul, map_mul, ← hval a, ← hval b] at h2
    have h3 : Q.η ⟨a, hLQ (hRaL a.2)⟩ = Q.η ⟨r, hQ⟩ * Q.η ⟨b, hLQ (hRaL b.2)⟩ := by
      rw [← map_mul]
      congr 1
      exact Subtype.ext hrb.symm
    rw [h3] at h2
    exact ((hunitCy b hb).mul_left_inj).1 h2.symm
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.BallPointOfLocalization
