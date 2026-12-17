import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.UnitLiftOfMonomial
open scoped BigOperators
open NNReal
section
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.untiltNorm_eq_of_span_eq (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  rw [Ideal.span_insert, Ideal.span_insert, h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.teichmuller_mul_not_mem_span (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {c : O} (hc : c ≠ 0)
    {w : WittVector p O} (hw : IsUnit w) : WittVector.teichmuller p c * w ∉ Ideal.span {ξ} := by
  intro hm
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have h1 : WittVector.teichmuller p c ∈ Ideal.span {ξ} := by
    obtain ⟨u, rfl⟩ := hw
    have := Ideal.mul_mem_right (↑u⁻¹ : WittVector p O) _ hm
    simpa [mul_assoc] using this
  have h2 := (hN.2.2.2.2.1 _).2 h1
  rw [hN.1 c] at h2
  exact hc (V.eq_zero c h2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.algebraMap_mk_ne_zero_of_not_mem_span (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ x : WittVector p O} (hx : x ∉ Ideal.span {ξ}) :
    algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (Ideal.Quotient.mk _ x) ≠ 0 := by
  intro h0
  apply hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact (IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ)) (by rw [h0, map_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.inv_mem_support_of_eval_ne_zero {k K : Type u} [CommRing k] [Field K] [Algebra k K] [Algebra k (WittVector p O)]
    {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K) {x : K} (hx : x ∈ Q.R) (h : Q.η ⟨x, hx⟩ ≠ 0) : x⁻¹ ∈ Q.R :=
  (not_not.mp (mt (Q.ker ⟨x, hx⟩).2 h)).2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.seminorm_eq_untiltNorm {k K : Type u} [CommRing k] [Field K] [Algebra k K] [Algebra k (WittVector p O)]
    {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K) {a : K} (ha : a ∈ Q.R) {x ξ : WittVector p O}
    (he : Q.η ⟨a, ha⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (Ideal.Quotient.mk _ x))
    (hs : Ideal.span {ξ} = Ideal.span {Q.ξ}) : Q.seminorm a = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x : ℝ) := by
  obtain ⟨h1, -, -, -, -, h6, -⟩ := hCy Q.ξ Q.dist
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos ha, he, h6, h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.untiltNorm_eq_of_span_eq V hs]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.exists_isUnit_lift_monomial_eq_teichmuller_mul (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (τ : Fin n → O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) : ∃ w : WittVector p O, IsUnit w ∧
      j (∏ i, C.coord i ^ C.α i) = WittVector.teichmuller p (∏ i, τ i ^ C.α i) * w := by
  classical
  have hw : ∀ i, ∃ w : (WittVector p O)ˣ,
      j (C.coord i) ^ C.α i = WittVector.teichmuller p (τ i) ^ C.α i * (w : WittVector p O) := by
    intro i
    by_cases hi : i ∈ C.xs
    · obtain ⟨w, hw, he⟩ := hj.1 i hi
      obtain ⟨u, rfl⟩ := hw
      exact ⟨u ^ C.α i, by rw [he, mul_pow, Units.val_pow_eq_pow_val]⟩
    · exact ⟨1, by rw [C.α_zero i hi]; simp⟩
  choose w hwe using hw
  refine ⟨((∏ i, w i : (WittVector p O)ˣ) : WittVector p O), Units.isUnit _, ?_⟩
  rw [map_prod, map_prod, Units.coe_prod]
  simp only [map_pow]
  rw [Finset.prod_congr rfl (fun i _ => hwe i), Finset.prod_mul_distrib]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TeichmullerMonomialLift.UnitLiftOfMonomial
