import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryValuationConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistenceOfChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.CenteredValuationBound
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.LocalizationStep
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.PolydiscNormBound
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.PullbackProperIdeal
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartExistence
section
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_untilt_jacobian_chart_of_chart_presentation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (Mz : Submonoid ℤ) [IsLocalization Mz Λ]
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hVar : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hIΛ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ) (hPΛ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Λ) (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion Λ)
    (hCS : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation V Λ kb) (hJO : ∀ (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'], _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsJacobianDifferentialRelation V n S S') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart V Λ kb := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb hset hsnc
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.one_not_mem_pullback V hIΛ hPΛ F Fb red D T Tb P τP R Rb hset
  obtain ⟨hιb, hιbb, hft, hchR, hDX, hchRb, hDXb, hred, hRC, hπR, hπRb, hMP, -, hUC, -⟩ := hset
  obtain ⟨S', _, C', L, Lb, A', σ', z, δ, f₀, hpack⟩ := hCS hAC K Kb jj F Fb red D T Tb hιb hιbb hft hchR hDX hchRb
    hDXb hred hRC hπR hπRb hMP P R hUC hsnc h1
  obtain ⟨Del, M, hJ, hM1, hM2⟩ := hJO D.n D.S S' D.C C' L Lb hpack.1.1
  obtain ⟨hT, -, -, -, -, -, -, r₀, γ, I, hr₀, hαγ, -, hpoly, -⟩ := hMP
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.untilt_norm_le_on_polydisc V hAC Mz D T R hιb.2 hT γ I hpoly C' L Lb A' σ' z δ f₀ hpack.1 Del
    (hJ D.C C' L (Or.inl ⟨rfl, rfl, HEq.rfl⟩))
  obtain ⟨-, hch, hRA, -, hsurj, hker, -, -, -, -, -, -, hiff, -, -, -, -, -, -, ⟨hAR, hloc, hreg, hrsp⟩, -⟩ := hpack.1
  have hG : L.Φ (∏ l, D.C.coord l ^ γ l) ^ r₀ = (∏ l, C'.coord l ^ C'.α l) * L.wπ := by
    rw [← L.hπ, ← map_pow, ← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, hαγ i, Nat.mul_comm]
  obtain ⟨μ, h₀, u₀, d, hh₀, hu₀, hrel, hμ, hg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.centered_valuation_bound V hAC hF1 hB hVar hVT C' A' σ' R z hch hRA hsurj hker hiff
    hpack.2 hAR hloc hreg hrsp (L.Φ (∏ l, D.C.coord l ^ γ l)) L.wπ Del r₀ I.card (by omega) L.wπ_unit hG hle
  have hα : ∀ l, C'.α l = 2 * μ l + (C'.α l - 2 * μ l) := by
    intro l
    by_cases hl : l ∈ C'.xs
    · obtain ⟨g, hg1, hg2⟩ := hg l hl
      have h3 : (2 * I.card + 1) * g ≤ r₀ * g := Nat.mul_le_mul_right g hr₀
      have h4 : (2 * I.card + 1) * g = 2 * (I.card * g) + g := by ring
      omega
    · rw [hμ l hl]; omega
  have hν : ∀ l ∈ C'.xs, 1 ≤ C'.α l - 2 * μ l := by
    intro l hl
    obtain ⟨g, hg1, hg2⟩ := hg l hl
    have hαp := C'.α_pos l hl
    have h3 : (2 * I.card + 1) * g ≤ r₀ * g := Nat.mul_le_mul_right g hr₀
    have h4 : (2 * I.card + 1) * g = 2 * (I.card * g) + g := by ring
    have hg0 : 1 ≤ g := by
      rcases Nat.eq_zero_or_pos g with h | h
      · rw [h, mul_zero] at hg1; omega
      · exact h
    omega
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.jacobian_chart_localization_step V D T R C' L Lb A' σ' z δ f₀ hpack Del M hJ hM1 hM2 μ (fun l => C'.α l - 2 * μ l) h₀ u₀ d hh₀ hu₀ hrel
    hμ hα hν

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartExistence
