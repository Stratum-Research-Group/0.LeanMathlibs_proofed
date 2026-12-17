import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.DominatingValuationRing
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.PullbackGenerators
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.tilt_pullback_generated_by_boundary (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.TiltPullbackGeneratedByBoundary V Λ kb := by
  intro K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb S' _ C' L Lb A' σ' z δ f₀ Del μ hH
  obtain ⟨-, -, hset, -, -, -, -⟩ := hH
  obtain ⟨-, -, -, -, -, -, hXRb, -, -, -, hπRb, -, -, -, hTC⟩ := hset
  obtain ⟨hRbW, w, -, hc⟩ := hTC
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.isLocalRing_of_center w Rb hc
  obtain ⟨R0, hR0, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.dominates_center_of_mem_normalized_blowup hRbW
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.pullback_eq_of_dominates_generator Fb.X Fb.var Fb.π R0 Rb (hXRb hR0) hd _ (hπRb R0 hR0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.untilt_pullback_generated_by_monomial (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.UntiltPullbackGeneratedByMonomial V Λ kb := by
  intro K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb S' _ C' L Lb A' σ' z δ f₀ Del μ hH
  obtain ⟨-, -, hset, -, h1, -, -⟩ := hH
  obtain ⟨-, -, -, -, hXR, -, -, -, -, hπR, -, -, -, -, -⟩ := hset
  obtain ⟨-, -, hRA, hAnbl, -, -, hσΦ, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hAR, hRloc, -, -⟩, -⟩ := h1.1.1
  haveI := hRloc
  obtain ⟨R0, hR0, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.dominates_center_of_mem_normalized_blowup (hAnbl hRA)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.pullback_eq_of_dominates_generator F.X F.var F.π R0 R (hXR hR0) hd _ (hπR R0 hR0)]
  have hπσ : ((σ' (L.Φ (∏ i, D.C.coord i ^ D.C.α i)) : A') : K) = ((D.πR : D.R) : K) := hσΦ _ D.πR D.hπ
  rw [L.hπ, map_mul, Subalgebra.coe_mul] at hπσ
  obtain ⟨U, hU⟩ := L.wπ_unit
  have hUU : ((σ' (↑U⁻¹ : S') : A') : K) * ((σ' L.wπ : A') : K) = 1 := by
    rw [← Subalgebra.coe_mul, ← map_mul, ← hU, Units.inv_mul, map_one, Subalgebra.coe_one]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.spanIn_eq_of_associated R _ _ ((σ' L.wπ : A') : K) ((σ' (↑U⁻¹ : S') : A') : K) (hAR (σ' L.wπ).2)
    (hAR (σ' (↑U⁻¹ : S')).2) ?_ ?_
  · rw [← hπσ, mul_comm]
  · rw [← hπσ, ← mul_assoc, mul_comm _ ((σ' (∏ l, C'.coord l ^ C'.α l) : A') : K), mul_assoc, hUU, mul_one]

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.PullbackGenerators
