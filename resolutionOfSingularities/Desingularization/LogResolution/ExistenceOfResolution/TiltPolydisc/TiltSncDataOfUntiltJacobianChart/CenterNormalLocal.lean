import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.PullbackGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.CenterNormalLocal
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.isPoint_of_mem_variety {k K : Type u} [CommRing k] [Field K] [Algebra k K] {W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety W)
    {R : Subalgebra k K} (hR : R ∈ W) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsChartPoint R := by
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := hW
  rw [e] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hc A hA, hRA⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.normalized_blowup_variety_and_point {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (hBk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hVk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) (hNk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties kb) (A₀ : Subalgebra kb Kb) (hA₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₀) (Tb : Finset Kb)
    (hTb : ∀ f ∈ Tb, f ∈ A₀) (Rb : Subalgebra kb Kb) (hRb : Rb ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A₀) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A₀) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb))) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsChartPoint Rb := by
  have hvar : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A₀) := hVk.spec_var hA₀
  have hne : ∃ f ∈ (Tb : Set Kb), f ≠ 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨R0, -, j, hj, hj0, -⟩ := hRb
    apply hj0
    have hbot : Submodule.span R0 (Tb : Set Kb) = ⊥ := Submodule.span_eq_bot.2 hc
    have hj' : j ∈ Submodule.span R0 (Tb : Set Kb) := hj
    rw [hbot] at hj'
    exact (Submodule.mem_bot _).1 hj'
  have hidl : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A₀) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb)) := by
    intro A hA hAsub
    refine ⟨Tb, Tb.finite_toSet, fun f hf => ?_, hne, fun R _ => rfl⟩
    show f ∈ A
    rw [hBk.mem_local]
    intro R hR
    obtain ⟨q, -, e⟩ := hAsub hR
    rw [e]
    exact Algebra.subset_adjoin (Set.mem_union_left _ (hTb f hf))
  have hv := (hNk.var hvar hidl).1
  exact ⟨hv, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.isPoint_of_mem_variety hv hRb⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.tilt_center_normal_local (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (hBk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hVk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) (hNk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.TiltCenterIsNormalLocal V Λ kb := by
  intro K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb S' _ C' L Lb A' σ' z δ f₀ Del μ hH
  obtain ⟨-, -, hset, -, -, -, h3⟩ := hH
  obtain ⟨-, -, -, -, -, hchRb, -, -, -, -, -, -, -, -, hTC⟩ := hset
  obtain ⟨fo, hTb, -⟩ := h3
  have hpt := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.normalized_blowup_variety_and_point hBk hVk hNk D.Rb hchRb Tb hTb Rb hTC.1).2
  obtain ⟨hloc, -, -, hnoeth, hfr, hic, -⟩ := hBk.pt hpt
  exact ⟨hBk.loc_iff.1 hloc, hnoeth, hic, hfr⟩

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.CenterNormalLocal
