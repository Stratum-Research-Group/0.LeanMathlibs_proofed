import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRegularityDefs
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.EvalVarFieldLift
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.EvalVarFieldLiftSupplement
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom.exists_ringHom_comp_eq_of_ker_eq_span {S A O : Type*} [CommRing S] [CommRing A] [CommRing O] (σ : S →+* A)
    (hσ : Function.Surjective σ) (x : S) (hk : RingHom.ker σ = Ideal.span {x}) (ψ : S →+* O) (hψ : ψ x = 0) :
    ∃ φ : A →+* O, ∀ s, φ (σ s) = ψ s := by
  have hle : RingHom.ker σ ≤ RingHom.ker ψ := by
    rw [hk, Ideal.span_le]
    rintro _ rfl
    exact hψ
  exact ⟨σ.liftOfSurjective hσ ⟨ψ, hle⟩, fun s => RingHom.liftOfSurjective_comp_apply σ hσ ⟨ψ, hle⟩ s⟩

end

section

universe w w'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom.zeroSection_baseChartMap {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S S₁ : Type w} {SB : Type w'} [CommRing S] [CommRing SB]
    [CommRing S₁]
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {N : ℕ} (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (sB : SB) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G (G.ψ sB) = Ideal.Quotient.mk _ (B.L.Φ sB) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.evalZeroQuotient, G.hrψ]

end

end Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.EvalVarFieldLiftSupplement
