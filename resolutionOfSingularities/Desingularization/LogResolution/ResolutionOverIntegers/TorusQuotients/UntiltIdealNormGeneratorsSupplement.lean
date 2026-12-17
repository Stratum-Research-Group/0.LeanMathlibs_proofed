import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.SeminormOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltIdealNormGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltIdealNormGeneratorsSupplement
open scoped BigOperators
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

variable [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.seminorm_le_untiltIdealNorm_of_mem_generators (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVr : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety X)
    {J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal X J) {A : Subalgebra k K} (hAX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ X) {S₀ : Set K}
    (hgen : ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, J R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S₀) {W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K'} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'}
    (hA : ∀ a ∈ A, algebraMap K K' a ∈ P.R ∧ P.seminorm (algebraMap K K' a) ≤ 1)
    {R₁ : Subalgebra k K'} (hR₁W : R₁ ∈ W) (hR₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R₁) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) R₁) R₀) {h : K} (hh : h ∈ S₀) :
    P.seminorm (algebraMap K K' h) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm W (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullToExtension X J) P := by
  have hR₀A := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.center_mem_spec_of_dominates hB hVr hX hAX hA hR₁ hR₀ hd
  have hJh : h ∈ J R₀ := by rw [hgen R₀ hR₀A]; exact Submodule.subset_span hh
  have hmem : algebraMap K K' h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullToExtension X J R₁ := Submodule.subset_span ⟨h, ⟨R₀, hR₀, hd, hJh⟩, rfl⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm
  refine le_csSup ⟨1, ?_⟩ ⟨R₁, hR₁W, hR₁, _, hmem, rfl⟩
  rintro t ⟨R, -, hc, f, hf, rfl⟩
  exact (hc.2 f (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.pullToExtension_subset hX hJ R hf)).1

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltIdealNormGeneratorsSupplement
