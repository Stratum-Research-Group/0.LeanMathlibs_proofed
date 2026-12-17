import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.TiltOfValue
open scoped BigOperators
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.coordinate_mem_support_seminorm_le_one (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'}
    (hP : P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube (V := V) X'.F X'.F.X) (i : Fin l) : X'.v i ∈ P.R ∧ P.seminorm (X'.v i) ≤ 1 := by
  obtain ⟨R, hR, hc⟩ := hP.2.2.1
  obtain ⟨I, -, -, -, hopen⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hdom⟩ := hopen.1 hR
  obtain ⟨A, -, -, hR₁A⟩ := hR₁
  have h1 : X'.v i ∈ R₁ := (hB.spec_iff.1 hR₁A).2.1 (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  have h2 : X'.v i ∈ R := hdom.1 h1
  exact ⟨hc.1 h2, (hc.2 _ h2).1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.exists_isTiltOfValue (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hSh : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SharpSurjective V) {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {x : K'} (hx : x ∈ P.R)
    (h1 : P.seminorm x ≤ 1) : ∃ c : O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsTiltOfValue P x c := by
  have hv : P.seminorm x = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (P.η ⟨x, hx⟩) : ℝ) := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm, hx]
  rw [hv] at h1
  obtain ⟨y, hy⟩ := ((hCy P.ξ P.dist).2.2.2.2.2.2 (P.η ⟨x, hx⟩)).1 (by exact_mod_cast h1)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, hc⟩ := hSh P.ξ P.dist a
  refine ⟨c, hx, ?_⟩
  rw [← hy, Ideal.Quotient.eq.2 hc]
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.TiltOfValue
