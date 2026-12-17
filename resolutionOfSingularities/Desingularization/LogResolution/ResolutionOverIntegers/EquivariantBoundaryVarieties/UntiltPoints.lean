import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : PerfectCompleteValuation p O) [Algebra k (WittVector p O)]

structure UntiltPoint (k K : Type u) [CommRing k] [Field K] [Algebra k K] [Algebra k (WittVector p O)] where
  ξ : WittVector p O
  dist : IsDistinguished V ξ
  R : Subalgebra k K
  η : R →ₐ[k] UntiltField V ξ
  ker : ∀ x : R, η x = 0 ↔ ¬ IsUnitIn R (x : K)

open Classical in
noncomputable def UntiltPoint.seminorm {V : PerfectCompleteValuation p O} (P : UntiltPoint V k K) (f : K) : ℝ :=
  if h : f ∈ P.R then (untiltFieldNorm V P.ξ (P.η ⟨f, h⟩) : ℝ) else 0

def UntiltPoint.LiesOver {V : PerfectCompleteValuation p O} (P : UntiltPoint V k K) (w : LocalSeminorm k K) : Prop := w.R = P.R ∧ ∀ f, w.v f = P.seminorm f
end

def ExistsSeminormPointUnder (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K]
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  [Algebra k (WittVector p O)], UntiltFieldIsValued V → ∀ P : UntiltPoint V k K, ∃ w : LocalSeminorm k K, P.LiesOver w

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
