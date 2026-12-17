import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GradedMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PullbackMonotonicity
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GeneratorLocalization
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace PrimeParameterIdeals
variable {Λ : Type u} [CommRing Λ]

theorem algebraMap_mem_spanIn_image {K K' : Type u} [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K']
    {R0 : Subalgebra Λ K} {R' : Subalgebra Λ K'} (h : ∀ r ∈ R0, algebraMap K K' r ∈ R') {S : Set K} {g : K}
    (hg : g ∈ spanIn R0 S) : algebraMap K K' g ∈ spanIn R' (algebraMap K K' '' S) := by
  unfold spanIn at hg ⊢
  induction hg using Submodule.span_induction with
  | mem s hs => exact Submodule.subset_span ⟨s, hs, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha =>
    have hm := Submodule.smul_mem _ (⟨algebraMap K K' r, h r r.2⟩ : R') ha
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    simpa [Subalgebra.smul_def] using hm

theorem snoc_zero_zero (j : ℕ) : (Fin.snoc (α := fun _ => ℤ) (0 : Fin j → ℤ) (0 : ℤ)) = 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp

end PrimeParameterIdeals

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
