import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PolynomialRelations
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.HomogeneousSpanGenerator
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)

theorem pow_mem_piece {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) (n : ℕ) : x ^ n ∈ G.pc (n • l) := by
  induction n with
  | zero => simpa using G.one
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact G.mul _ _ _ _ ih hx

theorem prod_mem_piece {ι : Type*} (s : Finset ι) (x : ι → K) (l : ι → Fin j → ℤ) (h : ∀ i ∈ s, x i ∈ G.pc (l i)) :
    ∏ i ∈ s, x i ∈ G.pc (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact G.mul _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
