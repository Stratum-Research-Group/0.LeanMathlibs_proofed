import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.HomogeneousPrimeLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousPrimeLocalization

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart DirectSum

universe w

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
variable {k K : Type w} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

def homogeneousSubmodule (G : TorusGrading k K j) (P : Submodule k K) : Submodule k K := ⨆ l, G.pc l ⊓ P

theorem mem_homogeneousSubmodule_of_mem_piece (G : TorusGrading k K j) {P : Submodule k K} {l : Fin j → ℤ} {x : K} (h1 : x ∈ G.pc l)
    (h2 : x ∈ P) : x ∈ homogeneousSubmodule G P :=
  (le_iSup (fun m => G.pc m ⊓ P) l) (Submodule.mem_inf.mpr ⟨h1, h2⟩)

theorem mul_mem_homogeneousSubmodule (G : TorusGrading k K j) {P Q Z : Submodule k K}
    (h : ∀ x y, x ∈ P → y ∈ Q → x * y ∈ Z) {x y : K} (hx : x ∈ homogeneousSubmodule G P) (hy : y ∈ homogeneousSubmodule G Q) :
    x * y ∈ homogeneousSubmodule G Z := by
  unfold homogeneousSubmodule at hx hy
  refine Submodule.iSup_induction (motive := fun x => x * y ∈ homogeneousSubmodule G Z) _ hx ?_ (by simp) ?_
  · intro l x hx
    refine Submodule.iSup_induction (motive := fun y => x * y ∈ homogeneousSubmodule G Z) _ hy ?_ (by simp) ?_
    · intro l' y hy
      exact mem_homogeneousSubmodule_of_mem_piece G (G.mul l l' x y (Submodule.mem_inf.mp hx).1 (Submodule.mem_inf.mp hy).1)
        (h x y (Submodule.mem_inf.mp hx).2 (Submodule.mem_inf.mp hy).2)
    · intro y y' h1 h2
      rw [mul_add]
      exact add_mem h1 h2
  · intro x x' h1 h2
    rw [add_mul]
    exact add_mem h1 h2

theorem isHomogeneous_adjoin (G : TorusGrading k K j) {A : Subalgebra k K} {S : Set K} (hA : G.IsHomogeneous A)
    (hS : ∀ f ∈ S, ∃ l, f ∈ G.pc l) : G.IsHomogeneous (Algebra.adjoin k ((A : Set K) ∪ S)) := by
  intro x hx
  change x ∈ homogeneousSubmodule G _
  rw [Subalgebra.mem_toSubmodule] at hx
  have hAB : Subalgebra.toSubmodule A ≤ Subalgebra.toSubmodule (Algebra.adjoin k ((A : Set K) ∪ S)) :=
    fun y hy => (Algebra.subset_adjoin (Or.inl hy) : y ∈ Algebra.adjoin k ((A : Set K) ∪ S))
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact (iSup_mono fun l => inf_le_inf_left _ hAB) (hA hx)
    · obtain ⟨l, hl⟩ := hS x hx
      exact mem_homogeneousSubmodule_of_mem_piece G hl (Algebra.subset_adjoin (Or.inr hx))
  | algebraMap r =>
    have : algebraMap k K r ∈ G.pc 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r G.one
    exact mem_homogeneousSubmodule_of_mem_piece G this (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ h1 h2 => exact add_mem h1 h2
  | mul x y _ _ h1 h2 => exact mul_mem_homogeneousSubmodule G (fun x y hx hy => Subalgebra.mul_mem _ hx hy) h1 h2

theorem isHomogeneous_adjoinInv (G : TorusGrading k K j) {A : Subalgebra k K} (hA : G.IsHomogeneous A) {f : K} {d : Fin j → ℤ}
    (hf : f ∈ G.pc d) : G.IsHomogeneous (AdjoinInverseChart.adjoinInv A f) :=
  isHomogeneous_adjoin G hA (fun g hg => ⟨-d, by rw [Set.mem_singleton_iff.1 hg]; exact G.inv _ _ hf⟩)

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousPrimeLocalization
