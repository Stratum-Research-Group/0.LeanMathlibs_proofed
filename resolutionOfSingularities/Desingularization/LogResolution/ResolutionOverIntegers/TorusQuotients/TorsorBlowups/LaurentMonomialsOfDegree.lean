import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.Bihomogeneous
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {T : K'} {S : Set K'} {R' B₀ : Subalgebra k K'}

def laurentMonomialsOfDegree (K : Type u) [Field K] [Algebra K K'] (T : K') (S : Set K') (R' : Subalgebra k K') (n : ℤ) : Set K' :=
  {χ | χ ∈ laurentMonomials S ∧ χ ∈ R' ∧ χ ∈ degreePiece (K := K) T n}

def spanLaurentMonomialsOfDegree (K : Type u) [Field K] [Algebra K K'] (T : K') (S : Set K') (R' B₀ : Subalgebra k K') (n : ℤ) : Submodule B₀ K' :=
  Submodule.span B₀ (laurentMonomialsOfDegree K T S R' n)

theorem mul_mem_laurentMonomialsOfDegree_add (hT0 : T ≠ 0) {n m : ℤ} {x y : K'} (hx : x ∈ laurentMonomialsOfDegree K T S R' n) (hy : y ∈ laurentMonomialsOfDegree K T S R' m) :
    x * y ∈ laurentMonomialsOfDegree K T S R' (n + m) :=
  ⟨mul_mem_laurentMonomials hx.1 hy.1, mul_mem hx.2.1 hy.2.1, mul_mem_degreePiece_add hT0 hx.2.2 hy.2.2⟩

theorem mul_mem_spanLaurentMonomialsOfDegree_add (hT0 : T ≠ 0) {n m : ℤ} {x y : K'} (hx : x ∈ spanLaurentMonomialsOfDegree K T S R' B₀ n) (hy : y ∈ spanLaurentMonomialsOfDegree K T S R' B₀ m) :
    x * y ∈ spanLaurentMonomialsOfDegree K T S R' B₀ (n + m) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (mul_mem_laurentMonomialsOfDegree_add hT0 hx hy)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

theorem mul_mem_iSup_spanLaurentMonomialsOfDegree (hT0 : T ≠ 0) {x y : K'} (hx : x ∈ ⨆ n, spanLaurentMonomialsOfDegree K T S R' B₀ n) (hy : y ∈ ⨆ n, spanLaurentMonomialsOfDegree K T S R' B₀ n) :
    x * y ∈ ⨆ n, spanLaurentMonomialsOfDegree K T S R' B₀ n := by
  induction hx using Submodule.iSup_induction' with
  | mem n x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem m y hy => exact Submodule.mem_iSup_of_mem (n + m) (mul_mem_spanLaurentMonomialsOfDegree_add hT0 hx hy)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb

theorem mem_iSup_spanLaurentMonomialsOfDegree_of_mem_adjoin (hT0 : T ≠ 0) (hS : ∀ χ ∈ laurentMonomials S, ∃ a, χ ∈ degreePiece (K := K) T a) {x : K'}
    (hx : x ∈ adjoinLaurentMonomials B₀ S R') : x ∈ ⨆ n, spanLaurentMonomialsOfDegree K T S R' B₀ n := by
  have h1 : (1 : K') ∈ laurentMonomialsOfDegree K T S R' 0 := ⟨one_mem_laurentMonomials, one_mem _, one_mem_degreePiece_zero T⟩
  have hB0 : ∀ b ∈ B₀, b ∈ ⨆ n, spanLaurentMonomialsOfDegree K T S R' B₀ n := by
    intro b hb
    refine Submodule.mem_iSup_of_mem 0 ?_
    have : b = (⟨b, hb⟩ : B₀) • (1 : K') := by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨hxL, hxR⟩
    · exact hB0 x hx
    · obtain ⟨a, ha⟩ := hS x hxL
      exact Submodule.mem_iSup_of_mem a (Submodule.subset_span ⟨hxL, hxR, ha⟩)
  | algebraMap r => exact hB0 _ (Subalgebra.algebraMap_mem B₀ r)
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | mul a b _ _ ha hb => exact mul_mem_iSup_spanLaurentMonomialsOfDegree hT0 ha hb

theorem mem_of_mem_spanLaurentMonomialsOfDegree (hB : B₀ ≤ R') {n : ℤ} {x : K'} (hx : x ∈ spanLaurentMonomialsOfDegree K T S R' B₀ n) : x ∈ R' := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx.2.1
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem (hB c.2) ha

theorem mem_degreePiece_of_mem_spanLaurentMonomialsOfDegree (hT0 : T ≠ 0) (hBK : ∀ b ∈ B₀, b ∈ degreePiece (K := K) T 0) {n : ℤ} {x : K'} (hx : x ∈ spanLaurentMonomialsOfDegree K T S R' B₀ n) : x ∈ degreePiece (K := K) T n := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx.2.2
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨c', rfl⟩ := hb
    exact ⟨c + c', by rw [map_add, add_mul]⟩
  | smul c a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    have := mul_mem_degreePiece_add hT0 (hBK c c.2) ha
    rwa [zero_add] at this

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
