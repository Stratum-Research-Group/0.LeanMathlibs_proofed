import Desingularization.WeakFactorization.WallCharts.CoordinatesOutsideMaximalIdealSquare
import Desingularization.WeakFactorization.WallCharts.WeightProjectionOfProducts
import Desingularization.WeakFactorization.WallCharts.OrbitBoundProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.WeakFactorization
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem exists_uniform_bound {α : Type*} (S : Set α) (hS : S.Finite) (P : α → ℕ → Prop)
    (hmono : ∀ a m n, m ≤ n → P a m → P a n) (h : ∀ a ∈ S, ∃ n, P a n) : ∃ N, ∀ a ∈ S, P a N := by
  classical
  refine ⟨hS.toFinset.sup (fun a => if ha : a ∈ S then Classical.choose (h a ha) else 0), fun a ha => ?_⟩
  have hle : (if ha' : a ∈ S then Classical.choose (h a ha') else 0) ≤
      hS.toFinset.sup (fun a => if ha : a ∈ S then Classical.choose (h a ha) else 0) :=
    Finset.le_sup (f := fun a => if ha : a ∈ S then Classical.choose (h a ha) else 0) (hS.mem_toFinset.mpr ha)
  rw [dif_pos ha] at hle
  exact hmono a _ _ hle (Classical.choose_spec (h a ha))

def GeneratorsBounded (F : GradedExtension k K L) (A : Subalgebra k L) (N : ℕ) : Prop :=
  ∃ T : Set L, A = Algebra.adjoin k T ∧ ∀ t ∈ T, ∃ w : ℤ, |w| ≤ N ∧ Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement w t

private theorem generatorsBounded_of_fg_of_isInvariant (F : GradedExtension k K L) (A : Subalgebra k L)
    (hfg : A.FG) (hinv : F.grading.IsInvariant A) : ∃ N, GeneratorsBounded F A N := by
  classical
  obtain ⟨s, rfl⟩ := hfg
  have hinv' : Subalgebra.toSubmodule (Algebra.adjoin k (s : Set L)) ≤
      ⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule (Algebra.adjoin k (s : Set L)) := hinv
  have key : ∀ x ∈ s, ∃ f : (Fin 1 → ℤ) →₀ L,
      (∀ l, f l ∈ F.grading.pc l ⊓ Subalgebra.toSubmodule (Algebra.adjoin k (s : Set L))) ∧
        (f.sum fun _ y => y) = x := by
    intro x hx
    have hx' : x ∈ Subalgebra.toSubmodule (Algebra.adjoin k (s : Set L)) := Algebra.subset_adjoin hx
    exact (Submodule.mem_iSup_iff_exists_finsupp _ x).mp (hinv' hx')
  choose! f hf hsum using key
  let T : Set L := ⋃ x ∈ s, ⋃ l ∈ (f x).support, {f x l}
  have hT : ∀ t ∈ T, ∃ x ∈ s, ∃ l ∈ (f x).support, t = f x l := by
    intro t ht
    obtain ⟨x, hx, ht⟩ := Set.mem_iUnion₂.mp ht
    obtain ⟨l, hl, ht⟩ := Set.mem_iUnion₂.mp ht
    exact ⟨x, hx, l, hl, ht⟩
  refine ⟨s.sup (fun x => (f x).support.sup (fun l => (l 0).natAbs)), T, ?_, ?_⟩
  · apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro x hx
      rw [← hsum x hx, Finsupp.sum]
      exact Subalgebra.sum_mem _ (fun l hl => Algebra.subset_adjoin
        (Set.mem_iUnion₂.mpr ⟨x, hx, Set.mem_iUnion₂.mpr ⟨l, hl, rfl⟩⟩))
    · rw [Algebra.adjoin_le_iff]
      intro t ht
      obtain ⟨x, hx, l, -, rfl⟩ := hT t ht
      exact (hf x hx l).2
  · intro t ht
    obtain ⟨x, hx, l, hl, rfl⟩ := hT t ht
    refine ⟨l 0, ?_, ?_⟩
    · have h1 : (l 0).natAbs ≤ (f x).support.sup (fun l => (l 0).natAbs) :=
        Finset.le_sup (f := fun l : Fin 1 → ℤ => (l 0).natAbs) hl
      have h2 : (f x).support.sup (fun l => (l 0).natAbs) ≤
          s.sup (fun x => (f x).support.sup (fun l => (l 0).natAbs)) :=
        Finset.le_sup (f := fun x => (f x).support.sup (fun l : Fin 1 → ℤ => (l 0).natAbs)) hx
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1.trans h2
    · have hl' : (fun _ : Fin 1 => l 0) = l := funext fun i => by rw [Subsingleton.elim i 0]
      rw [← F.mem_grading_iff]
      show f x l ∈ F.grading.pc (fun _ => l 0)
      rw [hl']
      exact (hf x hx l).1

theorem exists_generator_bound [Desingularization.PerfectBaseField k] (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (Wd : Wall F Y I) :
    ∃ N, ∀ A ∈ Wd.charts, GeneratorsBounded F A N := by
  obtain ⟨hfin, hch, -⟩ := Wd.cover
  refine exists_uniform_bound Wd.charts hfin (fun A N => GeneratorsBounded F A N) ?_
    (fun A hA => generatorsBounded_of_fg_of_isInvariant F A (hch A hA).1.1 (hch A hA).2.1)
  rintro A m n hmn ⟨T, hT, hb⟩
  refine ⟨T, hT, fun t ht => ?_⟩
  obtain ⟨w, hw, hmu⟩ := hb t ht
  exact ⟨w, hw.trans (by exact_mod_cast hmn), hmu⟩

end Desingularization.WeakFactorization.WallCharts
