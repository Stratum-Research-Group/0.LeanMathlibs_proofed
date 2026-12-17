import Desingularization.WeakFactorization.GradedChartRefinement.ChartsAwayFromProducts
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.CobordismIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.GradedChartRefinement

universe u

theorem refinementFree (k : Type u) [Field k] : DegreeOneUnitRefinement k := by
  intro K L _ _ _ _ F C hC
  have hS := SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hG := SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k hS
  have mem0 : ∀ (B : Subalgebra k L) (x : K), x ∈ F.degreeZero B ↔ F.embedding x ∈ B := by
    intro B x
    unfold GradedExtension.degreeZero
    exact Iff.rfl
  obtain ⟨hfin, hchart, hbase, hspace, hcompat, hloc⟩ := C.5
  have key : ∀ A ∈ C.charts, ∃ T : Finset L,
      (∀ s ∈ T, s ≠ 0 ∧ ∃ a ∈ A, a ∈ F.homogeneousPart 1 ∧
        ∃ b ∈ A, b ∈ F.homogeneousPart (-1) ∧ s = a * b) ∧
      (∀ R ∈ LogRegularModels.spec A, ∃ s ∈ T, LogRegularModels.IsUnitIn R s) ∧
      ∀ R0 ∈ LogRegularModels.spec (F.degreeZero A), ∃ s ∈ T, ∃ s0, F.embedding s0 = s ∧
        LogRegularModels.IsUnitIn R0 s0 := by
    intro A hA
    obtain ⟨h, hhA, hh0, hhinv, n, hn0, hhn⟩ := C.6 A hA
    refine exists_finset_degree_zero_products_cover F hS hG (hchart A hA).2.1 hhA hh0 hhinv hn0 hhn ?_
    intro R hR
    apply hC
    rw [hbase]
    exact Set.mem_biUnion hA hR
  choose! T hT using key
  have hP : ∀ A ∈ C.charts, ∀ s ∈ T A, ∃ s0, F.embedding s0 = s ∧
      F.degreeZero (SemistableReduction.BirationalAlgebra.away A s) = SemistableReduction.BirationalAlgebra.away (F.degreeZero A) s0 ∧
      LogRegularModels.IsAffineChart (SemistableReduction.BirationalAlgebra.away A s) ∧
      F.grading.IsInvariant (SemistableReduction.BirationalAlgebra.away A s) ∧
      LogRegularModels.IsAffineChart (F.degreeZero (SemistableReduction.BirationalAlgebra.away A s)) ∧
      LogRegularModels.spec (SemistableReduction.BirationalAlgebra.away A s) =
        {R | R ∈ LogRegularModels.spec A ∧ LogRegularModels.IsUnitIn R s} ∧
      LogRegularModels.spec (F.degreeZero (SemistableReduction.BirationalAlgebra.away A s)) =
        {R0 | R0 ∈ LogRegularModels.spec (F.degreeZero A) ∧ LogRegularModels.IsUnitIn R0 s0} ∧
      s ∈ A ∧ s ≠ 0 ∧ s ∈ F.homogeneousPart 0 ∧
      ∃ t ∈ SemistableReduction.BirationalAlgebra.away A s, t ≠ 0 ∧ t⁻¹ ∈ SemistableReduction.BirationalAlgebra.away A s ∧ t ∈ F.homogeneousPart 1 := by
    intro A hA s hs
    obtain ⟨hs0, a, haA, ha1, b, hbA, hb1, hab⟩ := (hT A hA).1 s hs
    obtain ⟨hAff, hInv, hAff0⟩ := hchart A hA
    obtain ⟨s0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ :=
      away_degree_zero_product_isChart F hS hG hAff hInv hAff0 hs0 haA ha1 hbA hb1 hab
    exact ⟨s0, e1, e2, e3, e4, e5, e6, e7, e8, hs0, e9, e10⟩
  let c' : Set (Subalgebra k L) := ⋃ A ∈ C.charts, (fun s => SemistableReduction.BirationalAlgebra.away A s) '' (↑(T A) : Set L)
  have hmem : ∀ A', A' ∈ c' → ∃ A ∈ C.charts, ∃ s ∈ T A, SemistableReduction.BirationalAlgebra.away A s = A' := by
    intro A' hA'
    simp only [c', Set.mem_iUnion, Set.mem_image, Finset.mem_coe] at hA'
    obtain ⟨A, hA, s, hs, rfl⟩ := hA'
    exact ⟨A, hA, s, hs, rfl⟩
  have hin : ∀ A ∈ C.charts, ∀ s ∈ T A, SemistableReduction.BirationalAlgebra.away A s ∈ c' := fun A hA s hs =>
    Set.mem_biUnion hA (Set.mem_image_of_mem _ (Finset.mem_coe.2 hs))
  refine ⟨⟨C.base, C.boundary, C.space, c', ?_, ?_, C.7, C.8, C.9, C.10, C.11, C.12, C.13⟩,
    rfl, rfl, rfl, ?_⟩
  · unfold GradedExtension.IsCover
    refine ⟨hfin.biUnion fun A _ => (T A).finite_toSet.image _, ?_, ?_, ?_, ?_, ?_⟩
    · intro A' hA'
      obtain ⟨A, hA, s, hs, rfl⟩ := hmem A' hA'
      obtain ⟨s0, -, -, e3, e4, e5, -⟩ := hP A hA s hs
      exact ⟨e3, e4, e5⟩
    · ext R
      constructor
      · intro hR
        rw [hbase] at hR
        obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
        obtain ⟨s, hs, hRs⟩ := (hT A hA).2.1 R hRA
        obtain ⟨s0, -, -, -, -, -, e6, -⟩ := hP A hA s hs
        refine Set.mem_biUnion (hin A hA s hs) ?_
        rw [e6]
        exact ⟨hRA, hRs⟩
      · intro hR
        obtain ⟨A', hA', hRA'⟩ := Set.mem_iUnion₂.1 hR
        obtain ⟨A, hA, s, hs, rfl⟩ := hmem A' hA'
        obtain ⟨s0, -, -, -, -, -, e6, -⟩ := hP A hA s hs
        rw [e6] at hRA'
        rw [hbase]
        exact Set.mem_biUnion hA hRA'.1
    · ext R0
      constructor
      · intro hR0
        rw [hspace] at hR0
        obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR0
        obtain ⟨s, hs, s0', he', hu'⟩ := (hT A hA).2.2 R0 hRA
        obtain ⟨s0, e1, -, -, -, -, -, e7, -⟩ := hP A hA s hs
        have hs00 : s0' = s0 := F.embedding.toRingHom.injective (he'.trans e1.symm)
        subst hs00
        refine Set.mem_biUnion (hin A hA s hs) ?_
        rw [e7]
        exact ⟨hRA, hu'⟩
      · intro hR0
        obtain ⟨A', hA', hRA'⟩ := Set.mem_iUnion₂.1 hR0
        obtain ⟨A, hA, s, hs, rfl⟩ := hmem A' hA'
        obtain ⟨s0, -, -, -, -, -, -, e7, -⟩ := hP A hA s hs
        rw [e7] at hRA'
        rw [hspace]
        exact Set.mem_biUnion hA hRA'.1
    · intro A1' hA1' A2' hA2' R hR1 hR2 n
      obtain ⟨A1, hA1, s1, hs1, rfl⟩ := hmem A1' hA1'
      obtain ⟨A2, hA2, s2, hs2, rfl⟩ := hmem A2' hA2'
      obtain ⟨-, -, -, -, -, -, f6, -, f8, f9, f10, -⟩ := hP A1 hA1 s1 hs1
      obtain ⟨-, -, -, -, -, -, g6, -, g8, g9, g10, -⟩ := hP A2 hA2 s2 hs2
      rw [f6] at hR1
      rw [g6] at hR2
      rw [span_away_homogeneous_eq F hS f8 f9 f10 hR1.2 n,
        span_away_homogeneous_eq F hS g8 g9 g10 hR2.2 n]
      exact hcompat A1 hA1 A2 hA2 R hR1.1 hR2.1 n
    · intro A' hA' R hR hle
      obtain ⟨A, hA, s, hs, rfl⟩ := hmem A' hA'
      obtain ⟨s0, e1, -, -, -, -, e6, -, e8, e9, -, -⟩ := hP A hA s hs
      have hAs : A ≤ SemistableReduction.BirationalAlgebra.away A s := SemistableReduction.BirationalAlgebra.GradingProperties.le_away A s
      have hRA : R ∈ LogRegularModels.spec A := by
        refine hloc A hA R hR (le_trans ?_ hle)
        intro x hx
        rw [mem0] at hx ⊢
        exact hAs hx
      have h1 : s0 ∈ F.degreeZero (SemistableReduction.BirationalAlgebra.away A s) := by
        rw [mem0, e1]
        exact hAs e8
      have h2 : s0⁻¹ ∈ F.degreeZero (SemistableReduction.BirationalAlgebra.away A s) := by
        rw [mem0, map_inv₀, e1]
        exact SemistableReduction.BirationalAlgebra.GradingProperties.inv_mem_away A s
      have h1' := hle h1
      have h2' := hle h2
      rw [mem0, e1] at h1'
      rw [mem0, map_inv₀, e1] at h2'
      rw [e6]
      refine ⟨hRA, ?_⟩
      unfold LogRegularModels.IsUnitIn
      exact ⟨h1', e9, h2'⟩
  · intro A' hA'
    obtain ⟨A, hA, s, hs, rfl⟩ := hmem A' hA'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, t, ht, ht0, htinv, ht1⟩ := hP A hA s hs
    exact ⟨t, ht, ht0, htinv, 1, one_ne_zero, ht1⟩
  · intro A' hA'
    obtain ⟨A, hA, s, hs, rfl⟩ := hmem A' hA'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, t, ht, ht0, htinv, ht1⟩ := hP A hA s hs
    exact ⟨t, ht, ht0, htinv, ht1⟩

end Desingularization.WeakFactorization.CobordismIdeals
