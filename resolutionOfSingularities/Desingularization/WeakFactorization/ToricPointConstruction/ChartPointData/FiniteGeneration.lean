import Desingularization.WeakFactorization.ToricPointConstruction.ChartPointData.LocalizedMonoid
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ToricPointConstruction
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

namespace ChartPointData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {D : ChartPointData k K}

theorem invertedCone_eq_nonnegOn : D.chart.invertedCone D.invertedIndices = nonnegOn (fun j : Fin D.chart.dim => (j : ℕ) < D.chart.numPolynomialCoords ∧ j ∉ D.invertedIndices) := by
  ext m
  show (∀ j : Fin D.chart.dim, (j : ℕ) < D.chart.numPolynomialCoords → j ∉ D.invertedIndices → 0 ≤ m j) ↔
    (∀ j : Fin D.chart.dim, ((j : ℕ) < D.chart.numPolynomialCoords ∧ j ∉ D.invertedIndices) → 0 ≤ m j)
  exact ⟨fun h j hj => h j hj.1 hj.2, fun h j h1 h2 => h j ⟨h1, h2⟩⟩

theorem closure_generatorSet_fg : (AddSubmonoid.closure D.generatorSet).FG := by
  classical
  set J : Fin D.chart.dim → Prop := fun j => (j : ℕ) < D.chart.numPolynomialCoords ∧ j ∉ D.invertedIndices with hJ
  have hcone : D.chart.invertedCone D.invertedIndices = nonnegOn J := invertedCone_eq_nonnegOn
  have hslice : ∀ (l : ℤ) (m : Fin D.chart.dim → ℤ), m ∈ D.weightSlice l ↔ m ∈ nonnegOn J ∧ D.chart.weightHom m = l := by
    intro l m
    show (m ∈ D.chart.invertedCone D.invertedIndices ∧ D.chart.weight m = l) ↔ _
    rw [hcone]
    rfl
  have hzero : ∀ m, m ∈ weightZeroMonoid J D.chart.weightHom ↔ m ∈ D.weightSlice 0 := by
    intro m
    rw [hslice]
    rfl
  obtain ⟨S0, hS0, -⟩ := AddSubmonoid.FG.exists_minimal_closure_eq (weightZeroMonoid_fg J D.chart.weightHom)
  choose T hT using fun l => exists_finite_basis_of_weight_slice J D.chart.weightHom l
  let F : Finset (Fin D.chart.dim → ℤ) := D.levels.biUnion fun l => (T l).image fun t => t - D.generator l
  have hF : ∀ l ∈ D.levels, ∀ t ∈ T l, t - D.generator l ∈ F := fun l hl t ht =>
    Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨t, ht, rfl⟩⟩
  have hW : weightZeroMonoid J D.chart.weightHom ≤ AddSubmonoid.closure (↑(S0 ∪ F) : Set (Fin D.chart.dim → ℤ)) := by
    rw [← hS0]
    apply AddSubmonoid.closure_mono
    intro y hy
    exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hy))
  let G := S0 ∪ F
  refine (AddSubmonoid.fg_iff _).2 ⟨(G : Set (Fin D.chart.dim → ℤ)), le_antisymm ?_ ?_, G.finite_toSet⟩ <;>
    dsimp only [G]
  · rw [AddSubmonoid.closure_le]
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx
    · apply AddSubmonoid.subset_closure
      show x ∈ D.weightSlice 0 ∪ _
      apply Set.mem_union_left
      rw [← hzero, ← hS0]
      exact AddSubmonoid.subset_closure (Finset.mem_coe.2 hx)
    · obtain ⟨l, hl, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
      apply AddSubmonoid.subset_closure
      show t - D.generator l ∈ D.weightSlice 0 ∪ {x | ∃ l ∈ D.levels, ∃ m ∈ D.weightSlice l, x = m - D.generator l}
      exact Set.mem_union_right _ ⟨l, hl, t, (hslice l t).2 ((hT l).1 t ht), rfl⟩
  · rw [AddSubmonoid.closure_le]
    intro x hx
    have hx' : x ∈ D.weightSlice 0 ∪ {x | ∃ l ∈ D.levels, ∃ m ∈ D.weightSlice l, x = m - D.generator l} := hx
    rcases hx' with hx' | ⟨l, hl, m, hm, rfl⟩
    · exact hW ((hzero x).2 hx')
    · obtain ⟨hmJ, hml⟩ := (hslice l m).1 hm
      obtain ⟨t, ht, hmt⟩ := (hT l).2 m hmJ hml
      have htl := (hT l).1 t ht
      have h1 : t - D.generator l ∈ AddSubmonoid.closure (↑(S0 ∪ F) : Set (Fin D.chart.dim → ℤ)) :=
        AddSubmonoid.subset_closure (Finset.mem_coe.2 (Finset.mem_union_right _ (hF l hl t ht)))
      have h2 : m - t ∈ weightZeroMonoid J D.chart.weightHom := by
        show m - t ∈ nonnegOn J ∧ D.chart.weightHom (m - t) = 0
        exact ⟨hmt, by rw [map_sub, hml, htl.2, sub_self]⟩
      have he : m - D.generator l = (t - D.generator l) + (m - t) := by abel
      rw [he]
      exact add_mem h1 (hW h2)

theorem generatedMonoid_fg (H : D.Hypotheses) : D.generatedMonoid.FG := by
  exact _root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.fg_saturation _ closure_generatorSet_fg

theorem exists_face_decomposition (H : D.Hypotheses) (B : Finset (Fin D.chart.dim → ℤ)) (hB : AddSubmonoid.closure (B : Set (Fin D.chart.dim → ℤ)) = D.generatedMonoid)
    {u : Fin D.chart.dim → ℤ} (hu : u ∈ D.unitExponents) :
    ∃ f : (Fin D.chart.dim → ℤ) → ℕ, (∀ b ∈ B, f b ≠ 0 → b ∈ D.unitExponents) ∧ ∑ b ∈ B, f b • b = u := by
  classical
  have hu' : u ∈ D.generatedMonoid ∧ _root_.Desingularization.LogRegularModels.IsUnitIn D.point (D.chart.monomial u) := hu
  have hBG : ∀ c ∈ B, c ∈ D.generatedMonoid := by
    intro c hc
    rw [← hB]
    exact AddSubmonoid.subset_closure (Finset.mem_coe.2 hc)
  have huB : u ∈ AddSubmonoid.closure (B : Set (Fin D.chart.dim → ℤ)) := by
    rw [hB]
    exact hu'.1
  obtain ⟨f, -, hfu⟩ := AddSubmonoid.mem_closure_finset.1 huB
  refine ⟨f, fun b hb hfb => ?_, hfu⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hfb
  have hsum : f b • b + ∑ c ∈ B.erase b, f c • c = ∑ c ∈ B, f c • c :=
    Finset.add_sum_erase B (fun c => f c • c) hb
  rw [hfu, hn, succ_nsmul] at hsum
  have hsplit : u = b + (n • b + ∑ c ∈ B.erase b, f c • c) := by
    rw [← hsum]
    abel
  have hrest : n • b + ∑ c ∈ B.erase b, f c • c ∈ D.generatedMonoid :=
    add_mem (nsmul_mem (hBG b hb) _) (sum_mem fun c hc => nsmul_mem (hBG c (Finset.mem_of_mem_erase hc)) _)
  have hunit : _root_.Desingularization.LogRegularModels.IsUnitIn D.point
      (D.chart.monomial b * D.chart.monomial (n • b + ∑ c ∈ B.erase b, f c • c)) := by
    rw [← FreeFactorSplitting.monomial_add, ← hsplit]
    exact hu'.2
  show b ∈ D.generatedMonoid ∧ _root_.Desingularization.LogRegularModels.IsUnitIn D.point (D.chart.monomial b)
  exact ⟨hBG b hb, isUnitIn_of_mul (monomial_mem_of_mem_generatedMonoid H (hBG b hb))
    (monomial_mem_of_mem_generatedMonoid H hrest) hunit⟩

theorem localizedMonoid_fg (H : D.Hypotheses) : D.localizedMonoid.FG := by
  classical
  obtain ⟨B, hB, -⟩ := AddSubmonoid.FG.exists_minimal_closure_eq (generatedMonoid_fg H)
  have hBG : ∀ c ∈ B, c ∈ D.generatedMonoid := by
    intro c hc
    rw [← hB]
    exact AddSubmonoid.subset_closure (Finset.mem_coe.2 hc)
  let G := B ∪ (B.filter (· ∈ D.unitExponents)).image Neg.neg
  refine (AddSubmonoid.fg_iff _).2 ⟨(G : Set (Fin D.chart.dim → ℤ)), le_antisymm ?_ ?_, G.finite_toSet⟩ <;>
    dsimp only [G]
  · rw [AddSubmonoid.closure_le]
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx
    · exact generatedMonoid_le_localizedMonoid (hBG x hx)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
      exact neg_mem_localizedMonoid (Finset.mem_filter.1 hb).2
  · intro x hx
    have hx' : ∃ u ∈ D.unitExponents, x + u ∈ D.generatedMonoid := hx
    obtain ⟨u, hu, hxu⟩ := hx'
    obtain ⟨f, hf, hfu⟩ := exists_face_decomposition H B hB hu
    have hxe : x = (x + u) + ∑ b ∈ B, f b • (-b) := by
      rw [← hfu]
      simp only [smul_neg, Finset.sum_neg_distrib]
      abel
    rw [hxe]
    refine add_mem ?_ (sum_mem fun b hb => ?_)
    · rw [← hB] at hxu
      exact AddSubmonoid.closure_mono (fun y hy => Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hy))) hxu
    · by_cases hfb : f b = 0
      · rw [hfb, zero_smul]
        exact zero_mem _
      · refine nsmul_mem (AddSubmonoid.subset_closure (Finset.mem_coe.2 (Finset.mem_union_right _ ?_))) _
        exact Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hf b hb hfb⟩, rfl⟩

theorem reducedMonoid_fg (H : D.Hypotheses) : D.reducedMonoid.FG := by
  classical
  obtain ⟨S, hS, -⟩ := AddSubmonoid.FG.exists_minimal_closure_eq (localizedMonoid_fg H)
  let G := S.image D.projection
  refine (AddSubmonoid.fg_iff _).2 ⟨(G : Set (Fin D.chart.dim → ℤ)), le_antisymm ?_ ?_, G.finite_toSet⟩ <;>
    dsimp only [G]
  · rw [AddSubmonoid.closure_le]
    intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    have hsL : s ∈ D.localizedMonoid := by
      rw [← hS]
      exact AddSubmonoid.subset_closure (Finset.mem_coe.2 hs)
    exact projection_mem_reducedMonoid H hsL
  · intro x hx
    have hx' : x ∈ D.localizedMonoid ∧ ∀ j ∈ D.freeIndices, x j = 0 := hx
    have hxS : x ∈ AddSubmonoid.closure (S : Set (Fin D.chart.dim → ℤ)) := by
      rw [hS]
      exact hx'.1
    obtain ⟨f, -, hfx⟩ := AddSubmonoid.mem_closure_finset.1 hxS
    have hxe : x = ∑ s ∈ S, f s • D.projection s := by
      calc x = D.projection x := (projection_of_free hx'.2).symm
        _ = D.projection (∑ s ∈ S, f s • s) := by rw [hfx]
        _ = ∑ s ∈ S, f s • D.projection s := by simp only [map_sum, map_nsmul]
    rw [hxe]
    exact sum_mem fun s hs => nsmul_mem (AddSubmonoid.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hs))) _

end ChartPointData
end Desingularization.WeakFactorization.ToricPointConstruction
