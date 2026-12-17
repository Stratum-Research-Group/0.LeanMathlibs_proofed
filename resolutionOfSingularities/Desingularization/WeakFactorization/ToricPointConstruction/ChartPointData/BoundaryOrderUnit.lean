import Desingularization.WeakFactorization.ToricPointConstruction.ChartPointData.OrderUnit
import Desingularization.SemistableReduction.SeriesFamilies.DominationRadical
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

theorem boundary_nonempty (hall : ∀ l : ℤ, ∃ m ∈ D.chart.invertedCone D.invertedIndices, D.chart.weight m = l) :
    ∃ b, b ∈ D.chart.boundaryExponentsOff (D.chart.invertedCone D.invertedIndices) D.invertedIndices := by
  classical
  obtain ⟨m, hm, hw⟩ := hall (-D.chart.weight (1 : Fin D.chart.dim → ℤ))
  have hadd : D.chart.weight ((1 : Fin D.chart.dim → ℤ) + m) = D.chart.weight (1 : Fin D.chart.dim → ℤ) + D.chart.weight m :=
    map_add D.chart.weightHom _ _
  have hm' : ∀ j : Fin D.chart.dim, (j : ℕ) < D.chart.numPolynomialCoords → j ∉ D.invertedIndices → 0 ≤ m j := hm
  refine ⟨(1 : Fin D.chart.dim → ℤ) + m, show _ ∧ _ ∧ _ from ⟨?_, ?_, ?_⟩⟩
  · show ∀ j : Fin D.chart.dim, (j : ℕ) < D.chart.numPolynomialCoords → j ∉ D.invertedIndices → 0 ≤ ((1 : Fin D.chart.dim → ℤ) + m) j
    intro j hj hj'
    have := hm' j hj hj'
    simp only [Pi.add_apply, Pi.one_apply]
    omega
  · rw [hadd, hw]
    ring
  · intro i hi hi'
    have := hm' i (lt_of_lt_of_le hi D.chart.numBoundaryCoords_le) hi'
    simp only [Pi.add_apply, Pi.one_apply]
    omega

theorem projection_mem_boundary (H : D.Hypotheses) {b : Fin D.chart.dim → ℤ} (hb : b ∈ D.chart.boundaryExponentsOff (D.chart.invertedCone D.invertedIndices) D.invertedIndices) :
    D.projection b ∈ D.chart.boundaryExponentsOff (D.chart.invertedCone D.invertedIndices) D.invertedIndices := by
  classical
  obtain ⟨hbC, hbw, hbpos⟩ := hb
  have hbC' : ∀ j : Fin D.chart.dim, (j : ℕ) < D.chart.numPolynomialCoords → j ∉ D.invertedIndices → 0 ≤ b j := hbC
  obtain ⟨hpC, hpw⟩ := projection_mem_weightSlice H (show b ∈ D.weightSlice 0 from ⟨hbC, hbw⟩)
  refine show _ ∧ _ ∧ _ from ⟨hpC, hpw, ?_⟩
  intro i hi hi'
  have hipc : (i : ℕ) < D.chart.numPolynomialCoords := lt_of_lt_of_le hi D.chart.numBoundaryCoords_le
  have key : ∀ j ∈ D.freeIndices, (b j • D.unitVector j) i ≤ 0 := by
    intro j hj
    obtain ⟨hjv, -⟩ := (mem_freeIndices D).1 hj
    obtain ⟨hjv1, hjv2⟩ := hjv
    have hjI := not_mem_invertedIndices_of_mem_freeIndices H hj
    have hbj : 0 ≤ b j := hbC' j hjv2 hjI
    have hij : i ≠ j := by
      rintro rfl
      omega
    obtain ⟨hlev, hsh, hnsh, -⟩ := H.shift_spec j ⟨hjv1, hjv2⟩
    have hs0 : D.shift j i = 0 := unit_coord_eq_zero hsh hnsh hipc hi'
    obtain ⟨hgC, -⟩ := H.generator_mem _ hlev
    have hgC' : ∀ j' : Fin D.chart.dim, (j' : ℕ) < D.chart.numPolynomialCoords → j' ∉ D.invertedIndices →
        0 ≤ D.generator (D.level j) j' := hgC
    have hg : 0 ≤ D.generator (D.level j) i := hgC' i hipc hi'
    have hu : D.unitVector j i ≤ 0 := by
      simp only [unitVector, Pi.sub_apply, Pi.single_apply, if_neg hij, hs0]
      omega
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hbj hu
  have hsum : (∑ j ∈ D.freeIndices, b j • D.unitVector j) i ≤ 0 := by
    rw [Finset.sum_apply]
    exact Finset.sum_nonpos key
  have hpos : 0 < b i := hbpos i hi hi'
  rw [projection_apply, Pi.sub_apply]
  omega

theorem sub_sumOfGenerators_mem_generatedMonoid {m : Fin D.chart.dim → ℤ} (hm : m ∈ D.chart.weightProductExponents (D.chart.invertedCone D.invertedIndices) D.levels) :
    m - D.sumOfGenerators ∈ D.generatedMonoid := by
  obtain ⟨g, hg, rfl⟩ := hm
  have e : (∑ l ∈ D.levels, g l) - D.sumOfGenerators = ∑ l ∈ D.levels, (g l - D.generator l) := by
    unfold sumOfGenerators
    rw [Finset.sum_sub_distrib]
  rw [e]
  exact AddSubmonoid.sum_mem _ fun l hl =>
    generatorSet_subset_generatedMonoid (sub_generator_mem_generatorSet hl (show _ ∧ _ from hg l hl))

theorem exists_order_unit_radical_eq (H : D.Hypotheses) (hsum : ∑ l ∈ D.levels, l = 0) (hall : ∀ l : ℤ, ∃ m ∈ D.chart.invertedCone D.invertedIndices, D.chart.weight m = l) :
    ∃ a₀ ∈ D.reducedMonoid, (∀ a ∈ D.reducedMonoid, ∃ N : ℕ, N • a₀ - a ∈ D.reducedMonoid) ∧
      _root_.Desingularization.LogRegularModels.radical D.point (_root_.Desingularization.LogRegularModels.spanIn D.point (D.chart.monomial '' D.chart.boundaryWeightProductExponentsOff (D.chart.invertedCone D.invertedIndices) D.invertedIndices D.levels)) = _root_.Desingularization.LogRegularModels.radical D.point {D.chart.monomial a₀} := by
  classical
  obtain ⟨b, hb⟩ := boundary_nonempty hall
  obtain ⟨b', hb', hb'F⟩ : ∃ b', b' ∈ D.chart.boundaryExponentsOff (D.chart.invertedCone D.invertedIndices) D.invertedIndices ∧
      ∀ j ∈ D.freeIndices, b' j = 0 :=
    ⟨D.projection b, projection_mem_boundary H hb, fun j hj => projection_apply_freeIndex H b hj⟩
  have ha₀ : b' + D.sumOfGenerators ∈ D.reducedMonoid := boundary_add_sumOfGenerators_mem H hsum hb' hb'F
  refine ⟨b' + D.sumOfGenerators, ha₀, exists_order_unit H hsum hb' hb'F, ?_⟩
  have hSW : D.sumOfGenerators ∈ D.chart.weightProductExponents (D.chart.invertedCone D.invertedIndices) D.levels :=
    ⟨D.generator, fun l hl => show _ ∧ _ from H.generator_mem l hl, rfl⟩
  have ha₀B : b' + D.sumOfGenerators ∈ D.chart.boundaryWeightProductExponentsOff (D.chart.invertedCone D.invertedIndices)
      D.invertedIndices D.levels := ⟨b', hb', D.sumOfGenerators, hSW, rfl⟩
  have key : ∀ m ∈ D.chart.boundaryWeightProductExponentsOff (D.chart.invertedCone D.invertedIndices) D.invertedIndices D.levels,
      m ∈ D.localizedMonoid ∧ ∃ N : ℕ, N • m - (b' + D.sumOfGenerators) ∈ D.localizedMonoid := by
    rintro m ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    have hp₁ := projection_mem_boundary H hm₁
    have hp₁F : ∀ j ∈ D.freeIndices, D.projection m₁ j = 0 := fun j hj => projection_apply_freeIndex H m₁ hj
    have ha₁ := boundary_add_sumOfGenerators_mem H hsum hp₁ hp₁F
    obtain ⟨hm₁C, -, -⟩ := hm₁
    have hm₁C' : ∀ j : Fin D.chart.dim, (j : ℕ) < D.chart.numPolynomialCoords → j ∉ D.invertedIndices → 0 ≤ m₁ j := hm₁C
    have hdiff : m₁ + m₂ - (D.projection m₁ + D.sumOfGenerators) ∈ D.generatedMonoid := by
      have e : m₁ + m₂ - (D.projection m₁ + D.sumOfGenerators) =
          (∑ j ∈ D.freeIndices, m₁ j • D.unitVector j) + (m₂ - D.sumOfGenerators) := by
        rw [projection_apply]
        abel
      rw [e]
      refine D.generatedMonoid.add_mem (sum_unitVector_mem_generatedMonoid H m₁ fun j hj => ?_)
        (sub_sumOfGenerators_mem_generatedMonoid hm₂)
      obtain ⟨hjv, -⟩ := (mem_freeIndices D).1 hj
      obtain ⟨-, hjv2⟩ := hjv
      exact hm₁C' j hjv2 (not_mem_invertedIndices_of_mem_freeIndices H hj)
    have hdiffL := generatedMonoid_le_localizedMonoid hdiff
    have ha₁L := reducedMonoid_le_localizedMonoid ha₁
    obtain ⟨N, hN⟩ := exists_order_unit H hsum hp₁ hp₁F _ ha₀
    refine ⟨?_, N, ?_⟩
    · have h := D.localizedMonoid.add_mem hdiffL ha₁L
      rwa [sub_add_cancel] at h
    · have h := D.localizedMonoid.add_mem (D.localizedMonoid.nsmul_mem hdiffL N) (reducedMonoid_le_localizedMonoid hN)
      convert h using 1
      rw [smul_sub]
      abel
  have ha₀P : D.chart.monomial (b' + D.sumOfGenerators) ∈ D.point :=
    monomial_mem_of_mem_localizedMonoid H (reducedMonoid_le_localizedMonoid ha₀)
  ext f
  simp only [_root_.Desingularization.LogRegularModels.radical, _root_.Desingularization.LogRegularModels.spanIn,
    SetLike.mem_coe, Submodule.span_eq]
  constructor
  · rintro ⟨hf, n, hn⟩
    refine ⟨hf, ?_⟩
    let I : Ideal D.point := Ideal.span {x | (x : K) ∈ D.chart.monomial '' D.chart.boundaryWeightProductExponentsOff
      (D.chart.invertedCone D.invertedIndices) D.invertedIndices D.levels}
    let a : D.point := ⟨D.chart.monomial (b' + D.sumOfGenerators), ha₀P⟩
    have hgen : I ≤ (Ideal.span {a}).radical := by
      rw [Ideal.span_le]
      rintro x ⟨m, hm, hmx⟩
      obtain ⟨-, N, hN⟩ := key m hm
      show ∃ n : ℕ, x ^ n ∈ Ideal.span {a}
      refine ⟨N, Ideal.mem_span_singleton'.2 ⟨⟨D.chart.monomial (N • m - (b' + D.sumOfGenerators)),
        monomial_mem_of_mem_localizedMonoid H hN⟩, ?_⟩⟩
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, a, ← hmx]
      rw [← FreeFactorSplitting.monomial_nsmul, ← FreeFactorSplitting.monomial_add, sub_add_cancel]
    have hspan : ∀ y ∈ Submodule.span D.point (D.chart.monomial '' D.chart.boundaryWeightProductExponentsOff
        (D.chart.invertedCone D.invertedIndices) D.invertedIndices D.levels), ∃ h : y ∈ D.point, (⟨y, h⟩ : D.point) ∈ I := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨m, hm, rfl⟩ := hx
        exact ⟨monomial_mem_of_mem_localizedMonoid H (key m hm).1, Ideal.subset_span ⟨m, hm, rfl⟩⟩
      | zero => exact ⟨D.point.zero_mem, I.zero_mem⟩
      | add x y _ _ hx hy =>
        obtain ⟨hx1, hx2⟩ := hx
        obtain ⟨hy1, hy2⟩ := hy
        exact ⟨D.point.add_mem hx1 hy1, I.add_mem hx2 hy2⟩
      | smul r x _ hx =>
        obtain ⟨hx1, hx2⟩ := hx
        have e : r • x = (r : K) * x := rfl
        have hmem : r • x ∈ D.point := by
          rw [e]
          exact D.point.mul_mem r.2 hx1
        refine ⟨hmem, ?_⟩
        have h2 : (⟨r • x, hmem⟩ : D.point) = r * ⟨x, hx1⟩ := Subtype.ext e
        rw [h2]
        exact I.mul_mem_left r hx2
    obtain ⟨h, hI⟩ := hspan _ hn
    have hfn : (⟨f, hf⟩ : D.point) ^ n ∈ I := by
      have e : (⟨f, hf⟩ : D.point) ^ n = ⟨f ^ n, h⟩ := Subtype.ext (by simp)
      rw [e]
      exact hI
    obtain ⟨M, hM⟩ := hgen hfn
    rw [← pow_mul, Ideal.mem_span_singleton'] at hM
    obtain ⟨c, hc⟩ := hM
    refine ⟨n * M, Submodule.mem_span_singleton.2 ⟨c, ?_⟩⟩
    have hc' := congrArg Subtype.val hc
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, a] at hc'
    rw [← hc']
    rfl
  · rintro ⟨hf, n, hn⟩
    exact ⟨hf, n, Submodule.span_mono (Set.singleton_subset_iff.2
      (show D.chart.monomial (b' + D.sumOfGenerators) ∈ D.chart.monomial '' _ from ⟨_, ha₀B, rfl⟩)) hn⟩

end ChartPointData
end Desingularization.WeakFactorization.ToricPointConstruction
