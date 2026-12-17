import Desingularization.SemistableReduction.SeriesFamilies.CubeChartNormalization
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeChartsOverPrincipalChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

def adjoinVarsAndPowDivVars (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) : Subalgebra k K' :=
  Algebra.adjoin k ((A.map i : Set K') ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a))

theorem cubeChartOfGenerator_eq_normalize (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) :
    cubeChartOfGenerator i A g v N = Desingularization.LogRegularModels.normalization (adjoinVarsAndPowDivVars i A g v N) := rfl

theorem adjoinVarsAndPowDivVars_eq_adjoin_of_adjoin_eq (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) (T : Set K)
    (hT : Algebra.adjoin k T = A) :
    adjoinVarsAndPowDivVars i A g v N = Algebra.adjoin k (i '' T ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) := by
  unfold adjoinVarsAndPowDivVars
  rw [← hT, AlgHom.map_adjoin]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x ((hx | hx) | hx)
    · exact Algebra.adjoin_mono (fun y hy => Or.inl (Or.inl hy)) hx
    · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
    · exact Algebra.subset_adjoin (Or.inr hx)
  · apply Algebra.adjoin_mono
    rintro x ((hx | hx) | hx)
    · exact Or.inl (Or.inl (Algebra.subset_adjoin hx))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx

theorem adjoinVarsAndPowDivVars_fg [Finite ι] (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ)
    (hA : A.FG) : (adjoinVarsAndPowDivVars i A g v N).FG := by
  obtain ⟨T, hTf, hT⟩ := Subalgebra.fg_def.mp hA
  rw [Subalgebra.fg_def]
  exact ⟨_, ((hTf.image _).union (Set.finite_range _)).union (Set.finite_range _),
    (adjoinVarsAndPowDivVars_eq_adjoin_of_adjoin_eq i A g v N T hT).symm⟩

def fractionSubalgebra (B : Subalgebra k K') : Subalgebra k K' where
  carrier := {x | ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, B.mul_mem ha hc, b * d, B.mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * d + b * c, B.add_mem (B.mul_mem ha hd) (B.mul_mem hb hc), b * d, B.mul_mem hb hd,
      mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
  algebraMap_mem' := by
    intro c
    exact ⟨algebraMap k K' c, B.algebraMap_mem c, 1, B.one_mem, one_ne_zero, by rw [div_one]⟩

theorem inv_mem_fractionSubalgebra (B : Subalgebra k K') {x : K'} (hx : x ∈ fractionSubalgebra B) : x⁻¹ ∈ fractionSubalgebra B := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
  by_cases ha0 : a = 0
  · exact ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp [ha0]⟩
  · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩

theorem spansFractionField_adjoinVarsAndPowDivVars (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ)
    (hQ : IsCubeVariables i v N) (hA : SpansFractionField A) : SpansFractionField (adjoinVarsAndPowDivVars i A g v N) := by
  intro x
  let F := (fractionSubalgebra (adjoinVarsAndPowDivVars i A g v N)).toIntermediateField (fun y hy => inv_mem_fractionSubalgebra _ hy)
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨z, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hA z
      refine ⟨i p, Algebra.subset_adjoin (Or.inl (Or.inl ⟨p, hp, rfl⟩)), i q,
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)), ?_, by rw [map_div₀]⟩
      intro h0; exact hq0 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)
    · exact ⟨v a, Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩)), 1, (adjoinVarsAndPowDivVars i A g v N).one_mem, one_ne_zero,
        by rw [div_one]⟩
  rw [hQ.2.2] at hle
  exact hle (IntermediateField.mem_top (x := x))

end Desingularization.SemistableReduction.BallFamilies.CubeChartsOverPrincipalChart
