import Desingularization.SemistableReduction.SeriesFamilies.CubeLiftDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem le_normalize (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  exact isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A))

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · left
    refine ⟨hx, ?_, ?_⟩
    · intro h0; apply h1.2.1; simp [h0]
    · show i x⁻¹ ∈ R'; rw [map_inv₀]; exact h1.2.2
  · right
    refine ⟨?_, ?_, ?_⟩
    · show i (1 - x) ∈ R'; rw [map_sub, map_one]; exact h1.1
    · intro h0; apply h1.2.1; rw [← map_one i, ← map_sub, h0, map_zero]
    · show i (1 - x)⁻¹ ∈ R'; rw [map_inv₀, map_sub, map_one]; exact h1.2.2

theorem isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} (h : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn (R.map i) (i x) := by
  refine ⟨⟨x, h.1, rfl⟩, ?_, ⟨x⁻¹, h.2.2, map_inv₀ i x⟩⟩
  intro h0; exact h.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'}
    (h : Desingularization.LogRegularModels.Dominates R' (R.map i)) : Desingularization.LogRegularModels.Dominates (R'.comap i) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, ?_⟩
  rintro x ⟨hxR, hxU⟩
  refine ⟨h.1 ⟨x, hxR, rfl⟩, ?_⟩
  intro hU
  have h2 : i x ∈ Desingularization.LogRegularModels.nonUnits (R.map i) := by
    refine ⟨⟨x, hxR, rfl⟩, ?_⟩
    rintro ⟨_, hx0, ⟨y, hy, hyx⟩⟩
    apply hxU
    refine ⟨hxR, ?_, ?_⟩
    · intro h0; apply hx0; simp [h0]
    · have : y = x⁻¹ := by
        apply i.toRingHom.injective
        show i y = i x⁻¹
        rw [map_inv₀]; exact hyx
      rw [← this]; exact hy
  exact (h.2 h2).2 ⟨hU.1, by intro h0; apply hU.2.1; exact (map_eq_zero_iff i i.toRingHom.injective).mp h0,
    by rw [← map_inv₀]; exact hU.2.2⟩

variable {ι : Type}

def adjoinVarsAndPowDivVars (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) : Subalgebra k K' :=
  Algebra.adjoin k ((A.map i : Set K') ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a))

theorem cubeChartOfGenerator_eq_normalize (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) :
    cubeChartOfGenerator i A g v N = Desingularization.LogRegularModels.normalization (adjoinVarsAndPowDivVars i A g v N) := rfl

theorem adjoinVarsAndPowDivVars_eq_adjoin_image (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) (T : Set K)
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
    (adjoinVarsAndPowDivVars_eq_adjoin_image i A g v N T hT).symm⟩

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

theorem adjoin_image_union_range_eq_top (i : K →ₐ[k] K') (A : Subalgebra k K) (v : ι → K') (N : ι → ℕ)
    (hQ : IsCubeVariables i v N) (hA : SpansFractionField A) :
    IntermediateField.adjoin k (Set.range (fun a : A => i a) ∪ Set.range v) = ⊤ := by
  rw [eq_top_iff, ← hQ.2.2, IntermediateField.adjoin_le_iff]
  rintro y (⟨z, rfl⟩ | ⟨a, rfl⟩)
  · obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hA z
    rw [map_div₀]
    exact div_mem (IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨p, hp⟩, rfl⟩))
      (IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨q, hq⟩, rfl⟩))
  · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩)

end Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts
