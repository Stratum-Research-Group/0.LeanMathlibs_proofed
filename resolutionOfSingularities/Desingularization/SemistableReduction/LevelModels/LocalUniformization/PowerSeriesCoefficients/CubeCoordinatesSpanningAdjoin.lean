import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeLifting
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FractionIntermediateField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FamilyLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  exact isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A))

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)) := by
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

theorem isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {x : K} (h : IsUnitIn R x) : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i x) := by
  refine ⟨⟨x, h.1, rfl⟩, ?_, ⟨x⁻¹, h.2.2, map_inv₀ i x⟩⟩
  intro h0; exact h.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)

theorem dominates_comap (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'}
    (h : Dominates R' (R.map (i.restrictScalars vk.integer))) : Dominates (R'.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, ?_⟩
  rintro x ⟨hxR, hxU⟩
  refine ⟨h.1 ⟨x, hxR, rfl⟩, ?_⟩
  intro hU
  have h2 : i x ∈ nonunitsIn (R.map (i.restrictScalars vk.integer)) := by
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

def adjoinCubeCoordinates (i : K →ₐ[k] K') (A : Subalgebra vk.integer K) (g : K) (v : ι → K') (N : ι → ℕ) : Subalgebra vk.integer K' :=
  Algebra.adjoin vk.integer ((A.map (i.restrictScalars vk.integer) : Set K') ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a))

theorem cubeChartOfGenerator_eq_normalization (i : K →ₐ[k] K') (A : Subalgebra vk.integer K) (g : K) (v : ι → K') (N : ι → ℕ) :
    cubeChartOfGenerator i A g v N = GlobalPrincipalization.normalization (adjoinCubeCoordinates i A g v N) := rfl

theorem adjoinCubeCoordinates_eq_adjoin (i : K →ₐ[k] K') (A : Subalgebra vk.integer K) (g : K) (v : ι → K') (N : ι → ℕ) (T : Set K)
    (hT : Algebra.adjoin vk.integer T = A) :
    adjoinCubeCoordinates i A g v N = Algebra.adjoin vk.integer (i '' T ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) := by
  unfold adjoinCubeCoordinates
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

theorem adjoinCubeCoordinates_fg [Finite ι] (i : K →ₐ[k] K') (A : Subalgebra vk.integer K) (g : K) (v : ι → K') (N : ι → ℕ)
    (hA : A.FG) : (adjoinCubeCoordinates i A g v N).FG := by
  obtain ⟨T, hTf, hT⟩ := Subalgebra.fg_def.mp hA
  rw [Subalgebra.fg_def]
  exact ⟨_, ((hTf.image _).union (Set.finite_range _)).union (Set.finite_range _),
    (adjoinCubeCoordinates_eq_adjoin i A g v N T hT).symm⟩

def fractionSubalgebra (B : Subalgebra vk.integer K') : Subalgebra k K' := (fractionIntermediateField B).toSubalgebra

theorem inv_mem_fractionSubalgebra (B : Subalgebra vk.integer K') {x : K'} (hx : x ∈ fractionSubalgebra B) : x⁻¹ ∈ fractionSubalgebra B := (fractionIntermediateField B).inv_mem hx

theorem isFractionSubalgebra_adjoinCubeCoordinates (i : K →ₐ[k] K') (A : Subalgebra vk.integer K) (g : K) (v : ι → K') (N : ι → ℕ)
    (hQ : IsCubeVariables i v N) (hA : IsFractionSubalgebra A) : IsFractionSubalgebra (adjoinCubeCoordinates i A g v N) := by
  intro x
  let F := (fractionSubalgebra (adjoinCubeCoordinates i A g v N)).toIntermediateField (fun y hy => inv_mem_fractionSubalgebra _ hy)
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨z, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hA z
      refine ⟨i p, Algebra.subset_adjoin (Or.inl (Or.inl ⟨p, hp, rfl⟩)), i q,
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)), ?_, by rw [map_div₀]⟩
      intro h0; exact hq0 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)
    · exact ⟨v a, Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩)), 1, (adjoinCubeCoordinates i A g v N).one_mem, one_ne_zero,
        by rw [div_one]⟩
  rw [hQ.2.2] at hle
  exact hle (IntermediateField.mem_top (x := x))

theorem adjoin_range_union_range_eq_top (i : K →ₐ[k] K') (A : Subalgebra vk.integer K) (v : ι → K') (N : ι → ℕ)
    (hQ : IsCubeVariables i v N) (hA : IsFractionSubalgebra A) :
    IntermediateField.adjoin k (Set.range (fun a : A => i a) ∪ Set.range v) = ⊤ := by
  rw [eq_top_iff, ← hQ.2.2, IntermediateField.adjoin_le_iff]
  rintro y (⟨z, rfl⟩ | ⟨a, rfl⟩)
  · obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hA z
    rw [map_div₀]
    exact div_mem (IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨p, hp⟩, rfl⟩))
      (IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨q, hq⟩, rfl⟩))
  · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FamilyLiftsToCube
