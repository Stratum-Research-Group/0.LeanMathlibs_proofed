import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePointLiesOverUniquePoint
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_map_iff (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (f : K) : i f ∈ R.map (i.restrictScalars vk.integer) ↔ f ∈ R := by
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [i.toRingHom.injective h] at hy
  · intro h
    exact ⟨f, h, rfl⟩

theorem isUnitIn_map_iff (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (f : K) : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i f) ↔ IsUnitIn R f := by
  unfold IsUnitIn
  rw [mem_map_iff, ← map_inv₀, mem_map_iff, map_ne_zero]

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') (R' : Subalgebra vk.integer K') (f : K) : IsUnitIn (R'.comap (i.restrictScalars vk.integer)) f ↔ IsUnitIn R' (i f) := by
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, AlgHom.coe_restrictScalars', map_inv₀, map_ne_zero]

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} (h : CommutativeAlgebra.IsLocalSubalgebra R') : CommutativeAlgebra.IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · exact Or.inl ((isUnitIn_comap_iff i R' x).2 h1)
  · right
    rw [isUnitIn_comap_iff, map_sub, map_one]
    exact h1

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K} (h : Dominates R' (R.map (i.restrictScalars vk.integer))) :
    Dominates (R'.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun x hx => h.1 ((mem_map_iff i R x).2 hx), fun f hf => ?_⟩
  have h2 : i f ∈ nonunitsIn R' := h.2 ⟨(mem_map_iff i R f).2 hf.1, fun hu => hf.2 ((isUnitIn_map_iff i R f).1 hu)⟩
  exact ⟨h2.1, fun hu => h2.2 ((isUnitIn_comap_iff i R' f).1 hu)⟩

theorem eq_of_dominates_of_dominates (hV : VarietyProperties vk) (i : K →ₐ[k] K') {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R R₁ : Subalgebra vk.integer K} (hR : R ∈ X)
    (hR₁ : R₁ ∈ X) {R' : Subalgebra vk.integer K'} (hl : CommutativeAlgebra.IsLocalSubalgebra R') (h : Dominates R' (R.map (i.restrictScalars vk.integer)))
    (h₁ : Dominates R' (R₁.map (i.restrictScalars vk.integer))) : R₁ = R :=
  hV.dom_eq hX hR₁ hR (isLocalSubalgebra_comap i hl) (dominates_comap_of_dominates_map i h₁) (dominates_comap_of_dominates_map i h)

theorem pullbackIdeal_eq_span_image (hV : VarietyProperties vk) (i : K →ₐ[k] K') {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R : Subalgebra vk.integer K} (hR : R ∈ X)
    {R' : Subalgebra vk.integer K'} (hl : CommutativeAlgebra.IsLocalSubalgebra R') (h : Dominates R' (R.map (i.restrictScalars vk.integer))) (J : IdealSheaf vk K) :
    pullbackIdeal i X J R' = span R' (i '' J R) := by
  unfold pullbackIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨R₀, h0, hd, f, hf, rfl⟩
    obtain rfl := eq_of_dominates_of_dominates hV i hX hR h0 hl h hd
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, h, f, hf, rfl⟩

theorem idealPow_eq_span_pow {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {g : K} (h : π R = span R {g}) (n : ℕ) :
    idealPow π n R = span R {g ^ n} := by
  unfold idealPow
  rw [h]
  unfold span
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem idealSheaf_apply_subset (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {X : ModelSpace vk K} {π : IdealSheaf vk K} (hX : IsSeparatedVariety X) (hπ : IsCoherentIdealSheaf X π)
    {R : Subalgebra vk.integer K} (hR : R ∈ X) : π R ⊆ R := by
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A hA hAX
  rw [hS R hRA]
  have hAR : A ≤ R := ((hB.spec_iff).1 hRA).2.1
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun s hs => hAR (hSA hs)) (zero_mem _)
    (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun r x _ h => ?_) hx
  rw [Subalgebra.smul_def]
  exact mul_mem r.2 h

theorem le_normalization {L : Type u} [Field L] [Algebra k L] (A : Subalgebra vk.integer L) : A ≤ GlobalPrincipalization.normalization A := by
  intro x hx
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem cubeChart_eq_cubeChartOfGenerator (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (π : IdealSheaf vk K) {ι : Type} (v : ι → K') (N : ι → ℕ) (g : K)
    (hg : π R = span R {g}) : cubeChart i R π v N = cubeChartOfGenerator i R g v N := by
  unfold cubeChart cubeChartOfGenerator
  congr 1
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ((hx | ⟨a, rfl⟩) | hx)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))
    · obtain ⟨a, f, hf, rfl⟩ := Set.mem_iUnion.1 hx
      rw [idealPow_eq_span_pow hg] at hf
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
      have e : i (r • g ^ N a) / v a = i r * (i g ^ N a / v a) := by
        rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow]; ring
      show i (r • g ^ N a) / v a ∈ _
      rw [e]
      exact mul_mem (Algebra.subset_adjoin (Or.inl (Or.inl ((mem_map_iff i R r).2 r.2))))
        (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  · apply Algebra.adjoin_le
    rintro x ((hx | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))
    · refine Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2 ⟨a, g ^ N a, ?_, by simp only [map_pow]⟩))
      rw [idealPow_eq_span_pow hg]
      exact Submodule.subset_span (Set.mem_singleton _)

theorem coord_mem_and_ne_zero_of_mem_spec_cubeChartOfGenerator (hB : SpecLocalizationProperties vk) {ι : Type} (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (v : ι → K') (N : ι → ℕ) (g : K)
    (hgR : g ∈ R) (hind : AlgebraicIndependent i.fieldRange v) {R' : Subalgebra vk.integer K'}
    (hR' : R' ∈ spec (cubeChartOfGenerator i R g v N)) (a : ι) :
    v a ∈ R' ∧ v a ≠ 0 ∧ i g ^ N a / v a ∈ R' ∧ i g ∈ radical R' {v a} := by
  have hle : cubeChartOfGenerator i R g v N ≤ R' := ((hB.spec_iff).1 hR').2.1
  have hsub : ∀ x ∈ ((R.map (i.restrictScalars vk.integer) : Set K') ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)), x ∈ R' :=
    fun x hx => hle (le_normalization _ (Algebra.subset_adjoin hx))
  have h1 : v a ∈ R' := hsub _ (Or.inl (Or.inr ⟨a, rfl⟩))
  have h0 : v a ≠ 0 := hind.ne_zero a
  have h3 : i g ^ N a / v a ∈ R' := hsub _ (Or.inr ⟨a, rfl⟩)
  have hig : i g ∈ R' := hsub _ (Or.inl (Or.inl ((mem_map_iff i R g).2 hgR)))
  refine ⟨h1, h0, h3, hig, N a, ?_⟩
  refine Submodule.mem_span_singleton.2 ⟨⟨_, h3⟩, ?_⟩
  rw [Subalgebra.smul_def]
  exact div_mul_cancel₀ _ h0

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePointLiesOverUniquePoint
