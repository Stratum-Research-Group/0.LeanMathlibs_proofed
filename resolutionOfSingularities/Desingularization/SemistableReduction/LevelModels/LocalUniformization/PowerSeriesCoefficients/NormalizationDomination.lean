import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeChartsOverPrincipalChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem normalization_le_of_isNormal (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (h : A ≤ R) (hR : CommutativeAlgebra.IsNormal R) :
    GlobalPrincipalization.normalization A ≤ R := by
  unfold GlobalPrincipalization.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  change IsIntegral A x at hx
  apply hR
  rw [hB.normal_val] at hx ⊢
  intro O hO hRO
  exact hx O hO (le_trans h hRO)

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  exact isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A))

theorem normalization_mono (hB : SpecLocalizationProperties vk) {A A' : Subalgebra vk.integer K} (h : A ≤ A') :
    GlobalPrincipalization.normalization A ≤ GlobalPrincipalization.normalization A' := by
  unfold GlobalPrincipalization.normalization
  apply Algebra.adjoin_mono
  intro x hx
  change IsIntegral A x at hx
  change IsIntegral A' x
  rw [hB.normal_val] at hx ⊢
  intro O hO hRO
  exact hx O hO (le_trans h hRO)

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

theorem isUnitIn_comap_of_isUnitIn (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {x : K} (h : IsUnitIn R' (i x)) :
    IsUnitIn (R'.comap (i.restrictScalars vk.integer)) x := by
  refine ⟨h.1, ?_, ?_⟩
  · intro h0; apply h.2.1; simp [h0]
  · show i x⁻¹ ∈ R'; rw [map_inv₀]; exact h.2.2

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'}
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

theorem dominates_map_of_dominates_comap (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'}
    (h : Dominates (R'.comap (i.restrictScalars vk.integer)) R) : Dominates R' (R.map (i.restrictScalars vk.integer)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact h.1 hx
  · rintro _ ⟨⟨x, hx, rfl⟩, hxU⟩
    refine ⟨h.1 hx, ?_⟩
    intro hU
    have hn : x ∈ nonunitsIn R := ⟨hx, fun hu => hxU (isUnitIn_map i hu)⟩
    exact (h.2 hn).2 (isUnitIn_comap_of_isUnitIn i hU)

theorem mem_idealPow_iff_of_eq_span {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {g : K} (h : π R = span R {g}) (n : ℕ) (f : K) :
    f ∈ idealPow π n R ↔ ∃ r ∈ R, f = r * g ^ n := by
  unfold idealPow
  rw [h]
  unfold span
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]
  show f ∈ Submodule.span R {g ^ n} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem cubeChart_eq_cubeChartOfGenerator {ι : Type} (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (π : IdealSheaf vk K) (v : ι → K') (N : ι → ℕ) (g : K)
    (h : π R = span R {g}) : cubeChart i R π v N = cubeChartOfGenerator i R g v N := by
  unfold cubeChart cubeChartOfGenerator
  congr 1
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x ((hx | hx) | hx)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
    · simp only [Set.mem_iUnion, Set.mem_image] at hx
      obtain ⟨a, f, hf, rfl⟩ := hx
      obtain ⟨r, hr, rfl⟩ := (mem_idealPow_iff_of_eq_span h (N a) f).mp hf
      have e : i (r * g ^ N a) / v a = i r * (i g ^ N a / v a) := by
        rw [map_mul, map_pow, mul_div_assoc]
      rw [e]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨r, hr, rfl⟩)))
        (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  · rw [Algebra.adjoin_le_iff]
    rintro x ((hx | hx) | hx)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
    · obtain ⟨a, rfl⟩ := hx
      apply Algebra.subset_adjoin
      right
      simp only [Set.mem_iUnion, Set.mem_image]
      refine ⟨a, g ^ N a, (mem_idealPow_iff_of_eq_span h (N a) _).mpr ⟨1, R.one_mem, by ring⟩, by rw [map_pow]⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeChartsOverPrincipalChart
