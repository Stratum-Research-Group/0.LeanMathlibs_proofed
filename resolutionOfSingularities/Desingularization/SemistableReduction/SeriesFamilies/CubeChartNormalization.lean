import Desingularization.SemistableReduction.SeriesFamilies.CubeChartDefs
import Desingularization.SemistableReduction.LogChartAlgebra.DvrPointsAndTubeTopology
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeChartsOverPrincipalChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem normalize_le_of_isNormal (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (h : A ≤ R) (hR : BirationalAlgebra.IsNormal R) :
    Desingularization.LogRegularModels.normalization A ≤ R := by
  unfold Desingularization.LogRegularModels.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  change IsIntegral A x at hx
  apply hR
  rw [hB.normal_val] at hx ⊢
  intro O hO hRO
  exact hx O hO (le_trans h hRO)

theorem le_normalize (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  exact isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A))

theorem normalize_mono (hB : SubalgebraSpectrumProperties k) {A A' : Subalgebra k K} (h : A ≤ A') :
    Desingularization.LogRegularModels.normalization A ≤ Desingularization.LogRegularModels.normalization A' := by
  unfold Desingularization.LogRegularModels.normalization
  apply Algebra.adjoin_mono
  intro x hx
  change IsIntegral A x at hx
  change IsIntegral A' x
  rw [hB.normal_val] at hx ⊢
  intro O hO hRO
  exact hx O hO (le_trans h hRO)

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

theorem isUnit_map (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} (h : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn (R.map i) (i x) := by
  refine ⟨⟨x, h.1, rfl⟩, ?_, ⟨x⁻¹, h.2.2, map_inv₀ i x⟩⟩
  intro h0; exact h.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)

theorem isUnit_comap_of_isUnit_apply (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} (h : Desingularization.LogRegularModels.IsUnitIn R' (i x)) :
    Desingularization.LogRegularModels.IsUnitIn (R'.comap i) x := by
  refine ⟨h.1, ?_, ?_⟩
  · intro h0; apply h.2.1; simp [h0]
  · show i x⁻¹ ∈ R'; rw [map_inv₀]; exact h.2.2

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

theorem dominates_map_of_dominates_comap (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'}
    (h : Desingularization.LogRegularModels.Dominates (R'.comap i) R) : Desingularization.LogRegularModels.Dominates R' (R.map i) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact h.1 hx
  · rintro _ ⟨⟨x, hx, rfl⟩, hxU⟩
    refine ⟨h.1 hx, ?_⟩
    intro hU
    have hn : x ∈ Desingularization.LogRegularModels.nonUnits R := ⟨hx, fun hu => hxU (isUnit_map i hu)⟩
    exact (h.2 hn).2 (isUnit_comap_of_isUnit_apply i hU)

theorem mem_powIdeal_iff {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {g : K} (h : π R = Desingularization.LogRegularModels.spanIn R {g}) (n : ℕ) (f : K) :
    f ∈ powIdeal π n R ↔ ∃ r ∈ R, f = r * g ^ n := by
  unfold powIdeal
  rw [h]
  unfold Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]
  show f ∈ Submodule.span R {g ^ n} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem cubeChart_eq_cubeChartOfGenerator {ι : Type} (i : K →ₐ[k] K') (R : Subalgebra k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (v : ι → K') (N : ι → ℕ) (g : K)
    (h : π R = Desingularization.LogRegularModels.spanIn R {g}) : cubeChart i R π v N = cubeChartOfGenerator i R g v N := by
  unfold cubeChart cubeChartOfGenerator
  congr 1
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x ((hx | hx) | hx)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
    · simp only [Set.mem_iUnion, Set.mem_image] at hx
      obtain ⟨a, f, hf, rfl⟩ := hx
      obtain ⟨r, hr, rfl⟩ := (mem_powIdeal_iff h (N a) f).mp hf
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
      refine ⟨a, g ^ N a, (mem_powIdeal_iff h (N a) _).mpr ⟨1, R.one_mem, by ring⟩, by rw [map_pow]⟩

end Desingularization.SemistableReduction.BallFamilies.CubeChartsOverPrincipalChart
