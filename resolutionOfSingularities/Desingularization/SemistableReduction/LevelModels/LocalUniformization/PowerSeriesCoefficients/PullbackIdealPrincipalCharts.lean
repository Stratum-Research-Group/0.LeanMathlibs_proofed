import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalSubalgebraSpans
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeBlowupLiesOverBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem pullback_pullbackIdeal_eq_span_image (hCubePointOverUniquePoint : CubePointLiesOverUniquePoint vk) (hV : VarietyProperties vk) (i : K →ₐ[k] K') {ι : Type} [Fintype ι] {v : ι → K'}
    {N : ι → ℕ} {X : ModelSpace vk K} {π : IdealSheaf vk K} (hQV : IsCubeVariables i v N) (hX : IsSeparatedVariety X) (hπ : IsCoherentIdealSheaf X π)
    (hP : ∀ R ∈ X, IsPrincipalAt π R) {y' : Subalgebra vk.integer K'} (hloc : IsLocalSubalgebra (y'.comap (i.restrictScalars vk.integer)))
    {R₀ : Subalgebra vk.integer K} (hR₀ : R₀ ∈ X) {R' : Subalgebra vk.integer K'} (hR' : R' ∈ cubeModelSpace i X π v N)
    (hd : Dominates y' R') (hd0 : Dominates R' (R₀.map (i.restrictScalars vk.integer))) (J : IdealSheaf vk K) :
    pullback (cubeModelSpace i X π v N) (pullbackIdeal i X J) y' = span y' (i '' J R₀) := by
  apply Set.Subset.antisymm
  · apply span_subset_span_of_subset_span
    rintro f ⟨R'', hR'', hd'', hf⟩
    obtain ⟨R₁, hR₁, hd1, -, -, -, -, hpull, -, -⟩ := hCubePointOverUniquePoint i ι v N X π hQV hX hπ hP R'' hR''
    have he : R₁ = R₀ := hV.dom_eq hX hR₁ hR₀ hloc (dominates_comap_of_dominates_map i (dominates_trans hd'' hd1))
      (dominates_comap_of_dominates_map i (dominates_trans hd hd0))
    rw [hpull J, he] at hf
    exact span_mono_subalgebra hd''.1 _ hf
  · apply span_subset_span_of_subset_span
    rintro _ ⟨f, hf, rfl⟩
    exact subset_span y' _ ⟨R', hR', hd, subset_span R' _ ⟨R₀, hR₀, hd0, f, hf, rfl⟩⟩

theorem span_comap_eq_span_singleton_of_apply_mem_span (i : K →ₐ[k] K') {y' : Subalgebra vk.integer K'} {T : Set K} {t₀ : K} (ht₀ : t₀ ∈ T) (h0 : t₀ ≠ 0)
    (h : ∀ f ∈ T, i f ∈ span y' {i t₀}) : span (y'.comap (i.restrictScalars vk.integer)) T = span (y'.comap (i.restrictScalars vk.integer)) {t₀} := by
  have hi0 : i t₀ ≠ 0 := fun h' => h0 ((map_eq_zero_iff i i.toRingHom.injective).mp h')
  apply Set.Subset.antisymm
  · apply span_subset_span_of_subset_span
    intro f hf
    obtain ⟨c, hc, he⟩ := mem_span_singleton.1 (h f hf)
    refine mem_span_singleton.2 ⟨f / t₀, ?_, by rw [div_mul_cancel₀ _ h0]⟩
    show i (f / t₀) ∈ y'
    rw [map_div₀, he, mul_div_cancel_right₀ c hi0]
    exact hc
  · exact span_subset_span_of_subset_span (Set.singleton_subset_iff.2 (subset_span _ _ ht₀))

theorem exists_affineChart_eq_span_singleton_of_isPrincipalAt (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {X : ModelSpace vk K} {π : IdealSheaf vk K} (hX : IsSeparatedVariety X)
    (hπ : IsCoherentIdealSheaf X π) {R₀ : Subalgebra vk.integer K} (hR₀ : R₀ ∈ X) (hP : IsPrincipalAt π R₀) :
    ∃ (A₀ : Subalgebra vk.integer K) (g : K), GlobalPrincipalization.IsAffineChart A₀ ∧ spec A₀ ⊆ X ∧ R₀ ∈ spec A₀ ∧ g ∈ A₀ ∧ g ≠ 0 ∧
      ∀ R ∈ spec A₀, π R = span R {g} := by
  obtain ⟨A, hA, hR₀A, hAX⟩ := hV.pt hX hR₀
  obtain ⟨T, hTfin, hTA, ⟨f₁, hf₁T, hf₁0⟩, hπT⟩ := hπ A hA hAX
  obtain ⟨g₀, hg₀⟩ := hP
  have hloc : IsLocalSubalgebra R₀ := (hB.spec_iff.1 hR₀A).1
  have hT0 : span R₀ T = span R₀ {g₀} := (hπT R₀ hR₀A).symm.trans hg₀
  have hg₀0 : g₀ ≠ 0 := by
    rintro rfl
    have : f₁ ∈ span R₀ {(0 : K)} := hT0 ▸ subset_span R₀ T hf₁T
    obtain ⟨c, -, hc⟩ := mem_span_singleton.1 this
    exact hf₁0 (by rw [hc, mul_zero])
  obtain ⟨g, hgT, hg0, hTg⟩ := hB.gen_of_princ hloc hg₀0 hT0
  have hT'fin : ((fun t => t / g) '' T).Finite := hTfin.image _
  have hT'R : (fun t => t / g) '' T ⊆ R₀ := by
    rintro _ ⟨t, ht, rfl⟩
    have : t ∈ span R₀ {g} := hTg ▸ subset_span R₀ T ht
    obtain ⟨c, hc, he⟩ := mem_span_singleton.1 this
    show t / g ∈ R₀
    rw [he, mul_div_cancel_right₀ _ hg0]; exact hc
  obtain ⟨f, hfA, hfu, hT'⟩ := hB.spread hR₀A hT'fin hT'R
  have hf0 : f ≠ 0 := hfu.2.1
  obtain ⟨hA₀, hspec⟩ := hB.away_chart hA hfA hf0
  refine ⟨away A f, g, hA₀, ?_, ?_, Algebra.subset_adjoin (Or.inl (hTA hgT)), hg0, ?_⟩
  · rw [hspec]; rintro R ⟨hR, -⟩; exact hAX hR
  · rw [hspec]; exact ⟨hR₀A, hfu⟩
  · intro R hR
    have hRA : R ∈ spec A := by rw [hspec] at hR; exact hR.1
    rw [hπT R hRA]
    apply Set.Subset.antisymm
    · apply span_subset_span_of_subset_span
      intro t ht
      exact mem_span_singleton.2 ⟨t / g, le_of_mem_spec hB hR (hT' ⟨t, ht, rfl⟩), by rw [div_mul_cancel₀ _ hg0]⟩
    · exact span_subset_span_of_subset_span (Set.singleton_subset_iff.2 (subset_span _ _ hgT))

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeBlowupLiesOverBlowup
