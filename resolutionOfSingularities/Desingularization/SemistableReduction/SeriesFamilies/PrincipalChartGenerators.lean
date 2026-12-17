import Desingularization.SemistableReduction.SeriesFamilies.NormalizationDomination
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeBlowupLiesOverBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem pullAlong_cubeExtensionSpace_eq_spanIn_image (hCubePointOverUniquePoint : CubePointLiesOverUniquePoint k) (hV : NormalVarietyProperties k) (i : K →ₐ[k] K') {ι : Type} [Fintype ι] {v : ι → K'}
    {N : ι → ℕ} {X : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} (hQV : IsCubeVariables i v N) (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π)
    (hP : ∀ R ∈ X, IsPrincipalAt π R) {y' : Subalgebra k K'} (hloc : IsLocalSubalgebra (y'.comap i))
    {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X) {R' : Subalgebra k K'} (hR' : R' ∈ cubeExtensionSpace i X π v N)
    (hd : Desingularization.LogRegularModels.Dominates y' R') (hd0 : Desingularization.LogRegularModels.Dominates R' (R₀.map i)) (J : Desingularization.LogRegularModels.IdealSheaf k K) :
    Desingularization.LogRegularModels.pullback (cubeExtensionSpace i X π v N) (pullAlong i X J) y' = Desingularization.LogRegularModels.spanIn y' (i '' J R₀) := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset
    rintro f ⟨R'', hR'', hd'', hf⟩
    obtain ⟨R₁, hR₁, hd1, -, -, -, -, hpull, -, -⟩ := hCubePointOverUniquePoint i ι v N X π hQV hX hπ hP R'' hR''
    have he : R₁ = R₀ := hV.dom_eq hX hR₁ hR₀ hloc (dominates_comap_of_dominates_map i (dominates_trans hd'' hd1))
      (dominates_comap_of_dominates_map i (dominates_trans hd hd0))
    rw [hpull J, he] at hf
    exact spanIn_subset_spanIn_of_le hd''.1 _ hf
  · apply spanIn_subset_of_subset
    rintro _ ⟨f, hf, rfl⟩
    exact subset_spanIn y' _ ⟨R', hR', hd, subset_spanIn R' _ ⟨R₀, hR₀, hd0, f, hf, rfl⟩⟩

theorem spanIn_comap_eq_spanIn_singleton_of_map_mem (i : K →ₐ[k] K') {y' : Subalgebra k K'} {T : Set K} {t₀ : K} (ht₀ : t₀ ∈ T) (h0 : t₀ ≠ 0)
    (h : ∀ f ∈ T, i f ∈ Desingularization.LogRegularModels.spanIn y' {i t₀}) : Desingularization.LogRegularModels.spanIn (y'.comap i) T = Desingularization.LogRegularModels.spanIn (y'.comap i) {t₀} := by
  have hi0 : i t₀ ≠ 0 := fun h' => h0 ((map_eq_zero_iff i i.toRingHom.injective).mp h')
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset
    intro f hf
    obtain ⟨c, hc, he⟩ := mem_spanIn_singleton.1 (h f hf)
    refine mem_spanIn_singleton.2 ⟨f / t₀, ?_, by rw [div_mul_cancel₀ _ h0]⟩
    show i (f / t₀) ∈ y'
    rw [map_div₀, he, mul_div_cancel_right₀ c hi0]
    exact hc
  · exact spanIn_subset_of_subset (Set.singleton_subset_iff.2 (subset_spanIn _ _ ht₀))

theorem exists_chart_generator_of_isPrincipalAt (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    (hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X) (hP : IsPrincipalAt π R₀) :
    ∃ (A₀ : Subalgebra k K) (g : K), Desingularization.LogRegularModels.IsAffineChart A₀ ∧ Desingularization.LogRegularModels.spec A₀ ⊆ X ∧ R₀ ∈ Desingularization.LogRegularModels.spec A₀ ∧ g ∈ A₀ ∧ g ≠ 0 ∧
      ∀ R ∈ Desingularization.LogRegularModels.spec A₀, π R = Desingularization.LogRegularModels.spanIn R {g} := by
  obtain ⟨A, hA, hR₀A, hAX⟩ := hV.pt hX hR₀
  obtain ⟨T, hTfin, hTA, ⟨f₁, hf₁T, hf₁0⟩, hπT⟩ := hπ A hA hAX
  obtain ⟨g₀, hg₀⟩ := hP
  have hloc : IsLocalSubalgebra R₀ := (hB.spec_iff.1 hR₀A).1
  have hT0 : Desingularization.LogRegularModels.spanIn R₀ T = Desingularization.LogRegularModels.spanIn R₀ {g₀} := (hπT R₀ hR₀A).symm.trans hg₀
  have hg₀0 : g₀ ≠ 0 := by
    rintro rfl
    have : f₁ ∈ Desingularization.LogRegularModels.spanIn R₀ {(0 : K)} := hT0 ▸ subset_spanIn R₀ T hf₁T
    obtain ⟨c, -, hc⟩ := mem_spanIn_singleton.1 this
    exact hf₁0 (by rw [hc, mul_zero])
  obtain ⟨g, hgT, hg0, hTg⟩ := hB.gen_of_princ hloc hg₀0 hT0
  have hT'fin : ((fun t => t / g) '' T).Finite := hTfin.image _
  have hT'R : (fun t => t / g) '' T ⊆ R₀ := by
    rintro _ ⟨t, ht, rfl⟩
    have : t ∈ Desingularization.LogRegularModels.spanIn R₀ {g} := hTg ▸ subset_spanIn R₀ T ht
    obtain ⟨c, hc, he⟩ := mem_spanIn_singleton.1 this
    show t / g ∈ R₀
    rw [he, mul_div_cancel_right₀ _ hg0]; exact hc
  obtain ⟨f, hfA, hfu, hT'⟩ := hB.spread hR₀A hT'fin hT'R
  have hf0 : f ≠ 0 := hfu.2.1
  obtain ⟨hA₀, hspec⟩ := hB.away_chart hA hfA hf0
  refine ⟨away A f, g, hA₀, ?_, ?_, Algebra.subset_adjoin (Or.inl (hTA hgT)), hg0, ?_⟩
  · rw [hspec]; rintro R ⟨hR, -⟩; exact hAX hR
  · rw [hspec]; exact ⟨hR₀A, hfu⟩
  · intro R hR
    have hRA : R ∈ Desingularization.LogRegularModels.spec A := by rw [hspec] at hR; exact hR.1
    rw [hπT R hRA]
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_subset
      intro t ht
      exact mem_spanIn_singleton.2 ⟨t / g, le_of_mem_spec hB hR (hT' ⟨t, ht, rfl⟩), by rw [div_mul_cancel₀ _ hg0]⟩
    · exact spanIn_subset_of_subset (Set.singleton_subset_iff.2 (subset_spanIn _ _ hgT))

end Desingularization.SemistableReduction.BallFamilies.CubeBlowupLiesOverBlowup
