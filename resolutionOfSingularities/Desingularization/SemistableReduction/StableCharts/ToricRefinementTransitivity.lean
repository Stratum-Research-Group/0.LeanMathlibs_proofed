import Desingularization.SemistableReduction.StableCharts.ToricRefinementNoParameters
import Desingularization.SemistableReduction.AbhyankarInequality.ValuationExtensionProperties
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement
namespace ToricRefinementExistence
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem exists_isToricRefinement_localRing_le_of_trans (hT : ExistsToricRefinement k Ω w) {C C₁ C₂ : MonomialChart w K} (h₁ : IsToricRefinement C C₁) (h₂ : IsToricRefinement C₁ C₂) :
    ∃ C₃ : MonomialChart w K, IsToricRefinement C C₃ ∧ C₂.R ≤ C₃.R := by
  classical
  choose a ha using h₁.2.1
  choose b hb using h₂.2.1
  let Ψ : Finset Ω := Finset.univ.image C₁.x ∪ Finset.univ.image C₂.x
  have hmono : ∀ ψ ∈ Ψ, C.IsMonomial ψ := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      rw [ha i]
      exact C.isMonomial_laurentMonomial _
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      rw [hb j, show C₁.x = fun i => laurentMonomial C.x (a i) from funext ha, laurentMonomial_laurentMonomial C.monomialCoordinates_ne_zero]
      exact C.isMonomial_laurentMonomial _
  obtain ⟨C₃, hLE, hsees, -, hx, hxy, hW, hR⟩ := hT K C Ψ hmono
  refine ⟨C₃, ⟨hLE, hx, hxy, hW, hR⟩, ?_⟩
  have h1 : C₁.R ≤ C₃.R := by
    rw [h₁.2.2.2.2, ← C₃.localizationAtCenterSubalgebra_localRing]
    refine localizationAtCenterSubalgebra_mono (sup_le hLE.1.1 (Algebra.adjoin_le ?_))
    rintro _ ⟨i, rfl⟩
    exact (hsees _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).2.1
      (C₁.x_mem i).2.le
  rw [h₂.2.2.2.2, ← C₃.localizationAtCenterSubalgebra_localRing]
  refine localizationAtCenterSubalgebra_mono (sup_le h1 (Algebra.adjoin_le ?_))
  rintro _ ⟨j, rfl⟩
  exact (hsees _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).2.1
    (C₂.x_mem j).2.le

end ToricRefinementExistence
open Desingularization.SemistableReduction.FormalFlows.ToricRefinementExistence
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem henselizationAdjoinCoveredByToricRefinements_of_existsToricRefinement (hT : ExistsToricRefinement k Ω w) (hE : ChartExtendsSameResidueField k Ω w) (hCP : CoordinateIdealsPrime k Ω w) (hX : ChartExtendsTranscendentalResidue k Ω w)
    (hGaussRatRankResTrdeg : GaussExtensionRatRankResTrdeg k Ω w) (hResTranscOrMinpoly : ResidueTranscendentalOrHasMinpoly k Ω w) (hU : ExistsChartOfAdjoinHenselRoot k Ω w) (hH : ImmediateExtensions.ExistsHenselianRootGenerator k Ω w) :
    HenselizationToricCover.HenselizationAdjoinCoveredByToricRefinements k Ω w := by
  classical
  intro K C N a hc0 hG f hf hf1
  set F := K ⊔ adjoin k (Set.range a) with hF
  obtain ⟨A, G, θ₀, θ, -, hAF, hA1, hHR, -, -, hs⟩ := hH F {f} (by simpa using hf)
  have hfθ : f ∈ F ⊔ k⟮θ⟯ := hs f (Finset.mem_singleton_self f)
  obtain ⟨D₀, hD₀, hD₀xy⟩ := existsGaussProductChart hX hGaussRatRankResTrdeg hResTranscOrMinpoly K C N a hG
  have hD₀c : D₀.c = 0 := by
    obtain ⟨-, hc, -⟩ := hD₀xy
    rw [hc, hc0]
  set s : Finset Ω := insert θ₀ (G.support.image G.coeff) with hsdef
  have hsA : ∀ z ∈ s, z ∈ A := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hHR.2.2.1
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact hHR.2.1 i
  obtain ⟨D₁, hToricRefinement, hsD⟩ := exists_isToricRefinement_forall_mem_of_numParameters_eq_zero hT D₀ hD₀c s fun z hz => ⟨hAF (hsA z hz), hA1 z (hsA z hz)⟩
  obtain ⟨C₁, hTC₁, hxC₁⟩ := exists_isToricRefinement_lift hE hCP C D₀ D₁ hD₀xy hToricRefinement
  obtain ⟨D₂, hD₂, hD₂xy⟩ := existsGaussProductChart hX hGaussRatRankResTrdeg hResTranscOrMinpoly K C₁ N a hG
  have hCC₁ : C.R ≤ C₁.R := hTC₁.1.1.1
  have hD₁D₂ : D₁.R ≤ D₂.R := by
    rw [hToricRefinement.2.2.2.2, hD₂]
    refine localizationAtCenterSubalgebra_le_of_le (sup_le ?_ (Algebra.adjoin_le ?_))
    · rw [hD₀]
      exact localizationAtCenterSubalgebra_mono (sup_le_sup_right hCC₁ _)
    · rintro _ ⟨j, rfl⟩
      exact le_localizationAtCenterSubalgebra _ ((le_sup_left : C₁.R ≤ _) (hxC₁ j))
  have hHR₂ : IsHenselianRoot w D₂.R G θ₀ θ := by
    refine ⟨hHR.1, fun i => ?_, hD₁D₂ (hsD _ (Finset.mem_insert_self _ _)), hHR.2.2.2.1, hHR.2.2.2.2.1,
      hHR.2.2.2.2.2⟩
    by_cases hi : G.coeff i = 0
    · rw [hi]
      exact zero_mem _
    · exact hD₁D₂ (hsD _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.2 hi))))
  obtain ⟨Ĉ, hĈ, hĈxy, -⟩ := hU F (F ⊔ k⟮θ⟯) D₂ G θ₀ θ rfl hHR₂
  have hĈxy' : Ĉ.HasParameters C₁.x C₁.y := hasParameters_trans hĈxy hD₂xy
  have hĈc : Ĉ.c = 0 := by
    obtain ⟨-, hc, -⟩ := hĈxy'
    obtain ⟨-, hc1, -⟩ := hTC₁.2.2.1
    rw [hc, hc1, hc0]
  obtain ⟨Ĉ', hTĈ, hfĈ⟩ := exists_isToricRefinement_mem_of_numParameters_eq_zero hT Ĉ hĈc hfθ hf1
  obtain ⟨C₂, hTC₂, hxC₂⟩ := exists_isToricRefinement_lift hE hCP C₁ Ĉ Ĉ' hĈxy' hTĈ
  obtain ⟨C₃, hTC₃, hC₂₃⟩ := exists_isToricRefinement_localRing_le_of_trans hT hTC₁ hTC₂
  refine ⟨C₃, hTC₃, localHenselization_mono (sup_le_sup_right hC₂₃ _) ?_⟩
  exact mem_localHenselization_of_isToricRefinement C₁ C₂ D₂ Ĉ Ĉ' hD₂ hHR₂ hĈ hTĈ hTC₂.1.1.1 hxC₂ f hfĈ

end Desingularization.SemistableReduction.FormalFlows
