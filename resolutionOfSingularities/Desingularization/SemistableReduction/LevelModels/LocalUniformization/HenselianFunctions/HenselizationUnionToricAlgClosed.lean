import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BoundedMonomialSums
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra
namespace BoundedMonomialSums
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem exists_isToricRefinement_ring_le_of_refinement (hT : ExistsToricRefinement k Ω w) {C C₁ C₂ : ValuationChart w K} (h₁ : IsToricRefinement C C₁) (h₂ : IsToricRefinement C₁ C₂) :
    ∃ C₃ : ValuationChart w K, IsToricRefinement C C₃ ∧ C₂.R ≤ C₃.R := by
  classical
  have hm1 : ∀ i, C.IsMonomial (C₁.x i) := fun i => by
    obtain ⟨γ, a, hγ, he⟩ := h₁.2.1 i
    rw [he]; exact (C.isMonomial_algebraMap hγ).mul (C.isMonomial_laurentMonomial a)
  have hm10 : C.IsMonomial C₁.x0 := by
    have h0 : ∏ i, C₁.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C₁.boundaryCoord_ne_zero i
    have : C₁.x0 = algebraMap k Ω C₁.π / ∏ i, C₁.x i := by rw [eq_div_iff h0]; exact C₁.prod_eq
    rw [this]; exact (C.isMonomial_algebraMap C₁.pi_ne).div (ValuationChart.IsMonomial.prod (C := C) _ fun i _ => hm1 i)
  have hm2 : ∀ j, C.IsMonomial (C₂.x j) := fun j => by
    obtain ⟨γ, b, hγ, he⟩ := h₂.2.1 j
    rw [he]; exact (C.isMonomial_algebraMap hγ).mul (ValuationChart.IsMonomial.prod (C := C) _ fun i _ => (hm1 i).zpow _)
  have hm20 : C.IsMonomial C₂.x0 := by
    have h0 : ∏ j, C₂.x j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => C₂.boundaryCoord_ne_zero j
    have : C₂.x0 = algebraMap k Ω C₂.π / ∏ j, C₂.x j := by rw [eq_div_iff h0]; exact C₂.prod_eq
    rw [this]; exact (C.isMonomial_algebraMap C₂.pi_ne).div (ValuationChart.IsMonomial.prod (C := C) _ fun j _ => hm2 j)
  let Ψ : Finset Ω := insert C₁.x0 (insert C₂.x0 (Finset.univ.image C₁.x ∪ Finset.univ.image C₂.x))
  have hmono : ∀ ψ ∈ Ψ, C.IsMonomial ψ := by
    intro ψ hψ
    simp only [Ψ, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hψ
    rcases hψ with rfl | rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hm10
    · exact hm20
    · exact hm1 i
    · exact hm2 j
  obtain ⟨C₃, hTC₃, hsees, -⟩ := exists_isToricRefinement_isAdaptedMonomial hT C Ψ hmono
  refine ⟨C₃, hTC₃, ?_⟩
  have hin : ∀ ψ ∈ Ψ, w ψ < 1 → ψ ∈ C₃.R := fun ψ hψ h => (hsees ψ hψ).2.1 h.le
  have h1 : C₁.R ≤ C₃.R := by
    rw [h₁.2.2.2.2.1, ← C₃.centerSubalgebra_ring]
    refine centerSubalgebra_mono (sup_le hTC₃.1.1.1 (Algebra.adjoin_le ?_))
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact hin _ (by simp [Ψ]) C₁.x0_mem.2
    · exact hin _ (by simp [Ψ]) (C₁.x_mem i).2
  rw [h₂.2.2.2.2.1, ← C₃.centerSubalgebra_ring]
  refine centerSubalgebra_mono (sup_le h1 (Algebra.adjoin_le ?_))
  rintro _ (rfl | ⟨j, rfl⟩)
  · exact hin _ (by simp [Ψ]) C₂.x0_mem.2
  · exact hin _ (by simp [Ψ]) (C₂.x_mem j).2

end BoundedMonomialSums
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BoundedMonomialSums
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem henselizationUnionToric_of_isAlgClosed [IsAlgClosed Ω] (hS : ChartHasStandardPresentation k Ω w) (hT : ExistsToricRefinement k Ω w) (hE : ChartExtendsSameResidue k Ω w) (hX : ChartExtendsTranscendentalResidue k Ω w)
    (hRatRankResTrdeg : RatRankResTrdegOfGaussExtension k Ω w) (hResTranscOrMinpoly : ResidueTranscendentalOrMinpoly k Ω w) (hU : ChartExtendsAlongHenselRoot k Ω w) (hH : HenselianValuations.HenselizationGeneratedByHenselRoot k Ω w) :
    HenselizationUnionToric.HenselizationUnionToric k Ω w := by
  classical
  intro K C N a hc0 hG f hf hf1
  set F := K ⊔ adjoin k (Set.range a) with hF
  obtain ⟨A, G, θ₀, θ, -, hAF, hA1, hHR, -, -, hs⟩ := hH F {f} (by simpa using hf)
  have hfθ : f ∈ F ⊔ k⟮θ⟯ := hs f (Finset.mem_singleton_self f)
  obtain ⟨D₀, hD₀, hD₀xy, hD₀π⟩ := existsProductChartOfGaussTuple hX hRatRankResTrdeg hResTranscOrMinpoly K C N a hG
  have hD₀c : D₀.c = 0 := by obtain ⟨-, hc, -⟩ := hD₀xy; rw [hc, hc0]
  set s : Finset Ω := insert θ₀ (G.support.image G.coeff) with hsdef
  have hsA : ∀ z ∈ s, z ∈ A := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hHR.2.2.1
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz; exact hHR.2.1 i
  obtain ⟨D₁, hToricRefinement, hsD⟩ := exists_isToricRefinement_forall_mem_ring hS hT D₀ hD₀c s fun z hz => ⟨hAF (hsA z hz), hA1 z (hsA z hz)⟩
  obtain ⟨C₁, hTC₁, hxC₁, hx0C₁⟩ := exists_isToricRefinement_of_hasParameters hE C D₀ D₁ hD₀xy hD₀π hToricRefinement
  obtain ⟨D₂, hD₂, hD₂xy, hD₂π⟩ := existsProductChartOfGaussTuple hX hRatRankResTrdeg hResTranscOrMinpoly K C₁ N a hG
  have hCC₁ : C.R ≤ C₁.R := hTC₁.1.1.1
  have hD₁D₂ : D₁.R ≤ D₂.R := by
    rw [hToricRefinement.2.2.2.2.1, hD₂]
    refine centerSubalgebra_le_centerSubalgebra (sup_le ?_ (Algebra.adjoin_le ?_))
    · rw [hD₀]; exact centerSubalgebra_mono (sup_le_sup_right hCC₁ _)
    · rintro _ (rfl | ⟨j, rfl⟩)
      · exact le_centerSubalgebra _ ((le_sup_left : C₁.R ≤ _) hx0C₁)
      · exact le_centerSubalgebra _ ((le_sup_left : C₁.R ≤ _) (hxC₁ j))
  have hHR₂ : IsHenselRoot w D₂.R G θ₀ θ := by
    refine ⟨hHR.1, fun i => ?_, hD₁D₂ (hsD _ (Finset.mem_insert_self _ _)), hHR.2.2.2.1, hHR.2.2.2.2.1,
      hHR.2.2.2.2.2⟩
    by_cases hi : G.coeff i = 0
    · rw [hi]; exact zero_mem _
    · exact hD₁D₂ (hsD _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.2 hi))))
  obtain ⟨Ĉ, hĈ, hĈxy, -, hĈπ, -⟩ := hU F (F ⊔ k⟮θ⟯) D₂ G θ₀ θ rfl hHR₂
  have hĈxy' : Ĉ.HasParameters C₁.x C₁.y := hasParameters_trans hĈxy hD₂xy
  have hĈc : Ĉ.c = 0 := by
    obtain ⟨-, hc, -⟩ := hĈxy'
    obtain ⟨-, hc1, -⟩ := hTC₁.2.2.1
    rw [hc, hc1, hc0]
  obtain ⟨Ĉ', hTĈ, hfĈ⟩ := exists_isToricRefinement_mem_ring hS hT Ĉ hĈc hfθ hf1
  obtain ⟨C₂, hTC₂, hxC₂, hx0C₂⟩ := exists_isToricRefinement_of_hasParameters hE C₁ Ĉ Ĉ' hĈxy' ⟨hĈπ.1.trans hD₂π.1, hĈπ.2.trans hD₂π.2⟩ hTĈ
  obtain ⟨C₃, hTC₃, hC₂₃⟩ := exists_isToricRefinement_ring_le_of_refinement hT hTC₁ hTC₂
  refine ⟨C₃, hTC₃, localHenselization_mono (sup_le_sup_right hC₂₃ _) ?_⟩
  exact mem_localHenselization_of_isToricRefinement C₁ C₂ D₂ Ĉ Ĉ' hD₂ hHR₂ hĈ hTĈ hTC₂.1.1.1 hxC₂ hx0C₂ f hfĈ

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
