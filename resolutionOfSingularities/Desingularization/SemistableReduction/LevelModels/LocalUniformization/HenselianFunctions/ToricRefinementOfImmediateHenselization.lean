import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationUnionToric
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationUnionToric
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem existsStableToricRefinement_of_henselizationIsImmediateField (hT : ExistsToricRefinement k Ω w) (hL : ChartHenselizationIsLocalIdempotent k Ω w) (hHF : HenselianValuations.HenselizationIsImmediateField k Ω w) (hX : ChartExtendsTranscendentalResidue k Ω w)
    (hRatRankResTrdegOfGaussExtension : RatRankResTrdegOfGaussExtension k Ω w) (hResidueTranscendentalOrMinpoly : ResidueTranscendentalOrMinpoly k Ω w) (hHU : HenselizationUnionToric k Ω w) : ExistsStableToricRefinement k Ω w := by
  classical
  intro K C N a n g hc0 hG hg
  set F := K ⊔ adjoin k (Set.range a) with hF
  obtain ⟨⟨E, hE⟩, -⟩ := hHF F
  have hiso : ∀ t β z, w (equivOrSymm g t β z) = w z := by
    intro t β z; cases β
    · exact valuation_symm_apply (hg t).1 z
    · exact (hg t).1 z
  have hsel : ∀ t β, ∀ z ∈ henselization w F, equivOrSymm g t β z ∈ henselization w F := by
    intro t β z hz; cases β
    · have : z ∈ (g t) '' henselization w F := by rw [(hg t).2.2.2]; exact hz
      obtain ⟨y, hy, rfl⟩ := this
      simpa [equivOrSymm] using hy
    · rw [← (hg t).2.2.2]; exact ⟨z, hz, rfl⟩
  have hKF : ∀ f ∈ K, f ∈ henselization w F := fun f hf => mem_henselization_of_mem ((le_sup_left : K ≤ F) hf)
  obtain ⟨B, hBaff, hBR⟩ := C.aff
  obtain ⟨gs, hgs⟩ := hBaff.1
  have hBR' : ∀ f ∈ B, f ∈ C.R := fun f hf => by
    have : f ∈ (C.R : Set Ω) := by rw [hBR]; exact ⟨f, hf, 1, one_mem _, by simp, by simp⟩
    exact this
  have hgsR : ∀ f ∈ gs, f ∈ C.R := fun f hf => hBR' f (hgs ▸ Algebra.subset_adjoin hf)
  let e : (Fin n × Bool × gs) ⊕ (Fin n × Bool × Fin C.r) → Ω := fun ι => match ι with
    | .inl p => equivOrSymm g p.1 p.2.1 p.2.2
    | .inr p => equivOrSymm g p.1 p.2.1 (C.x p.2.2) / C.x p.2.2
  have he : ∀ ι, e ι ∈ henselization w F ∧ w (e ι) ≤ 1 := by
    rintro (⟨t, β, f⟩ | ⟨t, β, i⟩)
    · exact ⟨hsel t β _ (hKF _ (C.mem_field_of_mem_ring (hgsR _ f.2))), by
        simp only [e]; rw [hiso]; exact C.valuation_le_one (hgsR _ f.2)⟩
    · refine ⟨?_, ?_⟩
      · have h1 : equivOrSymm g t β (C.x i) ∈ E := by
          rw [← SetLike.mem_coe, hE]; exact hsel t β _ (hKF _ (C.mem_field_of_mem_ring (C.x_mem i).1))
        have h2 : C.x i ∈ E := by
          rw [← SetLike.mem_coe, hE]; exact hKF _ (C.mem_field_of_mem_ring (C.x_mem i).1)
        rw [← hE]; exact div_mem h1 h2
      · simp only [e]; rw [map_div₀, hiso, div_self ((map_ne_zero w).2 (C.boundaryCoord_ne_zero i))]
  choose Cs hCs hmem using fun ι => hHU K C N a hc0 hG (e ι) (he ι).1 (he ι).2
  obtain ⟨C', hTC, hle⟩ := exists_isToricRefinement_forall_ring_le hT C Cs hCs
  obtain ⟨D, hD, -⟩ := existsProductChartOfGaussTuple hX hRatRankResTrdegOfGaussExtension hResidueTranscendentalOrMinpoly K C' N a hG
  obtain ⟨H⟩ := nonempty_henselizationSubalgebra hL D hD
  have hcap : ∀ ι, e ι ∈ H.S := fun ι => H.mem_iff.2 (localHenselization_mono (sup_le_sup_right (hle ι) _) (hmem ι))
  have hR : ∀ t β, ∀ f ∈ C.R, equivOrSymm g t β f ∈ H.S := by
    intro t β f hf
    have hB : ∀ z ∈ B, equivOrSymm g t β z ∈ H.S := by
      have : B ≤ H.S.comap ((equivOrSymm g t β : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) := by
        rw [← hgs]; refine Algebra.adjoin_le fun z hz => ?_
        exact hcap (.inl (t, β, ⟨z, hz⟩))
      exact fun z hz => this hz
    have hfB : f ∈ localizationAtCenter w B := by rw [← hBR]; exact hf
    exact H.map_mem_of_mem_localizationAtCenter (equivOrSymm g t β) (hiso t β) hB hfB
  have hrat : ∀ t β i, equivOrSymm g t β (C.x i) / C.x i ∈ H.S := fun t β i => hcap (.inr (t, β, i))
  refine ⟨C', hTC, fun t => ?_⟩
  obtain ⟨hA, hA'⟩ := map_mem_of_isToricRefinement hTC H (equivOrSymm g t true) (hiso t true) (hR t true) (hrat t true)
  obtain ⟨hB, -⟩ := map_mem_of_isToricRefinement hTC H (equivOrSymm g t false) (hiso t false) (hR t false) (hrat t false)
  exact isStableUnder_of_henselizationSubalgebra C' H (g t) (hg t).1 (hg t).2.1 hA hB hA'

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
