import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.MonomialRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.StandardPresentationChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_monomialBasisChange_isFullCoordinatesAndVariables
    (hg : (fun {Q P : Prop} (_ : Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.IsAdmissibleBase k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) = (Q ∨ P)) => P) rfl)
    {K : IntermediateField k Ω} (C₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K)
    {jT : ℕ} (T : Fin jT → Ω) (hT0 : ∀ i, T i ≠ 0) (hT1 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (T i) < 1) (Φ : Finset (k × (Fin C₀.r ⊕ Fin jT → ℤ))) :
    ∃ D : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C₀.x T, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.IsFullCoordinatesAndVariables C₀ D ∧
      ∀ m ∈ Φ, m.1 ≠ 0 → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω m.1 * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) m.2) < 1 → D.IsUniformizerMultiple m.1 m.2 := by
  classical
  have hu : ∀ o, Sum.elim C₀.x T o ≠ 0 := by
    rintro (i | m)
    · exact C₀.valIndep.1 i
    · exact hT0 m
  obtain ⟨Λ, hΛ, h0, hx, hT, hΦ⟩ : ∃ Λ : Finset (k × (Fin C₀.r ⊕ Fin jT → ℤ)),
      (∀ m ∈ Λ, m.1 ≠ 0 ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω m.1 * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) m.2) < 1) ∧
      (C₀.π, -(∑ i, Pi.single (Sum.inl i) 1)) ∈ Λ ∧ (∀ i, ((1 : k), Pi.single (Sum.inl i) 1) ∈ Λ) ∧
      (∀ m, ((1 : k), Pi.single (Sum.inr m) 1) ∈ Λ) ∧
      ∀ m ∈ Φ, m.1 ≠ 0 → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω m.1 * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) m.2) < 1 → m ∈ Λ := by
    refine ⟨insert (C₀.π, -(∑ i, Pi.single (Sum.inl i) 1)) ((Finset.univ.image fun i => ((1 : k), Pi.single (Sum.inl i) 1)) ∪
      (Finset.univ.image fun m => ((1 : k), Pi.single (Sum.inr m) 1)) ∪
      Φ.filter (fun m => m.1 ≠ 0 ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω m.1 * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) m.2) < 1)), fun m hm => ?_,
      Finset.mem_insert_self _ _, fun i => ?_, fun m => ?_, fun a ha h0 h1 => ?_⟩
    · rcases Finset.mem_insert.1 hm with rfl | hm
      · exact ⟨C₀.pi_ne, by rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.complementCoord_eq_pi_mul_laurentMonomial C₀ T]; exact C₀.x0_mem.2⟩
      · rcases Finset.mem_union.1 hm with hm | hm
        · rcases Finset.mem_union.1 hm with hm | hm
          · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
            exact ⟨one_ne_zero, by rw [map_one, one_mul, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_single]; exact (C₀.x_mem i).2⟩
          · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
            exact ⟨one_ne_zero, by rw [map_one, one_mul, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_single]; exact hT1 i⟩
        · exact (Finset.mem_filter.1 hm).2
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ m))))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, h0, h1⟩))
  obtain ⟨D, hD⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_monomialBasisChange_isUniformizerMultiple hg C₀.x T hu Λ hΛ
  exact ⟨D, ⟨hD _ h0, fun i => hD _ (hx i), fun m => hD _ (hT m)⟩, fun m hm h0 h1 => hD _ (hΦ m hm h0 h1)⟩

set_option maxHeartbeats 800000 in
theorem exists_chart_isMonomialRefinement [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hg : (fun {Q P : Prop} (_ : Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.IsAdmissibleBase k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) = (Q ∨ P)) => P) rfl)
    {K : IntermediateField k Ω} (C₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hA₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K A₂)
    (hC₀ : (C₀.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A₂) {jT : ℕ} (T : Fin jT → Ω) (hT0 : ∀ i, T i ≠ 0)
    (hT1 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (T i) < 1) (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val T (fun i => ‖T i‖₊))
    (K' : IntermediateField k Ω) (hK' : K' = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T) (Φ : Finset (k × (Fin C₀.r ⊕ Fin jT → ℤ))) :
    ∃ C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.IsMonomialRefinement C₀ A₂ T Φ C := by
  subst hK'
  have hw : Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.IsAdmissibleBase k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) := Or.inr hg
  have hK : Algebra.EssFiniteType k K := hA₂.essFiniteType
  obtain ⟨θ, G, hstd⟩ := (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartHasStandardPresentation hg K C₀).2
  have hu : ∀ o, Sum.elim C₀.x T o ≠ 0 := by
    rintro (i | m)
    · exact C₀.valIndep.1 i
    · exact hT0 m
  obtain ⟨D, hF, hΦ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_monomialBasisChange_isFullCoordinatesAndVariables hg C₀ T hT0 hT1 Φ
  have hResiduesAlgIndep : Desingularization.SemistableReduction.TerminalPresentations.ResiduesAlgebraicIndependent k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Fin.append C₀.W D.unitVar) := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.residuesAlgebraicIndependent_append_residueCoord_unitVar C₀ hT0 hG D hu
  have hK' : Algebra.EssFiniteType k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T) := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.essFiniteType_sup_adjoin hK (range T) (finite_range T)
  have hAbh := Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationAndKrasner.abhyankarInequality hw
  have hKK₀ : ∀ y ∈ K, y ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T := fun y hy => (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T) hy
  have huL : ∀ o, Sum.elim C₀.x T o ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T := by
    rintro (i | m)
    · exact hKK₀ _ (C₀.mem_field_of_mem_ring (C₀.x_mem i).1)
    · exact (le_sup_right : adjoin k (range T) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T) (subset_adjoin k _ ⟨m, rfl⟩)
  have hx'K : ∀ j, D.boundaryVar j ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T := fun j => D.boundaryVar_mem huL j
  have hζK : ∀ l, D.unitVar l ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T := fun l => D.unitVar_mem huL l
  have hW'K : ∀ l, Fin.append C₀.W D.unitVar l ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T := fun l => by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [Fin.append_left]; exact hKK₀ _ (C₀.mem_field_of_mem_ring (C₀.W_mem l))
    · rw [Fin.append_right]; exact hζK l
  have le1 : D.r' ≤ Desingularization.SemistableReduction.TerminalPresentations.rationalRank k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T)) := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_rationalRank hw hAbh hK' hx'K D.valuesMulIndependent_boundaryVar
  have le2 : C₀.s + D.c' ≤ Desingularization.SemistableReduction.TerminalPresentations.residueTrdeg k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T)) := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_residueTrdeg hw hAbh hK' hW'K hResiduesAlgIndep
  obtain ⟨htr, hrs⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.adjoinParams_trdeg_and_rank_of_isGaussTuple hg K hK jT T hG hT0
  have hr0 := C₀.r_eq
  have hs0 := C₀.s_eq
  have hd0 := C₀.dim_eq
  have hrc' := D.hrc
  have hrat : D.r' = Desingularization.SemistableReduction.TerminalPresentations.rationalRank k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T)) := by omega
  have hres : C₀.s + D.c' = Desingularization.SemistableReduction.TerminalPresentations.residueTrdeg k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T)) := by omega
  have hdim : ((D.r' + C₀.c + (C₀.s + D.c') : ℕ) : Cardinal.{u}) = Algebra.trdeg k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T) := by
    rw [htr, ← hd0]
    have : D.r' + C₀.c + (C₀.s + D.c') = C₀.r + C₀.c + C₀.s + jT := by omega
    rw [this]; push_cast; ring
  obtain ⟨N, hGm, hGc, hG0, hG1⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_scaleRoots_prodUnitVars_pow_monic C₀ D hF hstd
  have hKadj := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.adjoinParams_eq_adjoin_insert_refinedCoordinates C₀ D hstd N (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T) rfl
  obtain ⟨C, hCR, hxy, -, hpi⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.standardPresentationIsChart_of_isAdmissibleBase hw (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T) D.r' C₀.c (C₀.s + D.c') D.π' D.complementaryVar D.boundaryVar C₀.y
    (Fin.append C₀.W D.unitVar) (D.prodUnitVars ^ N * θ) (Polynomial.scaleRoots G (D.prodUnitVars ^ N)) hKadj D.hπ' D.valuation_refinedPi_lt_one D.complementaryVar_mul_prod_boundaryVar D.valuation_complementaryVar_lt_one D.valuation_boundaryVar_apply_lt_one
    (fun j => (C₀.y_mem j).2) D.valuesMulIndependent_boundaryVar hResiduesAlgIndep hGm hGc hG0 hG1 hrat hres hdim
  exact ⟨C, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.isMonomialRefinement_of_monomialBasisChange C₀ A₂ hA₂ hC₀ D hu C hCR hxy hpi hF hstd rfl Φ hΦ⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement
