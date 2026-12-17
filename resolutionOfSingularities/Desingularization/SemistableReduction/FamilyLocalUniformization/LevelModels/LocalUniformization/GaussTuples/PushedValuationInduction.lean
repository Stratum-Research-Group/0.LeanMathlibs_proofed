import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GaussTuples.LaterChartConstruction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Classical in
theorem inductionCallAtPushedValuation_of_stabilityProperties (hT : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.TorusStableAtLaterChart k Ω) (hStabilityProperties : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilityProperties k Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.InductionCallAtPushedValuation k Ω := by
  intro _ _ _ hB K₀ j T N a n St hS p nA ℓA X Y M hMa hMtr hGaussTuple b rb K₀' T₁ n₁ St₁ hrb hGb hK₀' hT₁T hT₁u hT₁b
    hadjT₁ hS₁ hιF hΘ htu htb γ hγ
  obtain ⟨A, hA, hAR⟩ := X.C₁.aff
  have hGb' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.gaussBaseField Y).val b rb := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_le (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.gaussBaseField_le_sup Y M) hGb
  obtain ⟨Qb₀, hQ₀, hb₀⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.exists_extension_embedding_eq_on_params Y (fun i => (hrb i).1) hGb'
  have hbn : ∀ i, ‖b i‖₊ = rb i := hGb.1
  have hb1 : ∀ i, ‖b i‖ ≤ 1 := fun i => by
    have h : ‖b i‖₊ ≤ 1 := (hbn i).trans_le (hrb i).2.le
    exact_mod_cast h
  have hb0 : ∀ i, b i ≠ 0 := fun i h0 => by
    have := hbn i; rw [h0, nnnorm_zero] at this; exact (hrb i).1.ne this
  have hu0 : Y.u ≠ 0 := fun h0 => by
    have h := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_distinguishedVar_and_letterVar Y).1; rw [h0, nnnorm_zero] at h; exact Y.ru_pos.ne h
  have hEK : Algebra.EssFiniteType k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.essFiniteType_adjoinParams hS.1 T
  have hE1 : Algebra.EssFiniteType k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁) (Fin.append a Y.c)) := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.essFiniteType_adjoinParams (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.essFiniteType_adjoinParams hS₁.1 T₁) _
  refine ⟨M ⊔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁) (Fin.append a Y.c),
    ((A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (insert Y.u (Set.range b))).comap ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u]) b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Qb₀),
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.requiredChartElements Y ∪ insert Y.u (Finset.univ.image b)).filter (· ≠ 0),
    ⟨le_sup_right, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.trdeg_sup_adjoinParams_lt_alephZero hMtr hEK hE1 a _, hγ, ?_, ?_⟩, ?_⟩
  · rw [hadjT₁]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.isAffineModel_map_extension Y hb1 Qb₀ hQ₀ hb₀ A hA hAR
  · intro ψ hψ
    rw [Finset.mem_filter] at hψ
    exact ⟨hadjT₁ ▸ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.mem_adjoinParams_of_mem_union_requiredChartElements Y b ψ hψ.1, hψ.2⟩
  intro s'' u'' c'' C'' FF'' hc'' hGu'' hden hΨ hsu'' hFF htor
  have hGZ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (M ⊔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔
      Y.Q.fieldRange).val (Fin.append b u'') (Fin.append rb c'') :=
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.isGaussTuple_append hGb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_le (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.sup_adjoin_range_le_sup_adjoinParams (by rw [hadjT₁]) _) hGu'')
  have hrZ : ∀ i, 0 < Fin.append rb c'' i ∧ Fin.append rb c'' i < 1 := fun i =>
    Fin.addCases (fun i => by simpa using hrb i) (fun i => by simpa using hc'' i) i
  have hGZ' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.gaussBaseField Y).val (Fin.append b u'') (Fin.append rb c'') :=
    Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_le (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.gaussBaseField_le_sup Y M) hGZ
  obtain ⟨Qb, hQ, hQb⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.exists_extension_embedding_eq_on_params Y (fun i => (hrZ i).1) hGZ'
  have hF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁) u'' = Qb.fieldRange := by rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.fieldRange_extension_eq Y Qb hQ hQb, hadjT₁, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.adjoinParams_adjoinParams]
  have hSees : ∀ ψ ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.requiredChartElements Y, ψ ≠ 0 → C''.IsAdaptedMonomial ψ := fun ψ hψ h0 =>
    hΨ ψ (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hψ, h0⟩)
  have hSu : C''.IsAdaptedMonomial Y.u := hΨ _ (Finset.mem_filter.2 ⟨by simp, hu0⟩)
  have hSb : ∀ i, C''.IsAdaptedMonomial (b i) := fun i => hΨ _ (Finset.mem_filter.2 ⟨by simp, hb0 i⟩)
  have hSZ : ∀ i, C''.IsAdaptedMonomial (Fin.append b u'' i) := fun i =>
    Fin.addCases (fun i => by simpa using hSb i) (fun i => by simpa using hsu'' i) i
  obtain ⟨habove, hnu⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.extension_maps_thirdChart_of_isAdaptedMonomial Y Qb hQ C'' hSees
  have hden' := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.map_comap_sup_adjoin_append Y A (fun x hx => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.mem_of_isAffineModel hA hx) b u'' Qb₀ hQ₀ hb₀ Qb hQ hQb
  let Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.mkOfChartData Y (Fin.append b u'') (Fin.append rb c'') hrZ hGZ' Qb hQ hQb A ⟨hA, hAR⟩ hF C''
    (by rw [hden']; exact hden) ⟨hSu.1, fun i => (hSZ i).1⟩ habove hnu
  have hGac : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁) u'').val (Fin.append a Y.c) 1 := by
    rw [hF]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isGaussTuple_append_shiftVar Z
  have hQF : ∀ f ∈ Y.Q.fieldRange, f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁ := fun f hf => by
    rw [hadjT₁]; exact (le_sup_left : Y.Q.fieldRange ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange b) hf
  have hbT : ∀ i, b i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁ := fun i => by rw [hadjT₁]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.apply_mem_adjoinParams _ b i
  have hιF' := hιF
  obtain ⟨ιF, hι⟩ := hιF'
  obtain ⟨t₁, hΘ1, hΘ2⟩ := hΘ
  refine ⟨Z, rfl, hF, rfl, fun i => rfl, (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.isAdaptedMonomial_cast_iff hF C'' _).2 hSu, fun i => (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.isAdaptedMonomial_cast_iff hF C'' _).2 (hSZ i),
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.isGaussTuple_append_head hGaussTuple hGZ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.sup_adjoin_var_le_sup Y M), fun t => ?_, ?_, fun g hg => ?_⟩
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.exists_isometric_isStable_cast_of_isStableUnder (bZ := Fin.append b u'') hStabilityProperties C'' hF hGac (FF'' (ιF t)) (hFF (ιF t)).2.2 (Y.FF₁ t).g (Y.FF₁ t).map_param
      (fun f hf => ((hFF (ιF t)).1 f (hQF f hf)).trans ((hι t).1 f ((le_sup_left : Y.Q.fieldRange ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c)) hf)))
      (fun i => Fin.addCases (fun i => by simpa using ((hFF (ιF t)).1 _ (hbT i)).trans ((hι t).2 i))
        (fun i => by simpa using (hFF (ιF t)).2.1 i) i)
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.exists_isometric_isStable_cast_of_isStableUnder (bZ := Fin.append b u'') hStabilityProperties C'' hF hGac (FF'' t₁) (hFF t₁).2.2 Y.Θp.g Y.Θp.map_param
      (fun f hf => ((hFF t₁).1 f (hQF f hf)).trans (hΘ1 f ((le_sup_left : Y.Q.fieldRange ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c)) hf)))
      (fun i => Fin.addCases (fun i => by simpa using ((hFF t₁).1 _ (hbT i)).trans (hΘ2 i))
        (fun i => by simpa using (hFF t₁).2.1 i) i)
  · show Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStable (hF ▸ C'') a g
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.GaussBaseField.isStable_cast_iff]
    exact hT hB St hS X Y M hMa hMtr hGaussTuple b rb K₀' T₁ n₁ St₁ hrb hGb hK₀' hT₁T hT₁u hT₁b hadjT₁ hS₁ hιF
      ⟨t₁, hΘ1, hΘ2⟩ htu htb _ s'' u'' c'' C'' FF'' hc'' hGu'' hFF htor g hg

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
