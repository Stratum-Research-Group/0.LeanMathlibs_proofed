import Desingularization.SemistableReduction.PushedTowers.LaterInductionDatum
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum

open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum.LaterGaussExtension

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Classical in
theorem existsLaterInductionDatum_of_torusStableOfLaterVariables (hT : TorusStableOfLaterVariables k Ω) (hStabilityCriteria : StabilityCriteriaHold k Ω) : ExistsLaterInductionDatum k Ω := by
  intro _ _ _ hB K₀ j T N a n St hS p nA ℓA X Y M hMa hMtr hGaussTuple b rb K₀' T₁ n₁ St₁ hrb hGb hK₀' hT₁T hT₁u hT₁b
    hadjT₁ hS₁ hιF hΘ htu htb γ hγ
  obtain ⟨A, hA, hAR⟩ := X.C₁.aff
  have hGb' : IsGaussTuple (normValuation Ω) (gaussBaseField Y).val b rb := Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_of_le (gaussBaseField_le_sup Y M) hGb
  obtain ⟨Qb₀, hQ₀, hb₀⟩ := exists_embedding_extension_fixing_tuple Y (fun i => (hrb i).1) hGb'
  have hbn : ∀ i, ‖b i‖₊ = rb i := hGb.1
  have hb1 : ∀ i, ‖b i‖ ≤ 1 := fun i => by
    have h : ‖b i‖₊ ≤ 1 := (hbn i).trans_le (hrb i).2.le
    exact_mod_cast h
  have hb0 : ∀ i, b i ≠ 0 := fun i h0 => by
    have := hbn i
    rw [h0, nnnorm_zero] at this
    exact (hrb i).1.ne this
  have hu0 : Y.u ≠ 0 := fun h0 => by
    have h := (MonomialElements.nnnorm_parameter_and_nnnorm_pushVariables Y).1
    rw [h0, nnnorm_zero] at h
    exact Y.ru_pos.ne h
  have hEK : Algebra.EssFiniteType k (adjoinTuple K₀ T) := essFiniteType_adjoinTuple hS.1 T
  have hE1 : Algebra.EssFiniteType k (adjoinTuple (adjoinTuple K₀' T₁) (Fin.append a Y.c)) :=
    essFiniteType_adjoinTuple (essFiniteType_adjoinTuple hS₁.1 T₁) _
  refine ⟨M ⊔ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔
      adjoinTuple (adjoinTuple K₀' T₁) (Fin.append a Y.c),
    ((A ⊔ Algebra.adjoin k (insert Y.u (Set.range b))).comap
      (adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) b).val).map Qb₀,
    (requiredChartElements Y ∪ insert Y.u (Finset.univ.image b)).filter (· ≠ 0),
    ⟨le_sup_right, trdeg_sup_adjoinTuple_finite hMtr hEK hE1 a _, hγ, ?_, ?_⟩, ?_⟩
  · rw [hadjT₁]
    exact isAffineModel_map_extension (FlowStabilizationCorankSucc.AdjoinCorank.normValuation_algebraMap_eq_one_of_largeField hB) Y hb1 Qb₀ hQ₀ hb₀ A hA hAR
  · intro ψ hψ
    rw [Finset.mem_filter] at hψ
    exact ⟨hadjT₁ ▸ mem_adjoinTuple_fieldRange_of_mem_requiredChartElements Y b ψ hψ.1, hψ.2⟩
  intro s'' u'' c'' C'' FF'' hc'' hGu'' hden hΨ hsu'' hFF htor
  have hGZ : IsGaussTuple (normValuation Ω) (M ⊔ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔
      Y.Q.fieldRange).val (Fin.append b u'') (Fin.append rb c'') :=
    ProductChartPushforward.isGaussTuple_append hGb (Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_of_le (sup_adjoin_range_le_sup_adjoinTuple (by rw [hadjT₁]) _) hGu'')
  have hrZ : ∀ i, 0 < Fin.append rb c'' i ∧ Fin.append rb c'' i < 1 := fun i =>
    Fin.addCases (fun i => by simpa using hrb i) (fun i => by simpa using hc'' i) i
  have hGZ' : IsGaussTuple (normValuation Ω) (gaussBaseField Y).val (Fin.append b u'') (Fin.append rb c'') :=
    Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_of_le (gaussBaseField_le_sup Y M) hGZ
  obtain ⟨Qb, hQ, hQb⟩ := exists_embedding_extension_fixing_tuple Y (fun i => (hrZ i).1) hGZ'
  have hF : adjoinTuple (adjoinTuple K₀' T₁) u'' = Qb.fieldRange := by
    rw [fieldRange_extension_eq_adjoinTuple Y Qb hQ hQb, hadjT₁, adjoinTuple_adjoinTuple_eq_append]
  have hSees : ∀ ψ ∈ requiredChartElements Y, ψ ≠ 0 → C''.IsAdaptedMonomial ψ := fun ψ hψ h0 =>
    hΨ ψ (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hψ, h0⟩)
  have hSu : C''.IsAdaptedMonomial Y.u := hΨ _ (Finset.mem_filter.2 ⟨by simp, hu0⟩)
  have hSb : ∀ i, C''.IsAdaptedMonomial (b i) := fun i => hΨ _ (Finset.mem_filter.2 ⟨by simp, hb0 i⟩)
  have hSZ : ∀ i, C''.IsAdaptedMonomial (Fin.append b u'' i) := fun i =>
    Fin.addCases (fun i => by simpa using hSb i) (fun i => by simpa using hsu'' i) i
  obtain ⟨habove, hnu⟩ := extension_maps_thirdChart_of_isAdaptedMonomial Y Qb hQ C'' hSees
  have hden' := map_comap_sup_adjoin_append Y A (fun x hx => mem_of_isAffineModel hA hx) b u'' Qb₀ hQ₀ hb₀ Qb hQ hQb
  let Z : LaterGaussExtension Y := mkLaterDatum Y (Fin.append b u'') (Fin.append rb c'') hrZ hGZ' Qb hQ hQb A ⟨hA, hAR⟩ hF C''
    (by rw [hden']; exact hden) ⟨hSu.1, fun i => (hSZ i).1⟩ habove hnu
  have hGac : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀' T₁) u'').val (Fin.append a Y.c) 1 := by
    rw [hF]
    exact TowerExtensions.CompatibleAutomorphisms.isGaussTuple_append_extendedEmbedding Z
  have hQF : ∀ f ∈ Y.Q.fieldRange, f ∈ adjoinTuple K₀' T₁ := fun f hf => by
    rw [hadjT₁]
    exact (le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange b) hf
  have hbT : ∀ i, b i ∈ adjoinTuple K₀' T₁ := fun i => by
    rw [hadjT₁]
    exact mem_adjoinTuple _ b i
  have hιF' := hιF
  obtain ⟨ιF, hι⟩ := hιF'
  obtain ⟨t₁, hΘ1, hΘ2⟩ := hΘ
  refine ⟨Z, rfl, hF, rfl, fun i => rfl, (isAdaptedMonomial_cast_iff hF C'' _).2 hSu,
    fun i => (isAdaptedMonomial_cast_iff hF C'' _).2 (hSZ i),
    isGaussTuple_append_head hGaussTuple hGZ (sup_adjoin_parameter_le_sup Y M), fun t => ?_, ?_, fun g hg => ?_⟩
  · exact exists_isometric_isStableInHenselization_cast (bZ := Fin.append b u'') hStabilityCriteria C'' hF hGac (FF'' (ιF t)) (hFF (ιF t)).2.2
      (Y.FF₁ t).g (Y.FF₁ t).apply_param
      (fun f hf => ((hFF (ιF t)).1 f (hQF f hf)).trans ((hι t).1 f
        ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) hf)))
      (fun i => Fin.addCases (fun i => by simpa using ((hFF (ιF t)).1 _ (hbT i)).trans ((hι t).2 i))
        (fun i => by simpa using (hFF (ιF t)).2.1 i) i)
  · exact exists_isometric_isStableInHenselization_cast (bZ := Fin.append b u'') hStabilityCriteria C'' hF hGac (FF'' t₁) (hFF t₁).2.2 Y.Θp.g Y.Θp.apply_param
      (fun f hf => ((hFF t₁).1 f (hQF f hf)).trans (hΘ1 f
        ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) hf)))
      (fun i => Fin.addCases (fun i => by simpa using ((hFF t₁).1 _ (hbT i)).trans (hΘ2 i))
        (fun i => by simpa using (hFF t₁).2.1 i) i)
  · show IsStableInHenselization (hF ▸ C'') a g
    rw [isStableInHenselization_cast_iff]
    exact hT hB St hS X Y M hMa hMtr hGaussTuple b rb K₀' T₁ n₁ St₁ hrb hGb hK₀' hT₁T hT₁u hT₁b hadjT₁ hS₁ hιF
      ⟨t₁, hΘ1, hΘ2⟩ htu htb _ s'' u'' c'' C'' FF'' hc'' hGu'' hFF htor g hg

end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
