import Desingularization.LogResolution.PushedValuations.RefinementOfChart
import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.PushedRefinement.GaussGroundField
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

open Classical in
theorem existsRefinementDataAfterPush_of_torusStableOnRefinedChart (hT : TorusStableOnRefinedChart k Ω) (hStabilityCriteria : StabilityProperties k Ω) : ExistsRefinementDataAfterPush k Ω := by
  intro κg _ _ _ hB K₀ j T N a n St hS p nA ℓA X Y M hMa hMtr hGaussTuple b rb K₀' T₁ n₁ St₁ hrb hGb hK₀' hT₁T hT₁u hT₁b
    hadjT₁ hS₁ hιF hΘ htu htb γ hγ
  obtain ⟨A, hA, hAR⟩ := X.G₁
  have hwv := StabilizingChartTheoremCorankSucc.AdjoinedVariable.normValuation_algebraMap_eq_one_of_isLargeHahnField hB
  have hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1 := fun c hc => by
    have h2 : ‖algebraMap k Ω c‖₊ = 1 := hwv c hc
    exact congrArg (fun x : ℝ≥0 => (x : ℝ)) h2
  have hGb' : IsGaussTuple (normValuation Ω) (gaussGroundField Y).val b rb := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_mono (gaussGroundField_le_sup Y M) hGb
  obtain ⟨Qb₀, hQ₀, hb₀⟩ := exists_extension_embedding_fixing_tuple Y (fun i => (hrb i).1) hGb'
  have hbn : ∀ i, ‖b i‖₊ = rb i := hGb.1
  have hb1 : ∀ i, ‖b i‖ ≤ 1 := fun i => by
    have h : ‖b i‖₊ ≤ 1 := (hbn i).trans_le (hrb i).2.le
    exact_mod_cast h
  have hb0 : ∀ i, b i ≠ 0 := fun i h0 => by
    have := hbn i; rw [h0, nnnorm_zero] at this; exact (hrb i).1.ne this
  have hu0 : Y.u ≠ 0 := fun h0 => by
    have h := (MonomialElements.nnnorm_gaussVariable_and_scaledParams Y).1; rw [h0, nnnorm_zero] at h; exact Y.ru_pos.ne h
  have hEK : IsSmallFiniteTypeOverGround κg (adjoinTuple K₀ T) := isSmallFiniteTypeOverGround_adjoinTuple hw hS.1 T
  have hE1 : IsSmallFiniteTypeOverGround Y.pushedGround (adjoinTuple (adjoinTuple K₀' T₁) (Fin.append a Y.c)) := isSmallFiniteTypeOverGround_adjoinTuple hw (isSmallFiniteTypeOverGround_adjoinTuple hw hS₁.1 T₁) _
  have hA1 := isAffineModel_map_extension hwv Y hb1 Qb₀ hQ₀ hb₀ A hA hAR
  rw [← hadjT₁] at hA1
  refine ⟨M ⊔ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ adjoinTuple (adjoinTuple K₀' T₁) (Fin.append a Y.c),
    ((A ⊔ Algebra.adjoin k (insert Y.u (Set.range b))).comap (adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) b).val).map Qb₀,
    (requiredChartElements Y ∪ insert Y.u (Finset.univ.image b)).filter (· ≠ 0),
    ⟨le_sup_right, (hMtr.sup ((hEK.2.adjoinTuple a).adjoinTuple _)).sup hE1.2, hγ, hA1, ?_⟩, ?_⟩
  · intro ψ hψ
    rw [Finset.mem_filter] at hψ
    exact ⟨hadjT₁ ▸ mem_adjoinTuple_of_mem_requiredChartElements_union Y b ψ hψ.1, hψ.2⟩
  intro s'' u'' c'' C'' FF'' hc'' hGu'' hden hΨ hsu'' hFF htor
  have hGZ : IsGaussTuple (normValuation Ω) (M ⊔ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔
      Y.Q.fieldRange).val (Fin.append b u'') (Fin.append rb c'') :=
    PushedFamilies.isGaussTuple_append hGb (Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_mono (sup_adjoin_range_le_sup_adjoinTuple (by rw [hadjT₁]) _) hGu'')
  have hrZ : ∀ i, 0 < Fin.append rb c'' i ∧ Fin.append rb c'' i < 1 := fun i =>
    Fin.addCases (fun i => by simpa using hrb i) (fun i => by simpa using hc'' i) i
  have hGZ' : IsGaussTuple (normValuation Ω) (gaussGroundField Y).val (Fin.append b u'') (Fin.append rb c'') :=
    Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_mono (gaussGroundField_le_sup Y M) hGZ
  obtain ⟨Qb, hQ, hQb⟩ := exists_extension_embedding_fixing_tuple Y (fun i => (hrZ i).1) hGZ'
  have hF : adjoinTuple (adjoinTuple K₀' T₁) u'' = Qb.fieldRange := by rw [fieldRange_extension_eq_adjoinTuple Y Qb hQ hQb, hadjT₁, adjoinTuple_adjoinTuple_eq_append]
  have hSees : ∀ ψ ∈ requiredChartElements Y, ψ ≠ 0 → C''.IsAdaptedMonomial ψ := fun ψ hψ h0 =>
    hΨ ψ (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hψ, h0⟩)
  have hSu : C''.IsAdaptedMonomial Y.u := hΨ _ (Finset.mem_filter.2 ⟨by simp, hu0⟩)
  have hSb : ∀ i, C''.IsAdaptedMonomial (b i) := fun i => hΨ _ (Finset.mem_filter.2 ⟨by simp, hb0 i⟩)
  have hSZ : ∀ i, C''.IsAdaptedMonomial (Fin.append b u'' i) := fun i =>
    Fin.addCases (fun i => by simpa using hSb i) (fun i => by simpa using hsu'' i) i
  have hκC : ∀ c ∈ Y.pushedGround, c ∈ C''.R := fun c hc => hden.1 ((le_sup_left : _ ≤ _ ⊔ Algebra.adjoin k (Set.range u'')) (hA1.1.1 c hc))
  have hsU : ∀ z ∈ (Finset.univ.image u''), normValuation Ω z ≤ 1 := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    have h := hGu''.1 i
    show ‖u'' i‖₊ ≤ 1
    have h' : ‖u'' i‖₊ = c'' i := h
    rw [h']; exact (hc'' i).2.le
  have hAU := hA1.sup_adjoin hwv (Finset.univ.image u'') hsU
  have hcoe : ((Finset.univ.image u'' : Finset Ω) : Set Ω) = Set.range u'' := by simp
  rw [hcoe] at hAU
  have hCG : C''.IsCenterOfFiniteType Y.pushedGround := isCenterOfFiniteType_of_hasMonomialDenominators hAU hden
  obtain ⟨habove, hnu⟩ := extension_mem_centerRing_and_thirdScale_div_isMultiple Y Qb hQ C'' hSees hκC
  have hden' := map_comap_sup_adjoin_append_eq_sup_adjoin Y A (fun x hx => mem_of_isAffineModel hA hx) b u'' Qb₀ hQ₀ hb₀ Qb hQ hQb
  let Z : GaussExtension Y := mkOfChart Y (Fin.append b u'') (Fin.append rb c'') hrZ hGZ' Qb hQ hQb A ⟨hA, hAR⟩ hF C''
    (by rw [hden']; exact hden) ⟨hSu.1, fun i => (hSZ i).1⟩ habove hnu
  have hGac : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀' T₁) u'').val (Fin.append a Y.c) 1 := by
    rw [hF]; exact ChartDynamics.CompatibleAutomorphisms.isGaussTuple_append_familyParams Z
  have hQF : ∀ f ∈ Y.Q.fieldRange, f ∈ adjoinTuple K₀' T₁ := fun f hf => by
    rw [hadjT₁]; exact (le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange b) hf
  have hbT : ∀ i, b i ∈ adjoinTuple K₀' T₁ := fun i => by rw [hadjT₁]; exact mem_adjoinTuple _ b i
  have hιF' := hιF
  obtain ⟨ιF, hι⟩ := hιF'
  obtain ⟨t₁, hΘ1, hΘ2⟩ := hΘ
  refine ⟨Z, rfl, hF, rfl, fun i => rfl, (isAdaptedMonomial_cast_iff hF C'' _).2 hSu, fun i => (isAdaptedMonomial_cast_iff hF C'' _).2 (hSZ i),
    isGaussTuple_append_head_of_le hGaussTuple hGZ (sup_adjoin_gaussVariable_le_sup Y M), fun t => ?_, ?_, fun g hg => ?_⟩
  · exact exists_isometric_mapsCenterToHenselization_cast (bZ := Fin.append b u'') hStabilityCriteria C'' hCG hF hGac (FF'' (ιF t)) (hFF (ιF t)).2.2 (Y.FF₁ t).g (Y.FF₁ t).apply_param_eq
      (fun f hf => ((hFF (ιF t)).1 f (hQF f hf)).trans ((hι t).1 f ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) hf)))
      (fun i => Fin.addCases (fun i => by simpa using ((hFF (ιF t)).1 _ (hbT i)).trans ((hι t).2 i))
        (fun i => by simpa using (hFF (ιF t)).2.1 i) i)
  · exact exists_isometric_mapsCenterToHenselization_cast (bZ := Fin.append b u'') hStabilityCriteria C'' hCG hF hGac (FF'' t₁) (hFF t₁).2.2 Y.Θp.g Y.Θp.apply_param_eq
      (fun f hf => ((hFF t₁).1 f (hQF f hf)).trans (hΘ1 f ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) hf)))
      (fun i => Fin.addCases (fun i => by simpa using ((hFF t₁).1 _ (hbT i)).trans (hΘ2 i))
        (fun i => by simpa using (hFF t₁).2.1 i) i)
  · show MapsCenterToHenselization Y.pushedGround (hF ▸ C'') a g
    rw [mapsCenterToHenselization_cast_iff]
    exact hT κg hB St hS X Y M hMa hMtr hGaussTuple b rb K₀' T₁ n₁ St₁ hrb hGb hK₀' hT₁T hT₁u hT₁b hadjT₁ hS₁ hιF
      ⟨t₁, hΘ1, hΘ2⟩ htu htb _ s'' u'' c'' C'' FF'' hCG hc'' hGu'' hFF htor g hg

end Desingularization.LogResolution.PushedBall.PushedRefinement
