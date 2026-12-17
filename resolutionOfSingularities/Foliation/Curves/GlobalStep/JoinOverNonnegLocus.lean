import Foliation.Curves.GlobalStep.JoinOverNonnegLocusSetup

namespace Foliation.Curves.GlobalStep.GluingBlowupData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

theorem isOpenIn_union {k K : Type u} [Field k] [Field K] [Algebra k K] {U U' W : Model k K} (h : IsOpenSubspace U W)
    (h' : IsOpenSubspace U' W) : IsOpenSubspace (U ∪ U') W := by
  refine ⟨Set.union_subset h.1 h'.1, ?_⟩
  rintro R (hR | hR)
  · obtain ⟨A, hA, hRA, hAU⟩ := h.2 R hR
    exact ⟨A, hA, hRA, hAU.trans Set.subset_union_left⟩
  · obtain ⟨A, hA, hRA, hAU⟩ := h'.2 R hR
    exact ⟨A, hA, hRA, hAU.trans Set.subset_union_right⟩

theorem spanIn_one {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K) :
    spanIn R {1} = (R : Set K) := by
  ext x
  rw [mem_spanIn_singleton]
  constructor
  · rintro ⟨r, hr, rfl⟩; rw [mul_one]; exact hr
  · intro hx; exact ⟨x, hx, (mul_one x).symm⟩

theorem nbl_empty {k K : Type u} [Field k] [Field K] [Algebra k K] (J : IdealSheaf k K) : normalizedBlowup (∅ : Model k K) J = ∅ := by
  ext R'
  simp only [normalizedBlowup, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨R, hR, -⟩
  exact hR

end Foliation.Curves.GlobalStep.GluingBlowupData

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

theorem joinBlowupMinDeltaPreGood_of_joinOfPreGoodOpensPreGood (hJn : JoinOfPreGoodOpensPreGood.{u}) : JoinBlowupMinDeltaPreGood.{u} := by
  intro k K _ _ _ _ D X W β hX hF G
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have E := GluingBlowupData.modificationFacts hX hF G
  have hβ : IsCoherentIdeal W β := hF.2.1
  have hJ₀ := G.isFrameSupportedIdeal_isStructure₀.1
  have hJ₁ := G.isFrameSupportedIdeal_isStructure₁.1
  have hPG₀ := G.isFrameSupportedIdeal_isStructure₀.2.2.1
  have hPG₁ := G.isFrameSupportedIdeal_isStructure₁.2.2.1
  have hL2i := GluingBlowupData.preimageOpenAndAgreeOverB' hX hF G
  refine ⟨hL2i, GluingBlowupData.exists_isDeltaCartierMultiple G, ?_⟩
  intro m₀ hm₀L
  obtain ⟨hm₀, heq₀, heq₁⟩ := hm₀L
  obtain ⟨hunit, C₀₀, hC⟩ := hJn k K D X W β hX hF G.modelIdeal₀ G.modelIdeal₁ hJ₀ hJ₁ G.structureSpace₀ G.structureSpace₁ hPG₀ hPG₁ G.seeβ₀ G.seeβ₁ m₀ hm₀
    heq₀ heq₁
  refine ⟨C₀₀, fun C₀ hC₀ => ?_⟩
  obtain ⟨hmmI, hmmC, W'', hB'', hO'', hPG'', hrel''⟩ := hC C₀ hC₀
  obtain ⟨J'', hJ'', hW''eq⟩ := hB''
  have hW''M : IsPrincipalizingBlowupModel D X W'' := hW''eq ▸ (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ hJ'').1.1
  have hW''v : IsNormalVariety W'' := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hW''M
  have hW₀M : IsPrincipalizingBlowupModel D X G.normalizedBlowup₀ := (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ hJ₀).1.1
  have hWJB : IsFrameSupportedIdeal W β (mulIdeal G.modelIdeal₀ G.modelIdeal₁) := FrameOfVariety.isFrameSupportedIdeal_mulIdeal E.isVariety_W hJ₀ hJ₁
  have hWJpts := (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ hWJB).1.2
  have hW₀pts := (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ hJ₀).1.2
  have hW''pts := (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ hJ'').1.2

  set jV := joinOpen W G.modelIdeal₀ G.modelIdeal₁ G.structureSpace₀ G.structureSpace₁ with hjV
  set mmJ' := deltaComparisonIdeal D X W β G.modelIdeal₀ G.modelIdeal₁ G.structureSpace₀ G.structureSpace₁ m₀ C₀ with hmmJ'
  have hjVo : IsOpenSubspace jV G.normalizedBlowupMul := by
    have h0 := ((ChartProperties.normalVarietyProperties k).preim E.isVariety_joinBlowup E.isVariety_blowup₀ E.modif_joinBlowup_blowup₀.1 hPG₀.1).1
    have h1 := ((ChartProperties.normalVarietyProperties k).preim E.isVariety_joinBlowup E.isVariety_blowup₁ E.modif_joinBlowup_blowup₁.1 hPG₁.1).1
    have h := (ChartProperties.normalVarietyProperties k).inter h0 h1
    have e : jV = {R' ∈ G.normalizedBlowupMul | ∃ R ∈ G.structureSpace₀, Dominates R' R} ∩ {R' ∈ G.normalizedBlowupMul | ∃ R ∈ G.structureSpace₁, Dominates R' R} := by
      ext R
      simp only [hjV, joinOpen, GluingPairData.normalizedBlowupMul, Set.mem_ofPred_eq, Set.mem_inter_iff]
      tauto
    rw [e]; exact h
  have hP01sub : G.preimageChiNonnegPart₀ ∩ G.preimageChiNonnegPart₁ ⊆ jV := by
    rintro R ⟨⟨hR, R₀, hR₀, hd0⟩, ⟨-, R₁, hR₁, hd1⟩⟩
    exact ⟨hR, ⟨R₀, GluingBlowupData.posPart_subset _ _ _ hR₀, hd0⟩, ⟨R₁, GluingBlowupData.posPart_subset _ _ _ hR₁, hd1⟩⟩
  have hP01o : IsOpenSubspace (G.preimageChiNonnegPart₀ ∩ G.preimageChiNonnegPart₁) G.normalizedBlowupMul := hL2i.2.1
  have hpbWJ : IsCoherentIdeal G.normalizedBlowupMul (pullback W β) := ((ChartProperties.idealSheafAxioms k).pull_idl E.isVariety_W (isOpenIn_self E.isVariety_joinBlowup) E.modif_joinBlowup.1 hβ).1

  have mmJ_off : ∀ R ∈ jV, (1 : K) ∈ pullback W β R → mmJ' R = (R : Set K) := by
    intro R hR h1
    obtain ⟨hRWJ, ⟨R₀, hR₀, hd0⟩, ⟨R₁, hR₁, hd1⟩⟩ := id hR
    have hpowsub : powIdeal (pullback W β) C₀ R ⊆ R :=
      isCoherentIdeal_subset E.isVariety_joinBlowup (((ChartProperties.idealSheafAxioms k).ops hpbWJ hpbWJ).2.2.1 C₀) hRWJ
    ext x
    constructor
    · intro hx
      refine Seeing.spanIn_subset_of_subset ?_ hx
      rintro y ⟨b, hb, R₀', hR₀', hd0', R₁', hR₁', hd1', G₀, G₁, hG₀, hG₁, rfl | rfl⟩
      · exact hpowsub hb
      · exact R.mul_mem (hpowsub hb) (hunit R hR h1 R₀' hR₀' hd0' R₁' hR₁' hd1' G₀ G₁ hG₀ hG₁).1
    · intro hx
      obtain ⟨G₀, hG₀⟩ := heq₀ R₀ hR₀
      obtain ⟨G₁, hG₁⟩ := heq₁ R₁ hR₁
      have h1m : (1 : K) ∈ mmJ' R := by
        apply Submodule.subset_span
        refine ⟨1, ?_, R₀, hR₀, hd0, R₁, hR₁, hd1, G₀, G₁, hG₀, hG₁, Or.inl rfl⟩
        have := Submodule.pow_mem_pow (Submodule.span R (pullback W β R)) (Submodule.subset_span h1) C₀
        rw [one_pow] at this
        exact this
      have := Submodule.smul_mem (Submodule.span R _) (⟨x, hx⟩ : R) h1m
      rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at this
      exact this
  have mm_P₁ : ∀ R ∈ G.preimageChiNonnegPart₁, G.mergeIdeal m₀ C₀ R = mmJ' R := by
    intro R hR; unfold GluingPairData.mergeIdeal; rw [if_pos hR]
  have notP₁_off : ∀ R ∈ G.preimageChiNonnegPart₀, R ∉ G.preimageChiNonnegPart₁ → (1 : K) ∈ pullback W β R := by
    intro R hR hR1
    by_contra h
    exact hR1 ((hL2i.2.2 R hR.1 h).1 hR)
  have mm_off : ∀ R ∈ G.preimageChiNonnegPart₀, (1 : K) ∈ pullback W β R → G.mergeIdeal m₀ C₀ R = (R : Set K) := by
    intro R hR h1
    by_cases hR1 : R ∈ G.preimageChiNonnegPart₁
    · rw [mm_P₁ R hR1]; exact mmJ_off R (hP01sub ⟨hR, hR1⟩) h1
    · unfold GluingPairData.mergeIdeal; rw [if_neg hR1]
  by_cases hne : G.chiNonnegPart₀.Nonempty
  swap
  ·
    have he : G.chiNonnegPart₀ = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have hP₀e : G.preimageChiNonnegPart₀ = ∅ := by
      ext R; simp only [GluingPairData.preimageChiNonnegPart₀, preimageModel, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, he]
      rintro ⟨-, R₀, hR₀, -⟩; exact hR₀
    have hV01e : G.mergeBlowup m₀ C₀ = ∅ := by show normalizedBlowup G.preimageChiNonnegPart₀ _ = ∅; rw [hP₀e]; exact GluingBlowupData.nbl_empty _
    have htube : {w | 0 ≤ G.χ w} = (∅ : Set (AnalyticFrameLocus W β)) := by
      rw [← E.tube_nonnegPart₀, he]; ext w; simp [tube]
    refine ⟨⟨GluingBlowupData.isCoherentIdeal_of_eq_empty hP₀e _, ?_, ?_⟩, ⟨W'', ⟨J'', hJ'', hW''eq⟩, ?_, ?_, ?_⟩, ⟨oneIdeal, GluingBlowupData.isCoherentIdeal_of_eq_empty he _, ?_, ?_, ?_⟩⟩
    · intro R hR; rw [hP₀e] at hR; exact hR.elim
    · intro R hR; rw [hP₀e] at hR; exact hR.elim
    · rw [hV01e]; exact ⟨Set.empty_subset _, fun R hR => hR.elim⟩
    · rw [hV01e]
      exact ⟨⟨Set.empty_subset _, fun R hR => hR.elim⟩, 1, one_pos, fun R hR => hR.elim,
        fun μ _ R hR => hR.elim⟩
    · intro R hR; rw [hV01e] at hR; exact hR.elim
    · intro R hR; rw [he] at hR; exact hR.elim
    · rw [he, GluingBlowupData.nbl_empty, hV01e]
    · rw [hV01e, htube]; ext w; simp [tube]

  have hVχv : IsNormalVariety G.chiNonnegPart₀ := GluingBlowupData.isVariety_of_isOpenIn E.isVariety_blowup₀ E.Vχ₀o hne
  obtain ⟨R₀e, hR₀e⟩ := hne
  obtain ⟨Re, hRe, hde⟩ := (ChartProperties.normalizedBlowupProperties k).surj E.isVariety_blowup₀ E.modif_joinBlowup_blowup₀ (fun R hR => Seeing.isLocalSubalgebra_of_mem_isVariety E.isVariety_joinBlowup hR) (E.Vχ₀o.1 hR₀e)
  have hP₀v : IsNormalVariety G.preimageChiNonnegPart₀ := GluingBlowupData.isVariety_of_isOpenIn E.isVariety_joinBlowup E.isOpenIn_joinPreimage₀ ⟨Re, hRe, R₀e, hR₀e, hde⟩
  have hP₀W : LiesOver G.preimageChiNonnegPart₀ W := fun R hR => E.modif_joinBlowup.1 R hR.1
  have hpbP : IsCoherentIdeal G.preimageChiNonnegPart₀ (pullback W β) := ((ChartProperties.idealSheafAxioms k).pull_idl E.isVariety_W (isOpenIn_self hP₀v) hP₀W hβ).1
  set U : Model k K := {R ∈ G.preimageChiNonnegPart₀ | (1 : K) ∈ pullback W β R} with hU
  have hUo : IsOpenSubspace U G.preimageChiNonnegPart₀ := ((ChartProperties.idealSheafAxioms k).unit_open (isOpenIn_self hP₀v) hpbP).1

  have hmmIP : IsCoherentIdeal G.preimageChiNonnegPart₀ (G.mergeIdeal m₀ C₀) := by
    apply (ChartProperties.idealSheafAxioms k).loc
    intro R hR
    by_cases hR1 : R ∈ G.preimageChiNonnegPart₁
    · obtain ⟨A, hA, hRA, hAsub⟩ := hP01o.2 R ⟨hR, hR1⟩
      obtain ⟨S, -, hSA, hS0, hS⟩ := hmmI A hA (hAsub.trans hP01sub)
      exact ⟨A, S, hA, hRA, ⟨hSA, fun R' hR' => by rw [mm_P₁ R' (hAsub hR').2]; exact hS R' hR'⟩, hS0⟩
    · obtain ⟨A, hA, hRA, hAsub⟩ := hUo.2 R ⟨hR, notP₁_off R hR hR1⟩
      refine ⟨A, {1}, hA, hRA, ⟨Set.singleton_subset_iff.2 A.one_mem, fun R' hR' => ?_⟩, 1, rfl, one_ne_zero⟩
      rw [mm_off R' (hAsub hR').1 (hAsub hR').2, GluingBlowupData.spanIn_one]
  have hmmCP : IsCosupportedIn G.preimageChiNonnegPart₀ (G.mergeIdeal m₀ C₀) (pullback W β) := by
    intro R hR
    by_cases hR1 : R ∈ G.preimageChiNonnegPart₁
    · rw [mm_P₁ R hR1]; exact hmmC R (hP01sub ⟨hR, hR1⟩)
    · rw [mm_off R hR (notP₁_off R hR hR1)]
      intro x hx
      exact ⟨isCoherentIdeal_subset hP₀v hpbP hR hx, 1, by rw [pow_one]; exact Submodule.subset_span (isCoherentIdeal_subset hP₀v hpbP hR hx)⟩
  have hL2mm : G.MergeIdealCosuppOverB m₀ C₀ := ⟨hmmIP, hmmCP, fun R hR hnB => mm_off R hR (not_not.1 hnB)⟩

  have hnv := (ChartProperties.normalizedBlowupChartDescription k).var hP₀v hmmIP
  have hV01v : IsNormalVariety (G.mergeBlowup m₀ C₀) := hnv.1
  have hU01 : U ⊆ G.mergeBlowup m₀ C₀ := by
    rintro R ⟨hR, h1⟩
    exact ((ChartProperties.normalizedBlowupChartDescription k).of_princ hP₀v hmmIP hR).2 ⟨1, by rw [mm_off R hR h1, GluingBlowupData.spanIn_one]⟩
  have offB_U : ∀ R'' ∈ G.mergeBlowup m₀ C₀, (1 : K) ∈ pullback W β R'' → R'' ∈ U := by
    intro R'' hR'' h1
    obtain ⟨RP, hRP, -, -, -, -, -, -, hd⟩ := id hR''
    obtain ⟨RW, hRW, hdW⟩ := hP₀W RP hRP
    have hR''l : IsLocalSubalgebra R'' := Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR''
    have h1W : (1 : K) ∈ β RW := one_mem_of_one_mem_pull E.isVariety_W hβ hRW hR''l (Seeing.dominates_trans hd hdW) h1
    have h1P : (1 : K) ∈ pullback W β RP := Submodule.subset_span ⟨RW, hRW, hdW, h1W⟩
    have hRPV := hU01 ⟨hRP, h1P⟩
    have : R'' = RP := (ChartProperties.normalVarietyProperties k).dom_eq hV01v hR'' hRPV hR''l (Seeing.dominates_refl R'') hd
    rw [this]; exact ⟨hRP, h1P⟩
  have hUW₀ : U ⊆ G.normalizedBlowup₀ := fun R hR => ((hW₀pts R).1 ((hWJpts R).2 ⟨hR.1.1, hR.2⟩)).1
  have hUW'' : U ⊆ W'' := fun R hR => by
    rw [hW''eq]; exact ((hW''pts R).1 ((hWJpts R).2 ⟨hR.1.1, hR.2⟩)).1
  have hUVχ : U ⊆ G.chiNonnegPart₀ := by
    rintro R ⟨⟨hRWJ, R₀, hR₀, hd⟩, h1⟩
    have : R = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq E.isVariety_blowup₀ (hUW₀ ⟨⟨hRWJ, R₀, hR₀, hd⟩, h1⟩) (E.Vχ₀o.1 hR₀)
      (Seeing.isLocalSubalgebra_of_mem_isVariety E.isVariety_joinBlowup hRWJ) (Seeing.dominates_refl R) hd
    rw [this]; exact hR₀
  have hUoW₀ : IsOpenSubspace U G.normalizedBlowup₀ := ⟨hUW₀, fun R hR => hUo.2 R hR⟩
  have hUoW'' : IsOpenSubspace U W'' := ⟨hUW'', fun R hR => hUo.2 R hR⟩
  have hUPG : IsPreGood D X W'' U :=
    (preGoodIndependentOfModel k K D X G.normalizedBlowup₀ W'' U hX.1 hW₀M hW''M hUoW₀ hUoW'').1
      (GluingBlowupData.isPreGood_of_subset hPG₀ hUoW₀ (hUVχ.trans (GluingBlowupData.posPart_subset _ _ _)))

  set V₁' := normalizedBlowup (G.preimageChiNonnegPart₀ ∩ G.preimageChiNonnegPart₁) mmJ' with hV₁'
  have hV₁' : V₁' ⊆ normalizedBlowup jV mmJ' ∧ IsOpenSubspace V₁' W'' ∧
      V₁' = {R' ∈ G.mergeBlowup m₀ C₀ | ∃ R ∈ G.preimageChiNonnegPart₀ ∩ G.preimageChiNonnegPart₁, Dominates R' R} := by
    by_cases h01 : (G.preimageChiNonnegPart₀ ∩ G.preimageChiNonnegPart₁).Nonempty
    · obtain ⟨R, hR⟩ := h01
      have hjVv : IsNormalVariety jV := GluingBlowupData.isVariety_of_isOpenIn E.isVariety_joinBlowup hjVo ⟨R, hP01sub hR⟩
      have ho1 : IsOpenSubspace (G.preimageChiNonnegPart₀ ∩ G.preimageChiNonnegPart₁) jV := ⟨hP01sub, hP01o.2⟩
      have ho2 : IsOpenSubspace (G.preimageChiNonnegPart₀ ∩ G.preimageChiNonnegPart₁) G.preimageChiNonnegPart₀ := ⟨Set.inter_subset_left, hP01o.2⟩
      have res1 := (ChartProperties.normalizedBlowupChartDescription k).res hjVv hmmI ho1
      have res2 := (ChartProperties.normalizedBlowupChartDescription k).res hP₀v hmmIP ho2
      have hcg : normalizedBlowup (G.preimageChiNonnegPart₀ ∩ G.preimageChiNonnegPart₁) (G.mergeIdeal m₀ C₀) = V₁' := (ChartProperties.normalizedBlowupChartDescription k).congr (fun R hR => mm_P₁ R hR.2)
      refine ⟨?_, ⟨?_, res1.2.2⟩, ?_⟩
      · rw [hV₁', res1.1]; exact fun R h => h.1
      · exact fun R h => hO''.1 (by rw [hV₁', res1.1] at h; exact h.1)
      · rw [← hcg, res2.1]; rfl
    · have he : G.preimageChiNonnegPart₀ ∩ G.preimageChiNonnegPart₁ = ∅ := Set.not_nonempty_iff_eq_empty.1 h01
      have hV₁'e : V₁' = ∅ := by rw [hV₁', he]; exact GluingBlowupData.nbl_empty _
      rw [hV₁'e]
      refine ⟨Set.empty_subset _, ⟨Set.empty_subset _, fun R hR => hR.elim⟩, ?_⟩
      ext R; simp only [Set.mem_empty_iff_false, false_iff, Set.mem_ofPred_eq, he]
      rintro ⟨-, R', hR', -⟩; exact hR'
  have hdecomp : G.mergeBlowup m₀ C₀ = V₁' ∪ U := by
    apply Set.Subset.antisymm
    · intro R'' hR''
      obtain ⟨RP, hRP, -, -, -, -, -, -, hd⟩ := id hR''
      by_cases hRP1 : RP ∈ G.preimageChiNonnegPart₁
      · left; rw [hV₁'.2.2]; exact ⟨hR'', RP, ⟨hRP, hRP1⟩, hd⟩
      · right
        have h1P := notP₁_off RP hRP hRP1
        have hRPV := hU01 ⟨hRP, h1P⟩
        have : R'' = RP := (ChartProperties.normalVarietyProperties k).dom_eq hV01v hR'' hRPV (Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR'') (Seeing.dominates_refl R'') hd
        rw [this]; exact ⟨hRP, h1P⟩
    · rintro R (hR | hR)
      · rw [hV₁'.2.2] at hR; exact hR.1
      · exact hU01 hR
  have hV₁'PG : IsPreGood D X W'' V₁' := GluingBlowupData.isPreGood_of_subset hPG'' hV₁'.2.1 hV₁'.1
  have hV01o : IsOpenSubspace (G.mergeBlowup m₀ C₀) W'' := by rw [hdecomp]; exact GluingBlowupData.isOpenIn_union hV₁'.2.1 hUoW''
  have hV01PG : IsPreGood D X W'' (G.mergeBlowup m₀ C₀) := by
    rw [hdecomp]; exact GluingBlowupData.isPreGood_union hX.1 hW''M hV₁'PG hUPG
  have hL2V01 : G.MergeBlowupPreGoodInModel m₀ C₀ W'' := by
    refine ⟨⟨J'', hJ'', hW''eq⟩, hV01o, hV01PG, ?_⟩
    intro R'' hR'' R₀ hR₀ hd0 g₀ hg₀
    refine ⟨fun hnB => ?_, fun R₁ hR₁ hd1 g₁ hg₁ => ?_⟩
    · have hRU := offB_U R'' hR'' (not_not.1 hnB)
      have : R₀ = R'' := (ChartProperties.normalVarietyProperties k).dom_eq E.isVariety_blowup₀ (hPG₀.1.1 hR₀) (hUW₀ hRU)
        (Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR'') hd0 (Seeing.dominates_refl R'')
      subst this
      exact (isDeltaLocalEquation_iff_of_common_open E.isVariety_blowup₀ hW''v hUoW₀ hUoW'' hRU g₀).1 hg₀
    · have hnbl : R'' ∈ normalizedBlowup jV mmJ' := by
        rw [hdecomp] at hR''
        rcases hR'' with h | h
        · exact hV₁'.1 h
        · have hjv : R'' ∈ jV := ⟨h.1.1, ⟨R₀, hR₀, hd0⟩, ⟨R₁, hR₁, hd1⟩⟩
          have hjVv : IsNormalVariety jV := GluingBlowupData.isVariety_of_isOpenIn E.isVariety_joinBlowup hjVo ⟨R'', hjv⟩
          exact ((ChartProperties.normalizedBlowupChartDescription k).of_princ hjVv hmmI hjv).2 ⟨1, by rw [mmJ_off R'' hjv h.2, GluingBlowupData.spanIn_one]⟩
      exact hrel'' R'' hnbl R₀ hR₀ hd0 R₁ hR₁ hd1 g₀ g₁ hg₀ hg₁

  have hVχW : LiesOver G.chiNonnegPart₀ W := fun R hR => E.modif_blowup₀.1 R (E.Vχ₀o.1 hR)
  have hJ₁p := (ChartProperties.idealSheafAxioms k).pull_idl E.isVariety_W (isOpenIn_self hVχv) hVχW hJ₁.1
  have hp0 : IsCoherentIdeal G.normalizedBlowup₀ (pullback W G.modelIdeal₁) := ((ChartProperties.idealSheafAxioms k).pull_idl E.isVariety_W (isOpenIn_self E.isVariety_blowup₀) E.modif_blowup₀.1 hJ₁.1).1
  have e0 : G.normalizedBlowupMul = normalizedBlowup G.normalizedBlowup₀ (pullback W G.modelIdeal₁) := ((ChartProperties.normalizedBlowupProperties k).mul E.isVariety_W hJ₀.1 hJ₁.1).1
  have hP₀eq : normalizedBlowup G.chiNonnegPart₀ (pullback W G.modelIdeal₁) = G.preimageChiNonnegPart₀ := by
    rw [((ChartProperties.normalizedBlowupChartDescription k).res E.isVariety_blowup₀ hp0 E.Vχ₀o).1, ← e0]; rfl
  have hmm' : IsCoherentIdeal (normalizedBlowup G.chiNonnegPart₀ (pullback W G.modelIdeal₁)) (G.mergeIdeal m₀ C₀) := by rw [hP₀eq]; exact hmmIP
  obtain ⟨d₀, hd₀⟩ := (ChartProperties.normalizedBlowupComp k) hVχv hJ₁p.1 hmm'
  set a : IdealSheaf k K := extendByClosure (normalizedBlowup G.chiNonnegPart₀ (pullback W G.modelIdeal₁))
    (mulIdeal (powIdeal (pullback G.chiNonnegPart₀ (pullback W G.modelIdeal₁)) d₀) (G.mergeIdeal m₀ C₀)) with ha
  have hnJ := (ChartProperties.normalizedBlowupChartDescription k).var hVχv hJ₁p.1
  have hOJ : LiesOver (normalizedBlowup G.chiNonnegPart₀ (pullback W G.modelIdeal₁)) G.chiNonnegPart₀ := hnJ.2.1.1
  have hpJ := (ChartProperties.idealSheafAxioms k).pull_idl hVχv (isOpenIn_self hnJ.1) hOJ hJ₁p.1
  have hpow : IsCoherentIdeal (normalizedBlowup G.chiNonnegPart₀ (pullback W G.modelIdeal₁)) (powIdeal (pullback G.chiNonnegPart₀ (pullback W G.modelIdeal₁)) d₀) :=
    ((ChartProperties.idealSheafAxioms k).ops hpJ.1 hpJ.1).2.2.1 d₀
  have hmulI := ((ChartProperties.idealSheafAxioms k).ops hpow hmm').1
  have hcg := (ChartProperties.closureExtensionProperties k) hVχv hnJ.1 hmulI
  have haI : IsCoherentIdeal G.chiNonnegPart₀ a := hcg.1
  have hπ : IsCoherentIdeal G.chiNonnegPart₀ (pullback W β) := ((ChartProperties.idealSheafAxioms k).pull_idl E.isVariety_W (isOpenIn_self hVχv) hVχW hβ).1
  have hpp : ∀ S ∈ normalizedBlowup G.chiNonnegPart₀ (pullback W G.modelIdeal₁), pullback G.chiNonnegPart₀ (pullback W β) S = pullback W β S := fun S hS =>
    (ChartProperties.idealSheafAxioms k).pull_pull E.isVariety_W hVχv hVχW (Seeing.isLocalSubalgebra_of_mem_isVariety hnJ.1 hS) (hOJ S hS)
  have hacos : IsCosupportedIn G.chiNonnegPart₀ a (pullback W β) := by
    apply hcg.2.2.1 (pullback W β) hπ
    have hcJ : IsCosupportedIn G.chiNonnegPart₀ (pullback W G.modelIdeal₁) (pullback W β) := hJ₁p.2.1 β hJ₁.2
    have hcJ' : IsCosupportedIn (normalizedBlowup G.chiNonnegPart₀ (pullback W G.modelIdeal₁)) (pullback G.chiNonnegPart₀ (pullback W G.modelIdeal₁)) (pullback W β) := by
      intro S hS; rw [← hpp S hS]; exact hpJ.2.1 _ hcJ S hS
    have hcpow := ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hnJ.1) hpJ.1 hpJ.1 hcJ').2.2.2.1 d₀
    have hcmm : IsCosupportedIn (normalizedBlowup G.chiNonnegPart₀ (pullback W G.modelIdeal₁)) (G.mergeIdeal m₀ C₀) (pullback W β) := by rw [hP₀eq]; exact hmmCP
    have hcmul := ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hnJ.1) hpow hmm' hcpow).1 hcmm
    intro S hS; rw [hpp S hS]; exact hcmul S hS
  have hanbl : normalizedBlowup G.chiNonnegPart₀ a = G.mergeBlowup m₀ C₀ := by
    rw [ha, (hd₀ d₀ le_rfl).2, hP₀eq]; rfl
  obtain ⟨-, -, -, -, -, -, htb⟩ := exists_isFrameSupportedIdeal_nbl_nbl_closeUp hX hF hJ₀ E.Vχ₀o haI hacos
  refine ⟨hL2mm, ⟨W'', hL2V01⟩, ⟨a, haI, hacos, hanbl, ?_⟩⟩
  rw [← hanbl, htb, E.tube_nonnegPart₀]

end Foliation.Curves.GlobalStep
