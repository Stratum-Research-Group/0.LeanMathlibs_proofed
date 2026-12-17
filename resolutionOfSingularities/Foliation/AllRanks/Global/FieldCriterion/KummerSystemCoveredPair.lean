import Foliation.AllRanks.Global.FieldCriterion.NormalizedBlowupOpenOfType
import Foliation.AllRanks.Global.EtaleSpreading.BadLocusIsFrame

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness FieldCriterion Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem kummerChart_isNormalDomE (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (hD : KummerCharts.IsKummerDatum K A piA G m h e) :
    Stages.IsNormalDomE (KummerCharts.kummerChart K A G m h e) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs, hspan⟩ := KummerCharts.kummerChart_finite K A piA G m h e hD
    obtain ⟨t0, ht0⟩ := hD.fg
    refine ⟨t0 ∪ s, le_antisymm ?_ ?_⟩
    · rw [Algebra.adjoin_le_iff]
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · have hxA : x ∈ A := by rw [← ht0]; exact Algebra.subset_adjoin hx
        exact KummerCharts.le_kummerChart K A G m h e hD.mem_functionField hxA
      · exact hs x hx
    · intro x hx
      have hx' := hspan x hx
      refine Submodule.span_induction (p := fun x _ => x ∈ Algebra.adjoin k ((t0 ∪ s : Finset E) : Set E))
        (fun y hy => Algebra.subset_adjoin (by simp [hy])) (zero_mem _) (fun _ _ _ _ h1 h2 => add_mem h1 h2) ?_ hx'
      intro a y _ hy
      have ha : (a : E) ∈ Algebra.adjoin k ((t0 ∪ s : Finset E) : Set E) := by
        have : (a : E) ∈ Algebra.adjoin k (t0 : Set E) := by rw [ht0]; exact a.2
        exact Algebra.adjoin_mono (by simp) this
      have : a • y = (a : E) * y := rfl
      rw [this]; exact mul_mem ha hy
  · intro x hxF hxi
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hxF
    exact (KummerCharts.isIntegrallyClosed_subalgebra_iff _).1 (KummerCharts.kummerChart_isIntegrallyClosed K A G m h e) _ hxi
      ⟨a, ha, b, hb, hb0, rfl⟩

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem not_overB_of_pointOffZ (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {U : Model k K} (hU : ff.IsFrameOpen U)
    {R : Subalgebra k K} (hR : R ∈ U) (hoff : Stages.PointOffZ K X π R) : ¬ ff.IsOverResidualLocus R := by
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hX : IsNormalVariety X := h0.2.2.2.2.1
  have hUv : IsNormalVariety U := isNormalVariety_of_isFrameOpen' K F X π ff hU ⟨R, hR⟩
  have hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := isLocalSubalgebra_of_mem_variety hUv hR
  obtain ⟨R₀', hR₀'X, hdo, h1⟩ := hoff
  obtain ⟨R₀, hR₀, hd⟩ := exists_mem_W_dominated_of_isFrameOpen K F X π ff hU hR
  unfold FrameData.IsOverResidualLocus
  rw [not_not]
  rcases Set.eq_empty_or_nonempty ff.residualLocus with hB | hB
  · apply Submodule.subset_span
    refine ⟨R₀, hR₀, hd, one_mem _, fun R' hR'W _ hξ hV' => ?_⟩
    have hmem : R' ∈ ff.residualLocus := ⟨⟨hR'W, hξ⟩, hV'⟩
    rw [hB] at hmem; exact absurd hmem (Set.notMem_empty _)
  · have hFr := ((EtaleSpreading.badLocusClosedInCentre K F X π) h0 ff).2.2.2.2 hB
    have hW0 : pullback X π R₀ ⊆ radical R₀ (ff.β R₀) := hFr.2.2.2.1 R₀ hR₀
    have hR₀l : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R₀ := isLocalSubalgebra_of_mem_variety ff.isNormalVariety hR₀
    obtain ⟨R₁, hR₁, hd1⟩ := exists_dominated_of_isFrameOpen ff hU R hR

    obtain ⟨J', -, -, hWeq, -⟩ := ff.isNormalizedBlowupModel
    have hR₀' := hR₀
    rw [hWeq] at hR₀'
    obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd2⟩ := hR₀'
    have hRR₂ : Dominates R R₂ := dominates_trans_of_dominates hd hd2
    have he : R₂ = R₀' := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).dom_eq hX hR₂ hR₀'X hRl hRR₂ hdo
    have h1π : (1 : K) ∈ pullback X π R₀ := Submodule.subset_span ⟨R₂, hR₂, hd2, he ▸ h1⟩
    obtain ⟨-, n, hn⟩ := hW0 h1π
    rw [one_pow] at hn
    rw [pull_eq_of_dominates ff.isNormalVariety subset_rfl ff.β hRl hR₀ hd]
    rw [← spanIn_spanIn_of_le' hd.1 (ff.β R₀)]
    exact Submodule.subset_span hn

theorem isEtaleOverAt_kummerChart_listOnBlowup_of_offZ (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {A : Subalgebra k K} {h : Fin La.length → K} {A' : Subalgebra k K} {m : Fin Mb.length → K}
    (hTA : IsTrivializedAffine V La A h) (hA'c : IsAffineChart A') (hA'sub : spec A' ⊆ normalizedBlowup V af) (hAA' : A ≤ A')
    (hm : ∀ c', m c' ≠ 0 ∧ ∀ R ∈ spec A', Mb.divisor c' R = spanIn R {m c'})
    (Q : Ideal (frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m))) (hQ : Q.IsPrime)
    (hoff : Stages.PrimeOffZ K X π (frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m)) Q) :
    Stages.IsEtaleOverAt (frameKummerChart ff A La h) (frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m)) (Stages.idealSet Q) := by
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hX : IsNormalVariety X := h0.2.2.2.2.1
  obtain ⟨hYo, hoffB, -⟩ := nbl_isFrameOpen_isFrameList_listOnBlowup K F X π h0 ff hD
  have hA'B : Statement.mapToExtension K A' ≤ frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m) :=
    KummerCharts.le_kummerChart K (Statement.mapToExtension K A') _ _ _ _ (mem_of_mem_toE K A')
  obtain ⟨p₁, hp₁, hl1⟩ := exists_liesOver_localizationAt_of_toE_le K hA'B hQ
  have hRY : Desingularization.LogRegularModels.localizationAt A' p₁ ∈ normalizedBlowup V af := hA'sub ⟨p₁, hp₁, rfl⟩
  obtain ⟨R, hRX, hlR, h1⟩ := hoff
  obtain ⟨R₁, hR₁X, hd1⟩ := exists_dominated_of_isFrameOpen ff hYo _ hRY
  have hl1' : Stages.LiesOverPoint K _ Q R₁ := dominates_trans_of_dominates hl1 (dominates_toE_toE K hd1)
  have he : R₁ = R := eq_of_liesOver_of_liesOver K X hX R₁ hR₁X R hRX _ Q hQ hl1' hlR
  have hoffY : Stages.PointOffZ K X π (Desingularization.LogRegularModels.localizationAt A' p₁) := ⟨R, hRX, he ▸ hd1, h1⟩
  have hnot : ¬ ff.IsOverResidualLocus (Desingularization.LogRegularModels.localizationAt A' p₁) := not_overB_of_pointOffZ K F X π h0 ff hYo hRY hoffY
  have hRV : Desingularization.LogRegularModels.localizationAt A' p₁ ∈ V := ((hoffB _).1 ⟨hRY, hnot⟩).1
  have hOm : Desingularization.LogRegularModels.localizationAt A' p₁ ∈ invertibleLocus V af Mb :=
    ⟨hRV, ⟨1, one_ne_zero, spanIn_one_of_not_overB K F X π ff hD.1.1.1 hD.2.1 hD.2.2.1 hRV hnot⟩,
      fun R' hR' hd' c => (hD.2.2.2.1.2 c).2.1 R' hR' (not_overB_of_dominates' K F X π ff hd' hnot)⟩
  exact isEtaleOverAt_kummerChart_over_om K F X π h0 hKD ff hD hTA hA'c hA'sub hAA' hm Q hQ hRY hl1 hRV (dominates_self _) hOm

theorem isTrivializedAffine_listOnBlowup (h0 : FoliationSetting K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {A : Subalgebra k K} {h : Fin La.length → K} {A' : Subalgebra k K} {m : Fin Mb.length → K}
    (hTA : IsTrivializedAffine V La A h) (hA'c : IsAffineChart A') (hA'sub : spec A' ⊆ normalizedBlowup V af) (hAA' : A ≤ A')
    (hm : ∀ c', m c' ≠ 0 ∧ ∀ R ∈ spec A', Mb.divisor c' R = spanIn R {m c'}) :
    IsTrivializedAffine (normalizedBlowup V af) (listOnBlowup V La Mb) A' (Fin.append h m) := by
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  refine ⟨hA'c, hA'sub, fun a => ?_⟩
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · show Fin.append h m (Fin.castAdd Mb.length i) ≠ 0 ∧ ∀ R ∈ spec A',
      (listOnBlowup V La Mb).divisor (Fin.castAdd Mb.length i) R = spanIn R {Fin.append h m (Fin.castAdd Mb.length i)}
    erw [Fin.append_left]
    refine ⟨(hTA.2.2 i).1, ?_⟩
    intro R hR
    obtain ⟨q, hq, rfl⟩ := hR
    have hdq := dominates_localizationAt_comap' hAA' hq
    have hpt : Desingularization.LogRegularModels.localizationAt A (q.comap (Subalgebra.inclusion hAA')) ∈ spec A := ⟨_, Ideal.IsPrime.comap _, rfl⟩
    have hVv : IsNormalVariety V := isNormalVariety_of_isFrameOpen' K F X π ff hD.1.1.1 ⟨_, hTA.2.1 hpt⟩
    have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (Desingularization.LogRegularModels.localizationAt A' q) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 ⟨q, hq, rfl⟩).1
    show (DivisorList.concat (La.pullback V) Mb).divisor (Fin.castAdd Mb.length i) (Desingularization.LogRegularModels.localizationAt A' q) = _
    simp only [DivisorList.concat, DivisorList.pullback]
    erw [Fin.append_left]
    rw [pull_eq_of_dominates hVv subset_rfl (La.divisor i) hloc (hTA.2.1 hpt) hdq, (hTA.2.2 i).2 _ hpt]
    exact spanIn_spanIn_of_le' hdq.1 {h i}
  · show Fin.append h m (Fin.natAdd La.length j) ≠ 0 ∧ ∀ R ∈ spec A',
      (listOnBlowup V La Mb).divisor (Fin.natAdd La.length j) R = spanIn R {Fin.append h m (Fin.natAdd La.length j)}
    erw [Fin.append_right]
    refine ⟨(hm j).1, fun R hR => ?_⟩
    show (DivisorList.concat (La.pullback V) Mb).divisor (Fin.natAdd La.length j) R = _
    simp only [DivisorList.concat]
    erw [Fin.append_right]
    exact (hm j).2 R hR

theorem frameKummerChart_le_frameKummerChart_listOnBlowup (ff : FrameData K F X π) {V : Model k K} {La Mb : DivisorList k K} {A A' : Subalgebra k K}
    (hAA' : A ≤ A') (h : Fin La.length → K) (m : Fin Mb.length → K) :
    frameKummerChart ff A La h ≤ frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m) := by
  have hroots : KummerCharts.kummerRoots (toEFamily ff.equations) ff.rootDegree (toEFamily (Fin.append h m)) (listOnBlowup V La Mb).order =
      KummerCharts.kummerRoots (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order ∪ {x | ∃ c', x ^ Mb.order c' = toEFamily m c'} := by
    rw [toEFamily_append]; exact KummerCharts.kummerRoots_append _ _ _ _ _ _
  rintro x ⟨hxi, hxF⟩
  exact ⟨KummerCharts.isIntegral_mono_subalgebra (Subalgebra.map_mono hAA') hxi,
    KummerCharts.kummerField_mono K _ _ _ _ _ _ (fun y hy => (Set.ext_iff.1 hroots y).2 (Or.inl hy)) x hxF⟩

open Stages in

def KummerCoveredPairSeparatednessClauses (Y : Model k K) (CS : Stages.ChartSystem k E K) : Prop :=
  (∀ c c' (σ : E ≃ₐ[K] E),
    (∀ P : Ideal (Stages.normE (Algebra.adjoin k ((CS.chart c : Set E) ∪ Stages.autImage K σ (CS.chart c')))), P.IsPrime →
      Stages.IsEtaleOverAt (CS.chart c) (Stages.normE (Algebra.adjoin k ((CS.chart c : Set E) ∪ Stages.autImage K σ (CS.chart c')))) (Stages.idealSet P) ∧
      Stages.IsEtaleOverAt (Stages.autImage K σ (CS.chart c')) (Stages.normE (Algebra.adjoin k ((CS.chart c : Set E) ∪ Stages.autImage K σ (CS.chart c')))) (Stages.idealSet P)) ∧
    ∀ P : Ideal (Stages.normE (Algebra.adjoin k ((CS.admissibleCover c : Set E) ∪ Stages.autImage K σ (CS.admissibleCover c')))), P.IsPrime →
      Stages.IsEtaleOverAt (CS.admissibleCover c) (Stages.normE (Algebra.adjoin k ((CS.admissibleCover c : Set E) ∪ Stages.autImage K σ (CS.admissibleCover c')))) (Stages.idealSet P) ∧
      Stages.IsEtaleOverAt (Stages.autImage K σ (CS.admissibleCover c')) (Stages.normE (Algebra.adjoin k ((CS.admissibleCover c : Set E) ∪ Stages.autImage K σ (CS.admissibleCover c')))) (Stages.idealSet P)) ∧
  (∀ c c' (Q : Ideal (CS.chart c)) (Q' : Ideal (CS.chart c')), Q.IsPrime → Q'.IsPrime → ∀ R ∈ Y,
    Stages.LiesOverPoint K (CS.chart c) Q R → Stages.LiesOverPoint K (CS.chart c') Q' R →
    ∃ σ : E ≃ₐ[K] E, ∃ A'' B'' : Subalgebra k E, ∃ Q'' : Ideal B'', Q''.IsPrime ∧
      CS.admissibleCover c ≤ A'' ∧ Stages.autImage K σ (CS.admissibleCover c') ≤ A'' ∧ A'' ≤ B'' ∧ CS.chart c ≤ B'' ∧ Stages.autImage K σ (CS.chart c') ≤ B'' ∧
      Stages.IsNormalDomE A'' ∧ Stages.IsNormalDomE B'' ∧
      Stages.idealSet Q'' ∩ (CS.chart c : Set E) = Stages.idealSet Q ∧ Stages.idealSet Q'' ∩ (Stages.autImage K σ (CS.chart c') : Set E) = σ '' Stages.idealSet Q' ∧
      Stages.IsEtaleOverAt (CS.chart c) B'' (Stages.idealSet Q'') ∧ Stages.IsEtaleOverAt (Stages.autImage K σ (CS.chart c')) B'' (Stages.idealSet Q'') ∧
      Stages.IsEtaleOverAt (CS.admissibleCover c) A'' (Stages.idealSet Q'' ∩ (A'' : Set E)) ∧ Stages.IsEtaleOverAt (Stages.autImage K σ (CS.admissibleCover c')) A'' (Stages.idealSet Q'' ∩ (A'' : Set E))) ∧
  ∀ c (Q : Ideal (CS.chart c)), Q.IsPrime → ∀ R ∈ Y, Stages.LiesOverPoint K (CS.chart c) Q R →
    ∃ M : Ideal (Stages.integralClosureIn K R (IntermediateField.adjoin k (CS.chart c : Set E))), M.IsMaximal ∧
      Stages.locE (CS.chart c) Q = Stages.locE (Stages.integralClosureIn K R (IntermediateField.adjoin k (CS.chart c : Set E))) M

theorem isCoveredPair_of_isKummerChartSystem_of_etale_of_good (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {CS : Stages.ChartSystem k E K} (hK : IsKummerChartSystem K F X π ff V La af Mb CS)
    (hMV : ∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace V W) (hMY : ∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace (normalizedBlowup V af) W)
    (hAdmEt : ∀ c (Q : Ideal (CS.admissibleCover c)), Q.IsPrime → Stages.PrimeOffZ K X π (CS.admissibleCover c) Q →
      Stages.IsEtaleOverAt (Statement.mapToExtension K (CS.base c)) (CS.admissibleCover c) (Stages.idealSet Q))
    (hGood : ∀ c, goodAdmissibleCoverFn K F X π (CS.admissibleCover c))
    (hCov : ∀ R ∈ normalizedBlowup V af, ∃ c, ∃ Q : Ideal (CS.chart c), Q.IsPrime ∧ Stages.LiesOverPoint K (CS.chart c) Q R)
    (hRest : KummerCoveredPairSeparatednessClauses K (normalizedBlowup V af) CS) :
    Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS := by
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hYo, hoffB, hLY⟩ := nbl_isFrameOpen_isFrameList_listOnBlowup K F X π h0 ff hD
  have hVo : ff.IsFrameOpen V := hD.1.1.1
  refine ⟨h0.2.2.2.2.2.2.2.2.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.2.1, hMV, hMY, ?_, ?_, ?_, ?_, ⟨?_, hCov⟩, hRest⟩
  · rintro R ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩
    exact ⟨R₀, hR₀, hd⟩
  · intro R hR hoff
    exact ((hoffB R).1 ⟨hR, not_overB_of_pointOffZ K F X π h0 ff hYo hR hoff⟩).1
  · intro R hR hoff
    exact ((hoffB R).2 ⟨hR, not_overB_of_pointOffZ K F X π h0 ff hVo hR hoff⟩).1
  · intro c
    obtain ⟨A, h, A', m, hTA, -, hA'c, hA'sub, hAA', hm, hbase, hAc, hBc⟩ := hK c
    have hG := hGood c
    have hE := hAdmEt c
    rw [hbase] at hE ⊢
    rw [hAc] at hG hE ⊢
    rw [hBc]
    have hKDA := hKD h0 ff V La A h hD.1.1 hTA
    have hKDB := hKD h0 ff (normalizedBlowup V af) (listOnBlowup V La Mb) A' (Fin.append h m) hLY
      (isTrivializedAffine_listOnBlowup K F X π h0 ff hD hTA hA'c hA'sub hAA' hm)
    refine ⟨hTA.1, hTA.2.1, ⟨KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ (mem_of_mem_toE K A),
      kummerChart_isNormalDomE K _ _ _ _ _ _ hKDA, fun x hx => hx.1, hE⟩, hG, trivial,
      frameKummerChart_le_frameKummerChart_listOnBlowup K F X π ff hAA' h m, kummerChart_isNormalDomE K _ _ _ _ _ _ hKDB,
      fun Q hQ hoff => isEtaleOverAt_kummerChart_listOnBlowup_of_offZ K F X π h0 hKD ff hD hTA hA'c hA'sub hAA' hm Q hQ hoff⟩
  · intro c
    obtain ⟨A, h, A', m, -, -, -, hA'sub, -, -, -, -, hBc⟩ := hK c
    rw [hBc]
    intro Q hQ
    have hA'B : Statement.mapToExtension K A' ≤ frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m) :=
      KummerCharts.le_kummerChart K (Statement.mapToExtension K A') _ _ _ _ (mem_of_mem_toE K A')
    obtain ⟨p, hp, hl⟩ := exists_liesOver_localizationAt_of_toE_le K hA'B hQ
    exact ⟨_, hA'sub ⟨p, hp, rfl⟩, hl⟩

end Foliation.AllRanks.Global.FieldCriterion
