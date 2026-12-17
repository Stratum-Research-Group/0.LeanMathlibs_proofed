import Foliation.AllRanks.Global.LocalGoodness.ListedPieceRestriction

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def GoodStarKummerChartLocal (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) :
    Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (A : Subalgebra k K)
    (h : Fin La.length → K), IsFrameList ff V La → IsTrivializedAffine V La A h →
    (∀ R ∈ spec A, ∃ f ∈ A, IsUnitIn R f ∧
      InvariantIdeals.IsFoliationGoodProjective K F (frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.away A f) La h) (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A f))) →
    InvariantIdeals.IsFoliationGoodProjective K F (frameKummerChart ff A La h) (piGens K X π A)

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem isTrivializedAffine_away_of_subset [Desingularization.PerfectBaseField k] {V V₁ : Model k K} {La : DivisorList k K} {A : Subalgebra k K}
    {h : Fin La.length → K} (hAh : IsTrivializedAffine V La A h) {f : K} (hf : f ∈ A) (hf0 : f ≠ 0)
    (hsub : spec (Desingularization.SemistableReduction.BirationalAlgebra.away A f) ⊆ V₁) (hD : ∀ a, ∀ R ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away A f), La.divisor a R = spanIn R {h a}) :
    IsTrivializedAffine V₁ La (Desingularization.SemistableReduction.BirationalAlgebra.away A f) h :=
  ⟨((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).away_chart hAh.1 hf hf0).1, hsub, fun a => ⟨(hAh.2.2 a).1, hD a⟩⟩

theorem spec_away_le [Desingularization.PerfectBaseField k] {A : Subalgebra k K} (hA : IsAffineChart A) {f : K} (hf : f ∈ A) (hf0 : f ≠ 0) :
    spec (Desingularization.SemistableReduction.BirationalAlgebra.away A f) ⊆ spec A := by
  rw [((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).away_chart hA hf hf0).2]
  exact fun R hR => hR.1

theorem listedPiece_union_of_goodStarKummerChartLocal (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (hLoc : GoodStarKummerChartLocal K F X π) : ListedPieceUnion K F X π := by
  intro hS ff W' Va Vb La _ _ hVa hVb hL hPa hPb
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  refine ⟨hL, fun A h hAh => hLoc hS ff (Va ∪ Vb) La A h hL hAh fun R hR => ?_⟩
  rcases hAh.2.1 hR with hRa | hRb
  · obtain ⟨f, hfA, hfR, hfV⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).basis hVa hRa hAh.1 hR
    exact ⟨f, hfA, hfR, hPa.2 _ h (isTrivializedAffine_away_of_subset hAh hfA hfR.2.1 hfV
      fun a R' hR' => (hAh.2.2 a).2 R' (spec_away_le hAh.1 hfA hfR.2.1 hR'))⟩
  · obtain ⟨f, hfA, hfR, hfV⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).basis hVb hRb hAh.1 hR
    exact ⟨f, hfA, hfR, hPb.2 _ h (isTrivializedAffine_away_of_subset hAh hfA hfR.2.1 hfV
      fun a R' hR' => (hAh.2.2 a).2 R' (spec_away_le hAh.1 hfA hfR.2.1 hR'))⟩

theorem not_isOverResidualLocus_of_mem_adaptedNbhd [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {R : Subalgebra k K} (hR : R ∈ ff.Vξ) :
    ¬ ff.IsOverResidualLocus R := by
  unfold FrameData.IsOverResidualLocus
  rw [not_not]
  refine Submodule.subset_span ⟨R, ff.isOpenIn_adaptedNbhd.1 hR, ⟨le_rfl, subset_rfl⟩, R.one_mem, ?_⟩
  intro R' hR'W hRR' _ hR'V
  exfalso
  obtain ⟨A, hA, hRA, hAV⟩ := ff.isOpenIn_adaptedNbhd.2 R hR
  exact hR'V (hAV ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).chart_mem ff.isNormalVariety (hAV.trans ff.isOpenIn_adaptedNbhd.1) hR'W
    ((Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hRA).trans hRR')))

theorem one_mem_β_of_mem_adaptedNbhd [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {R : Subalgebra k K} (hR : R ∈ ff.Vξ) :
    (1 : K) ∈ ff.β R := by
  refine ⟨R.one_mem, fun R' hR'W hRR' _ hR'V => ?_⟩
  exfalso
  obtain ⟨A, hA, hRA, hAV⟩ := ff.isOpenIn_adaptedNbhd.2 R hR
  exact hR'V (hAV ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).chart_mem ff.isNormalVariety (hAV.trans ff.isOpenIn_adaptedNbhd.1) hR'W
    ((Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hRA).trans hRR')))

theorem mem_bModel_of_mem_adaptedNbhd [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {W' : Model k K} (hW' : IsFrameBlowupModel ff.model ff.β W')
    {R : Subalgebra k K} (hR : R ∈ ff.Vξ) : R ∈ W' := by
  obtain ⟨J, ⟨hJ, hcos⟩, rfl⟩ := hW'
  have hRW : R ∈ ff.model := ff.isOpenIn_adaptedNbhd.1 hR
  refine Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.mem_normalizedBlowup_of_one_mem (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) ff.isNormalVariety hJ hRW ?_
  obtain ⟨n, hn⟩ := (hcos R hRW (one_mem_β_of_mem_adaptedNbhd ff hR)).2
  rw [one_pow] at hn
  obtain ⟨A, hA, hRA, hAW⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).pt ff.isNormalVariety hRW
  obtain ⟨S, -, -, -, hSJ⟩ := hJ A hA hAW
  rw [hSJ R hRA] at hn ⊢
  have : spanIn R (spanIn R S) = spanIn R S := by
    unfold spanIn; rw [Submodule.span_eq]
  rwa [this] at hn

theorem listedPiece_extendByZero_of_goodStarKummerChartLocal (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (hLoc : GoodStarKummerChartLocal K F X π) (hAdd : KummerChartGoodStarOffBoundary K F X π) : ListedPieceExtendByZero K F X π := by
  intro hS ff W' Va Vb La hBne hW' hVa hVb hPa
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k

  have hzero : ∀ a, ∀ R ∈ Va, R ∈ Vb → La.divisor a R = spanIn R {1} := fun a R hRa hRb =>
    (hPa.1.2 a).2.1 R hRa (not_isOverResidualLocus_of_mem_adaptedNbhd ff (hVb.1 hRb))
  let D₀ : Fin La.length → IdealSheaf k K := fun a R => if R ∈ Va then La.divisor a R else spanIn R {1}
  have hD₀a : ∀ a, ∀ R ∈ Va, D₀ a R = La.divisor a R := fun a R hR => if_pos hR
  have hD₀b : ∀ a, ∀ R ∈ Vb, IsDivisorZeroAt (D₀ a) R := by
    intro a R hR
    show (if R ∈ Va then La.divisor a R else spanIn R {1}) = spanIn R {1}
    split_ifs with h
    · exact hzero a R h hR
    · rfl
  have hCart : ∀ a, IsCartierOn (Va ∪ Vb) (D₀ a) := by
    intro a R hR
    by_cases hRa : R ∈ Va
    · obtain ⟨A, hA, hRA, hAV, g, hg, hgD⟩ := (hPa.1.2 a).1 R hRa
      exact ⟨A, hA, hRA, hAV.trans Set.subset_union_left, g, hg, fun R' hR' => by
        rw [hD₀a a R' (hAV hR')]; exact hgD R' hR'⟩
    · have hRb : R ∈ Vb := hR.resolve_left hRa
      obtain ⟨A, hA, hRA, hAV⟩ := hVb.2 R hRb
      exact ⟨A, hA, hRA, hAV.trans Set.subset_union_right, 1, one_ne_zero, fun R' hR' => hD₀b a R' (hAV hR')⟩

  have hVbW' : IsOpenSubspace Vb W' := ⟨fun R hR => mem_bModel_of_mem_adaptedNbhd ff hW' (hVb.1 hR), hVb.2⟩
  have hUW' : IsOpenSubspace (Va ∪ Vb) W' := by
    refine ⟨Set.union_subset hVa.1 hVbW'.1, fun R hR => ?_⟩
    rcases hR with hR | hR
    · obtain ⟨A, hA, hRA, hAV⟩ := hVa.2 R hR
      exact ⟨A, hA, hRA, hAV.trans Set.subset_union_left⟩
    · obtain ⟨A, hA, hRA, hAV⟩ := hVb.2 R hR
      exact ⟨A, hA, hRA, hAV.trans Set.subset_union_right⟩
  have hoffA : ∀ R ∈ Va, ¬ ff.IsOverResidualLocus R → R ∈ ff.Vξ := by
    obtain ⟨W'', hW''⟩ := hPa.1.1
    exact (hW''.1 hBne).2.2
  have hType : ff.IsFrameOpen (Va ∪ Vb) :=
    ⟨W', fun _ => ⟨hW', hUW', fun R hR hnB => hR.elim (fun h => hoffA R h hnB) (fun h => hVb.1 h)⟩,
      fun hB0 => absurd hB0 hBne.ne_empty⟩
  let La₀ : DivisorList k K := ⟨La.length, D₀, La.order⟩
  have hList : IsFrameList ff (Va ∪ Vb) La₀ := by
    refine ⟨hType, fun a => ⟨hCart a, fun R hR hnB => ?_, (hPa.1.2 a).2.2⟩⟩
    by_cases hRa : R ∈ Va
    · show D₀ a R = spanIn R {1}
      rw [hD₀a a R hRa]; exact (hPa.1.2 a).2.1 R hRa hnB
    · exact hD₀b a R (hR.resolve_left hRa)
  refine ⟨D₀, fun a => ⟨hCart a, hD₀a a, hD₀b a⟩, ?_, hList, ?_⟩
  · intro D₁ hD₁ a R hR
    by_cases hRa : R ∈ Va
    · rw [(hD₁ a).2.1 R hRa, hD₀a a R hRa]
    · have hRb : R ∈ Vb := hR.resolve_left hRa
      rw [(hD₁ a).2.2 R hRb, hD₀b a R hRb]
  · intro A h hAh
    refine hLoc hS ff (Va ∪ Vb) La₀ A h hList hAh fun R hR => ?_
    by_cases hRa : R ∈ Va
    · obtain ⟨f, hfA, hfR, hfV⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).basis hVa hRa hAh.1 hR
      refine ⟨f, hfA, hfR, hPa.2 _ h ⟨((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).away_chart hAh.1 hfA hfR.2.1).1, hfV,
        fun a => ⟨(hAh.2.2 a).1, fun R' hR' => ?_⟩⟩⟩
      rw [← hD₀a a R' (hfV hR')]
      exact (hAh.2.2 a).2 R' (spec_away_le hAh.1 hfA hfR.2.1 hR')
    · have hRb : R ∈ Vb := (hAh.2.1 hR).resolve_left hRa
      obtain ⟨f, hfA, hfR, hfV⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).basis hVb hRb hAh.1 hR
      have hT : IsTrivializedAffine (Va ∪ Vb) La₀ (Desingularization.SemistableReduction.BirationalAlgebra.away A f) h :=
        isTrivializedAffine_away_of_subset hAh hfA hfR.2.1 (hfV.trans Set.subset_union_right)
          fun a R' hR' => (hAh.2.2 a).2 R' (spec_away_le hAh.1 hfA hfR.2.1 hR')
      exact ⟨f, hfA, hfR, hAdd hS ff (Va ∪ Vb) La₀ _ h hList hT
        fun R' hR' => not_isOverResidualLocus_of_mem_adaptedNbhd ff (hVb.1 (hfV hR'))⟩

end Foliation.AllRanks.Global.LocalGoodness
