import Foliation.AllRanks.Global.FieldCriterion.KummerEtaleness

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness FieldCriterion Classical

section Gen

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem spanIn_spanIn_of_le' {R S : Subalgebra k L} (hle : R ≤ S) (T : Set L) :
    spanIn S (spanIn R T) = spanIn S T := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    have hx' : x ∈ Submodule.span R T := hx
    refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span S T)
      (fun y hy => Submodule.subset_span hy) (zero_mem _) (fun _ _ _ _ h1 h2 => add_mem h1 h2) ?_ hx'
    intro r y _ hy
    have : r • y = (⟨(r : L), hle r.2⟩ : S) • y := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono Submodule.subset_span

end Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem isFrameList_concat_of_isFrameList {ff : FrameData K F X π} {V : Model k K} {La La' : DivisorList k K} (h : IsFrameList ff V La)
    (h' : IsFrameList ff V La') : IsFrameList ff V (DivisorList.concat La La') := by
  refine ⟨h.1, fun a => ?_⟩
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · simp only [DivisorList.concat, Fin.append_left]; exact h.2 i
  · simp only [DivisorList.concat, Fin.append_right]; exact h'.2 j

theorem isFrameList_pullback_nbl (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} (hL : IsFrameList ff V La) (haf : IsCoherentIdeal V af) (hcos : IsCosupportedIn V af (pullback ff.model ff.β)) :
    IsFrameList ff (normalizedBlowup V af) (La.pullback V) := by
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hβ : IsCoherentIdeal ff.model ff.β := frameReducedIdealIsIdeal_holds k E K F X π h0 ff
  have hYo : ff.IsFrameOpen (normalizedBlowup V af) := isFrameOpen_nbl ff hβ hL.1 haf hcos
  refine ⟨hYo, fun a => ⟨?_, ?_, (hL.2 a).2.2⟩⟩
  ·
    intro R' hR'
    obtain ⟨R, hRV, j, -, -, -, -, -, hd⟩ := id hR'
    have hVv : IsNormalVariety V := isNormalVariety_of_isFrameOpen' K F X π ff hL.1 ⟨R, hRV⟩
    have hYv : IsNormalVariety (normalizedBlowup V af) := isNormalVariety_of_isFrameOpen' K F X π ff hYo ⟨R', hR'⟩
    obtain ⟨A₀, hA₀, hRA₀, hA₀V, hh, hh0, hhD⟩ := (hL.2 a).1 R hRV
    obtain ⟨A₁, hA₁, hR'A₁, hA₁Y⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).pt hYv hR'
    have hA₀R' : A₀ ≤ R' := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.le_of_mem_spec hRA₀).trans hd.1
    obtain ⟨s, hs, hsU, hA₀s⟩ := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_le_away_of_fg hR'A₁ hA₀.1 hA₀R'
    obtain ⟨hA₂, hspec⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).away_chart hA₁ hs hsU.2.1
    refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away A₁ s, hA₂, ?_, ?_, hh, hh0, ?_⟩
    · rw [hspec]; exact ⟨hR'A₁, hsU⟩
    · rw [hspec]; exact fun R'' h'' => hA₁Y h''.1
    · intro R'' hR''
      obtain ⟨q, hq, rfl⟩ := hR''
      have hdq := dominates_localizationAt_comap' hA₀s hq
      have hpt : Desingularization.LogRegularModels.localizationAt A₀ (q.comap (Subalgebra.inclusion hA₀s)) ∈ spec A₀ :=
        ⟨_, Ideal.IsPrime.comap _, rfl⟩
      have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (Desingularization.LogRegularModels.localizationAt (Desingularization.SemistableReduction.BirationalAlgebra.away A₁ s) q) :=
        ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 ⟨q, hq, rfl⟩).1
      show pullback V (La.divisor a) _ = _
      rw [pull_eq_of_dominates hVv subset_rfl (La.divisor a) hloc (hA₀V hpt) hdq, hhD _ hpt]
      exact spanIn_spanIn_of_le' hdq.1 {hh}
  ·
    intro R' hR' hnot
    obtain ⟨R, hRV, j, -, -, -, -, -, hd⟩ := id hR'
    have hVv : IsNormalVariety V := isNormalVariety_of_isFrameOpen' K F X π ff hL.1 ⟨R, hRV⟩
    obtain ⟨R₂, hR₂, hd2⟩ := exists_mem_W_dominated_of_isFrameOpen K F X π ff hL.1 hRV
    have hlocR' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := isLocalSubalgebra_of_mem_nbl' hR'
    have hlocR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := isLocalSubalgebra_of_mem_variety hVv hRV
    have hnotR : ¬ ff.IsOverResidualLocus R := not_isOverResidualLocus_of_dominates ff hlocR' hlocR hR₂ hd hd2 hnot
    have hz : La.divisor a R = spanIn R {1} := (hL.2 a).2.1 R hRV hnotR
    show pullback V (La.divisor a) R' = spanIn R' {1}
    rw [pull_eq_of_dominates hVv subset_rfl (La.divisor a) hlocR' hRV hd, hz]
    exact spanIn_spanIn_of_le' hd.1 {1}

theorem nbl_isFrameOpen_isFrameList_listOnBlowup (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) :
    ff.IsFrameOpen (normalizedBlowup V af) ∧
      (∀ R : Subalgebra k K, (R ∈ normalizedBlowup V af ∧ ¬ ff.IsOverResidualLocus R) ↔ (R ∈ V ∧ ¬ ff.IsOverResidualLocus R)) ∧
      IsFrameList ff (normalizedBlowup V af) (listOnBlowup V La Mb) := by
  have : CharZero k := h0.2.1
  have hβ : IsCoherentIdeal ff.model ff.β := frameReducedIdealIsIdeal_holds k E K F X π h0 ff
  exact ⟨isFrameOpen_nbl ff hβ hD.1.1.1 hD.2.1 hD.2.2.1, mem_nbl_not_overB_iff K F X π h0 ff hD,
    isFrameList_concat_of_isFrameList K F X π (isFrameList_pullback_nbl K F X π h0 ff hD.1.1 hD.2.1 hD.2.2.1) hD.2.2.2.1⟩

theorem blowupKummerCover_of_exists_coveredPair_of_trivializedAffineKummerData (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    (hEx : ∃ CS : Stages.ChartSystem k E K, IsKummerChartSystem K F X π ff V La af Mb CS ∧
      Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) :
    BlowupIsCoveredPair K F X π ff V La af Mb := by
  obtain ⟨h1, h2, h3⟩ := nbl_isFrameOpen_isFrameList_listOnBlowup K F X π h0 ff hD
  obtain ⟨CS, hK, hCP⟩ := hEx
  exact ⟨h1, h2, h3, CS, hK, hCP, nEOver_of_isKummerChartSystem_of_trivializedAffineKummerData K F X π h0 hKD ff hD hK⟩

end Foliation.AllRanks.Global.FieldCriterion
