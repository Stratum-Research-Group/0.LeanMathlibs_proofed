import Foliation.AllRanks.Global.JoinOfModels.OverlapLocalEquations

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section

section main
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem exists_chart_mixedIdealA_eq_near_centre {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) (w : AnalyticFrameLocus W β) (hw : w ∈ G.window)
    (hψ : G.ψ w ≤ (G.windowStart : ℝ) + 3 / 5) :
    ∃ A₀ : Subalgebra k K, IsAffineChart A₀ ∧ (∃ R ∈ spec A₀, w.pt.HasCenter R) ∧ IsOpenSubspace (spec A₀) (G.gluedModel ch) ∧
      IsOpenSubspace (spec A₀) (normalizedBlowup (G.pieceA ∩ G.pieceB) (pullback W (G.gluingIdeal ch))) ∧
      (∀ R ∈ spec A₀, pullback W (G.mixedIdealA ch) R ⊆ pullback W (mulIdeal (powIdeal G.blowupIdealA ch.gluingExponent) (G.denominatorA ch)) R) ∧
      ∀ i, ∀ R ∈ spec A₀, pullback W (G.mixedMemberIdealA ch i) R ⊆ pullback W (mulIdeal (powIdeal (G.closureIdealA ch i) ch.gluingExponent) (G.denominatorA ch)) R := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hna, hda, hnb, hdb, hJst, hpr, hval⟩ := (admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch
  have hJa : IsFrameSupportedIdeal W β G.blowupIdealA := hG.1
  have hva := (ChartProperties.normalizedBlowupChartDescription k).var hW hJa.1
  have hSa := hG.2.2.1
  have hSb := hG.2.2.2.1
  have hMid := hG.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcent := hG.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hvst := (ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1
  obtain ⟨⟨Ra, hRa, hca⟩, ⟨Rb, hRb, hcb⟩⟩ := hMid hw
  have eab : Ra = Rb := hcent w hw Ra hRa Rb hRb hca hcb
  obtain ⟨R', hR', hc'⟩ := FrameOfVariety.exists_centre_on_model hW hβ (FrameOfVariety.isModel_of_isFrameBlowupModel hW hβ ⟨_, hJst, rfl⟩) w
  obtain ⟨R₁, hR₁, hd₁⟩ := exists_dominated_nbl_of_psi_le hW hβ G hG ch hch w hR' hc' hψ
  have e₁ : R₁ = Ra := (ChartProperties.valuationPointAxioms k).cen_uniq hva.1 hR₁ (hSa.1 hRa) (Seeing.centre_of_dominates hc' hd₁) hca
  have hdom : Dominates R' Ra := e₁ ▸ hd₁
  have hOa : IsOpenSubspace (G.pieceA ∩ G.pieceB) (normalizedBlowup W G.blowupIdealA) := (ChartProperties.normalVarietyProperties k).inter hSa hSb
  have hRaO : Ra ∈ G.pieceA ∩ G.pieceB := ⟨hRa, eab ▸ hRb⟩
  have hOv : IsNormalVariety (G.pieceA ∩ G.pieceB) := (ChartProperties.normalVarietyProperties k).openVar K _ _ hva.1 hOa ⟨Ra, hRaO⟩
  have hOW : LiesOver (G.pieceA ∩ G.pieceB) W := fun R hR => hva.2.1.1 R (hOa.1 hR)
  have hcI := (ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self hOv) hOW hJst.1
  have hvO := (ChartProperties.normalizedBlowupChartDescription k).var hOv hcI.1
  have hb := (ChartProperties.subalgebraSpectrumProperties k).pt (Seeing.isPoint_of_mem_isVariety hvst.1 hR')
  have hRal : IsLocalSubalgebra Ra := Seeing.isLocalSubalgebra_of_mem_isVariety hOv hRaO
  obtain ⟨RW, hRW, hdW⟩ := hOW Ra hRaO
  obtain ⟨g, hg⟩ := hvst.2.2.1 R' hR'
  have hup : ∃ g', spanIn R' (pullback W (G.gluingIdeal ch) Ra) = spanIn R' {g'} :=
    ⟨g, by rw [← Seeing.pull_eq_spanIn_of_dominates hW (G.gluingIdeal ch) hRW hRal hb.1 hdW hdom]; exact hg⟩
  obtain ⟨R'', hR'', hd''⟩ := (ChartProperties.normalizedBlowupChartDescription k).up hOv hcI.1 hRaO hb.1 hb.2.1 hdom hup
  have hOstW : LiesOver (normalizedBlowup (G.pieceA ∩ G.pieceB) (pullback W (G.gluingIdeal ch))) W := fun R hR => by
    obtain ⟨R₂, hR₂, hd₂⟩ := hvO.2.1.1 R hR
    obtain ⟨RW', hRW', hdW'⟩ := hOW R₂ hR₂
    exact ⟨RW', hRW', Seeing.dominates_trans hd₂ hdW'⟩
  have hp : ∀ R ∈ normalizedBlowup (G.pieceA ∩ G.pieceB) (pullback W (G.gluingIdeal ch)), IsPrincipalAt (pullback W (G.gluingIdeal ch)) R := fun R hR => by
    obtain ⟨R₂, hR₂, hd₂⟩ := hvO.2.1.1 R hR
    have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hvO.1 hR
    obtain ⟨g, hg⟩ := hvO.2.2.1 R hR
    rw [(ChartProperties.idealSheafAxioms k).pull_pull hW hOv hOW hRl ⟨R₂, hR₂, hd₂⟩] at hg
    exact ⟨g, hg⟩
  have hov : LiesOver (normalizedBlowup (G.pieceA ∩ G.pieceB) (pullback W (G.gluingIdeal ch))) (G.gluedModel ch) :=
    ((ChartProperties.normalizedBlowupProperties k).over_iff hW hJst.1 (fun R hR => Seeing.isPoint_of_mem_isVariety hvO.1 hR) hOstW).1 hp
  obtain ⟨R₃, hR₃, hd₃⟩ := hov R'' hR''
  have e3 : R₃ = R' := (ChartProperties.valuationPointAxioms k).cen_uniq hvst.1 hR₃ hR'
    (Seeing.centre_of_dominates (Seeing.centre_of_dominates hc' hd'') hd₃) hc'
  have e2 : R'' = R' := by
    apply le_antisymm hd''.1
    rw [← e3]; exact hd₃.1
  have hR'O : R' ∈ normalizedBlowup (G.pieceA ∩ G.pieceB) (pullback W (G.gluingIdeal ch)) := e2 ▸ hR''
  obtain ⟨U₀, hU₀, hRU₀, hU₀O⟩ := exists_open_nhd_subset_of_over (Seeing.isOpenIn_self hvO.1) hvst.1 hov hR'O hR'

  have hNgl : 0 < ch.gluingExponent := hch.2.2.2.2.2.1
  obtain ⟨RW', hRW', hdW'⟩ := hvst.2.1.1 R' hR'
  have hR'l : IsLocalSubalgebra R' := Seeing.isLocalSubalgebra_of_mem_isVariety hvst.1 hR'
  have strict : ∀ X : IdealSheaf k K, IsFrameSupportedIdeal W β X → negLogIdealNorm W X w.pt < (ch.valuationBound : ℝ) / 5 →
      negLogIdealNorm W (mulIdeal (powIdeal X ch.gluingExponent) (G.denominatorA ch)) w.pt < negLogIdealNorm W (G.numeratorA ch) w.pt := fun X hX e2 => by
    rw [FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hX _) hda, FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hX]
    have e1 := (hval w).1
    have hm : (1 : ℝ) / 5 ≤ max 0 ((G.windowStart : ℝ) + 4 / 5 - G.ψ w) := le_max_of_le_right (by linarith)
    have hC : (0 : ℝ) ≤ ((ch.gluingExponent * ch.valuationBound : ℕ) : ℝ) := Nat.cast_nonneg _
    have hN : (0 : ℝ) < ch.gluingExponent := by exact_mod_cast hNgl
    push_cast at e1 hC
    nlinarith
  have hpull : ∀ I : IdealSheaf k K, IsCoherentIdeal W I → IsCoherentIdeal (G.gluedModel ch) (pullback W I) := fun I hI =>
    ((ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self hvst.1) hvst.2.1.1 hI).1
  have one : ∀ P : IdealSheaf k K, IsFrameSupportedIdeal W β P → negLogIdealNorm W P w.pt < negLogIdealNorm W (G.numeratorA ch) w.pt →
      (∃ g, g ≠ 0 ∧ pullback W (addIdeal P (G.numeratorA ch)) R' = spanIn R' {g}) →
      ∃ A, IsAffineChart A ∧ R' ∈ spec A ∧ ∀ R ∈ spec A, pullback W (addIdeal P (G.numeratorA ch)) R ⊆ pullback W P R := by
    intro P hP hlt hI
    have heq := pull_sumIdeal_eq_left_of_principal_of_lt hW hβ hP hna hR'l hRW' hdW' w hc' hI hlt
    obtain ⟨A, hA, hRA, -, hAle⟩ := exists_chart_le_of_le_at hvst.1 (hpull _ ((ChartProperties.idealSheafAxioms k).ops hP.1 hna.1).2.1)
      (hpull _ hP.1) hR' heq.le
    exact ⟨A, hA, hRA, hAle⟩
  have hQ : ∀ a : Fin (G.listA.length + 1), ∃ A, IsAffineChart A ∧ R' ∈ spec A ∧ ∀ R ∈ spec A,
      pullback W ((Fin.cons (G.mixedIdealA ch) (G.mixedMemberIdealA ch) : Fin (G.listA.length + 1) → IdealSheaf k K) a) R ⊆
        pullback W ((Fin.cons (mulIdeal (powIdeal G.blowupIdealA ch.gluingExponent) (G.denominatorA ch))
          (fun i => mulIdeal (powIdeal (G.closureIdealA ch i) ch.gluingExponent) (G.denominatorA ch)) : Fin (G.listA.length + 1) → IdealSheaf k K) a) R := by
    intro a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp only [Fin.cons_zero]
      exact one _ (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJa _) hda) (strict _ hJa (hch.2.2.2.2.1 w).1)
        (principal_pull_factor_gluingIdeal_of_mem_gluedModel hW G ch hJst hR' (G.mixedIdealA ch) ((mem_factors_gluingIdeal_iff G ch _).2 (Or.inl rfl)))
    · simp only [Fin.cons_succ]
      exact one _ (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW (hch.2.1 i).1 _) hda)
        (strict _ (hch.2.1 i).1 ((hch.2.2.2.2.1 w).2.2.1 i))
        (principal_pull_factor_gluingIdeal_of_mem_gluedModel hW G ch hJst hR' (G.mixedMemberIdealA ch i)
          ((mem_factors_gluingIdeal_iff G ch _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))))))))
  obtain ⟨A₀, hA₀, hRA₀, hA₀U, hA₀Q⟩ := exists_common_chart_of_forall (V := U₀) _ (hU₀.2 R' hRU₀) hQ
  refine ⟨A₀, hA₀, ⟨R', hRA₀, hc'⟩, ⟨fun R hR => hU₀.1 (hA₀U hR), fun R hR => ⟨A₀, hA₀, hR, subset_rfl⟩⟩,
    ⟨fun R hR => hU₀O (hA₀U hR), fun R hR => ⟨A₀, hA₀, hR, subset_rfl⟩⟩, fun R hR => ?_, fun i R hR => ?_⟩
  · simpa using hA₀Q 0 R hR
  · simpa using hA₀Q i.succ R hR

theorem exists_chart_mixedIdealB_eq_near_centre {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) (w : AnalyticFrameLocus W β) (hw : w ∈ G.window)
    (hψ : (G.windowStart : ℝ) + 2 / 5 ≤ G.ψ w) :
    ∃ A₀ : Subalgebra k K, IsAffineChart A₀ ∧ (∃ R ∈ spec A₀, w.pt.HasCenter R) ∧ IsOpenSubspace (spec A₀) (G.gluedModel ch) ∧
      IsOpenSubspace (spec A₀) (normalizedBlowup (G.pieceA ∩ G.pieceB) (pullback W (G.gluingIdeal ch))) ∧
      (∀ R ∈ spec A₀, pullback W (G.mixedIdealB ch) R ⊆ pullback W (mulIdeal (powIdeal G.blowupIdealB ch.gluingExponent) (G.denominatorB ch)) R) ∧
      ∀ i, ∀ R ∈ spec A₀, pullback W (G.mixedMemberIdealB ch i) R ⊆ pullback W (mulIdeal (powIdeal (G.closureIdealB ch i) ch.gluingExponent) (G.denominatorB ch)) R := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hna, hda, hnb, hdb, hJst, hpr, hval⟩ := (admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch
  have hJb : IsFrameSupportedIdeal W β G.blowupIdealB := hG.2.1
  have hvb := (ChartProperties.normalizedBlowupChartDescription k).var hW hJb.1
  have hSa := hG.2.2.1
  have hSb := hG.2.2.2.1
  have hMid := hG.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcent := hG.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hvst := (ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1
  obtain ⟨⟨Ra, hRa, hca⟩, ⟨Rb, hRb, hcb⟩⟩ := hMid hw
  have eab : Ra = Rb := hcent w hw Ra hRa Rb hRb hca hcb
  obtain ⟨R', hR', hc'⟩ := FrameOfVariety.exists_centre_on_model hW hβ (FrameOfVariety.isModel_of_isFrameBlowupModel hW hβ ⟨_, hJst, rfl⟩) w
  obtain ⟨R₁, hR₁, hd₁⟩ := exists_dominated_nbl_of_le_psi hW hβ G hG ch hch w hR' hc' hψ
  have e₁ : R₁ = Rb := (ChartProperties.valuationPointAxioms k).cen_uniq hvb.1 hR₁ (hSb.1 hRb) (Seeing.centre_of_dominates hc' hd₁) hcb
  have hdom : Dominates R' Rb := e₁ ▸ hd₁
  have hOa : IsOpenSubspace (G.pieceA ∩ G.pieceB) (normalizedBlowup W G.blowupIdealB) := by
    have h := (ChartProperties.normalVarietyProperties k).inter hSb hSa
    rwa [Set.inter_comm] at h
  have hRaO : Rb ∈ G.pieceA ∩ G.pieceB := ⟨eab ▸ hRa, hRb⟩
  have hOv : IsNormalVariety (G.pieceA ∩ G.pieceB) := (ChartProperties.normalVarietyProperties k).openVar K _ _ hvb.1 hOa ⟨Rb, hRaO⟩
  have hOW : LiesOver (G.pieceA ∩ G.pieceB) W := fun R hR => hvb.2.1.1 R (hOa.1 hR)
  have hcI := (ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self hOv) hOW hJst.1
  have hvO := (ChartProperties.normalizedBlowupChartDescription k).var hOv hcI.1
  have hb := (ChartProperties.subalgebraSpectrumProperties k).pt (Seeing.isPoint_of_mem_isVariety hvst.1 hR')
  have hRal : IsLocalSubalgebra Rb := Seeing.isLocalSubalgebra_of_mem_isVariety hOv hRaO
  obtain ⟨RW, hRW, hdW⟩ := hOW Rb hRaO
  obtain ⟨g, hg⟩ := hvst.2.2.1 R' hR'
  have hup : ∃ g', spanIn R' (pullback W (G.gluingIdeal ch) Rb) = spanIn R' {g'} :=
    ⟨g, by rw [← Seeing.pull_eq_spanIn_of_dominates hW (G.gluingIdeal ch) hRW hRal hb.1 hdW hdom]; exact hg⟩
  obtain ⟨R'', hR'', hd''⟩ := (ChartProperties.normalizedBlowupChartDescription k).up hOv hcI.1 hRaO hb.1 hb.2.1 hdom hup
  have hOstW : LiesOver (normalizedBlowup (G.pieceA ∩ G.pieceB) (pullback W (G.gluingIdeal ch))) W := fun R hR => by
    obtain ⟨R₂, hR₂, hd₂⟩ := hvO.2.1.1 R hR
    obtain ⟨RW', hRW', hdW'⟩ := hOW R₂ hR₂
    exact ⟨RW', hRW', Seeing.dominates_trans hd₂ hdW'⟩
  have hp : ∀ R ∈ normalizedBlowup (G.pieceA ∩ G.pieceB) (pullback W (G.gluingIdeal ch)), IsPrincipalAt (pullback W (G.gluingIdeal ch)) R := fun R hR => by
    obtain ⟨R₂, hR₂, hd₂⟩ := hvO.2.1.1 R hR
    have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hvO.1 hR
    obtain ⟨g, hg⟩ := hvO.2.2.1 R hR
    rw [(ChartProperties.idealSheafAxioms k).pull_pull hW hOv hOW hRl ⟨R₂, hR₂, hd₂⟩] at hg
    exact ⟨g, hg⟩
  have hov : LiesOver (normalizedBlowup (G.pieceA ∩ G.pieceB) (pullback W (G.gluingIdeal ch))) (G.gluedModel ch) :=
    ((ChartProperties.normalizedBlowupProperties k).over_iff hW hJst.1 (fun R hR => Seeing.isPoint_of_mem_isVariety hvO.1 hR) hOstW).1 hp
  obtain ⟨R₃, hR₃, hd₃⟩ := hov R'' hR''
  have e3 : R₃ = R' := (ChartProperties.valuationPointAxioms k).cen_uniq hvst.1 hR₃ hR'
    (Seeing.centre_of_dominates (Seeing.centre_of_dominates hc' hd'') hd₃) hc'
  have e2 : R'' = R' := by
    apply le_antisymm hd''.1
    rw [← e3]; exact hd₃.1
  have hR'O : R' ∈ normalizedBlowup (G.pieceA ∩ G.pieceB) (pullback W (G.gluingIdeal ch)) := e2 ▸ hR''
  obtain ⟨U₀, hU₀, hRU₀, hU₀O⟩ := exists_open_nhd_subset_of_over (Seeing.isOpenIn_self hvO.1) hvst.1 hov hR'O hR'

  have hNgl : 0 < ch.gluingExponent := hch.2.2.2.2.2.1
  obtain ⟨RW', hRW', hdW'⟩ := hvst.2.1.1 R' hR'
  have hR'l : IsLocalSubalgebra R' := Seeing.isLocalSubalgebra_of_mem_isVariety hvst.1 hR'
  have strict : ∀ X : IdealSheaf k K, IsFrameSupportedIdeal W β X → negLogIdealNorm W X w.pt < (ch.valuationBound : ℝ) / 5 →
      negLogIdealNorm W (mulIdeal (powIdeal X ch.gluingExponent) (G.denominatorB ch)) w.pt < negLogIdealNorm W (G.numeratorB ch) w.pt := fun X hX e2 => by
    rw [FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hX _) hdb, FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hX]
    have e1 := (hval w).2
    have hm : (1 : ℝ) / 5 ≤ max 0 (G.ψ w - ((G.windowStart : ℝ) + 1 / 5)) := le_max_of_le_right (by linarith)
    have hC : (0 : ℝ) ≤ ((ch.gluingExponent * ch.valuationBound : ℕ) : ℝ) := Nat.cast_nonneg _
    have hN : (0 : ℝ) < ch.gluingExponent := by exact_mod_cast hNgl
    push_cast at e1 hC
    nlinarith
  have hpull : ∀ I : IdealSheaf k K, IsCoherentIdeal W I → IsCoherentIdeal (G.gluedModel ch) (pullback W I) := fun I hI =>
    ((ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self hvst.1) hvst.2.1.1 hI).1
  have one : ∀ P : IdealSheaf k K, IsFrameSupportedIdeal W β P → negLogIdealNorm W P w.pt < negLogIdealNorm W (G.numeratorB ch) w.pt →
      (∃ g, g ≠ 0 ∧ pullback W (addIdeal P (G.numeratorB ch)) R' = spanIn R' {g}) →
      ∃ A, IsAffineChart A ∧ R' ∈ spec A ∧ ∀ R ∈ spec A, pullback W (addIdeal P (G.numeratorB ch)) R ⊆ pullback W P R := by
    intro P hP hlt hI
    have heq := pull_sumIdeal_eq_left_of_principal_of_lt hW hβ hP hnb hR'l hRW' hdW' w hc' hI hlt
    obtain ⟨A, hA, hRA, -, hAle⟩ := exists_chart_le_of_le_at hvst.1 (hpull _ ((ChartProperties.idealSheafAxioms k).ops hP.1 hnb.1).2.1)
      (hpull _ hP.1) hR' heq.le
    exact ⟨A, hA, hRA, hAle⟩
  have hQ : ∀ a : Fin (G.listB.length + 1), ∃ A, IsAffineChart A ∧ R' ∈ spec A ∧ ∀ R ∈ spec A,
      pullback W ((Fin.cons (G.mixedIdealB ch) (G.mixedMemberIdealB ch) : Fin (G.listB.length + 1) → IdealSheaf k K) a) R ⊆
        pullback W ((Fin.cons (mulIdeal (powIdeal G.blowupIdealB ch.gluingExponent) (G.denominatorB ch))
          (fun i => mulIdeal (powIdeal (G.closureIdealB ch i) ch.gluingExponent) (G.denominatorB ch)) : Fin (G.listB.length + 1) → IdealSheaf k K) a) R := by
    intro a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp only [Fin.cons_zero]
      exact one _ (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJb _) hdb) (strict _ hJb (hch.2.2.2.2.1 w).2.1)
        (principal_pull_factor_gluingIdeal_of_mem_gluedModel hW G ch hJst hR' (G.mixedIdealB ch) ((mem_factors_gluingIdeal_iff G ch _).2 (Or.inr (Or.inl rfl))))
    · simp only [Fin.cons_succ]
      exact one _ (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW (hch.2.2.1 i).1 _) hdb)
        (strict _ (hch.2.2.1 i).1 ((hch.2.2.2.2.1 w).2.2.2 i))
        (principal_pull_factor_gluingIdeal_of_mem_gluedModel hW G ch hJst hR' (G.mixedMemberIdealB ch i)
          ((mem_factors_gluingIdeal_iff G ch _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))))))))
  obtain ⟨A₀, hA₀, hRA₀, hA₀U, hA₀Q⟩ := exists_common_chart_of_forall (V := U₀) _ (hU₀.2 R' hRU₀) hQ
  refine ⟨A₀, hA₀, ⟨R', hRA₀, hc'⟩, ⟨fun R hR => hU₀.1 (hA₀U hR), fun R hR => ⟨A₀, hA₀, hR, subset_rfl⟩⟩,
    ⟨fun R hR => hU₀O (hA₀U hR), fun R hR => ⟨A₀, hA₀, hR, subset_rfl⟩⟩, fun R hR => ?_, fun i R hR => ?_⟩
  · simpa using hA₀Q 0 R hR
  · simpa using hA₀Q i.succ R hR

end main

end

end Foliation.AllRanks.Global.JoinOfModels
