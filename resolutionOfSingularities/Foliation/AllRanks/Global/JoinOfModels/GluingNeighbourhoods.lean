import Foliation.AllRanks.Global.JoinOfModels.GluedListEffective

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section

section main
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem exists_open_nhd_in_gluedModel_of_psi_le {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) :
    ∀ w ∈ tube W β G.pieceA, G.ψ w ≤ (G.windowStart : ℝ) + 1 / 5 →
      ∃ R ∈ G.pieceA, w.pt.HasCenter R ∧ ∃ U : Model k K, IsOpenSubspace U (G.gluedModel ch) ∧ R ∈ U ∧ U ⊆ G.pieceA := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hJst := ((admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch).2.2.2.2.1
  have hva := (ChartProperties.normalizedBlowupChartDescription k).var hW hG.1.1
  have hSa := hG.2.2.1
  obtain ⟨htube, hp⟩ := gluingIdeal_principal_on_lowerPart hW hβ G hG ch hch
  have hvst := (ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1
  have hPs : SeesPresentation W β G.pieceA G.presOneFifth := (hG.2.2.2.2.2.2.1 (G.presOneFifth, G.presOneFifthMin) (by simp [ListedPiecesGluingData.presentationPairs])).2.1.1
  have hOa : IsOpenSubspace (effectiveLocus W G.presOneFifth.neg G.pieceA) (normalizedBlowup W G.blowupIdealA) :=
    GluingDivisorData.isOpenIn_posPart hW hva.1 hva.2.1.1 hSa (GluingDivisorData.sees_neg hPs)
  obtain ⟨ov, eq⟩ := over_blowup_and_centre_eq_of_principal hW hJst.1 hG.1.1 (by intro R hR; exact hSa.1 hR.1) hp
  intro w hw hψ
  have hw' : w ∈ tube W β (effectiveLocus W G.presOneFifth.neg G.pieceA) := by rw [htube]; exact ⟨hw, hψ⟩
  obtain ⟨R, hR, hc⟩ := hw'
  obtain ⟨R', hR', hc'⟩ := FrameOfVariety.exists_centre_on_model hW hβ (FrameOfVariety.isModel_of_isFrameBlowupModel hW hβ ⟨_, hJst, rfl⟩) w
  have e : R = R' := eq w.pt R R' hR hR' hc hc' (exists_dominated_nbl_of_psi_le hW hβ G hG ch hch w hR' hc' (by linarith))
  obtain ⟨U, hU, hRU, hUO⟩ := exists_open_nhd_subset_of_over hOa hvst.1 ov hR (by rw [e]; exact hR')
  exact ⟨R, hR.1, hc, U, hU, hRU, fun x hx => (hUO hx).1⟩

theorem exists_open_nhd_in_gluedModel_of_le_psi {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) :
    ∀ w ∈ tube W β G.pieceB, (G.windowStart : ℝ) + 4 / 5 ≤ G.ψ w →
      ∃ R ∈ G.pieceB, w.pt.HasCenter R ∧ ∃ U : Model k K, IsOpenSubspace U (G.gluedModel ch) ∧ R ∈ U ∧ U ⊆ G.pieceB := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hJst := ((admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch).2.2.2.2.1
  have hvb := (ChartProperties.normalizedBlowupChartDescription k).var hW hG.2.1.1
  have hSb := hG.2.2.2.1
  obtain ⟨htube, hp⟩ := gluingIdeal_principal_on_upperPart hW hβ G hG ch hch
  have hvst := (ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1
  have hMs : SeesPresentation W β G.pieceB G.presFourFifths := (hG.2.2.2.2.2.2.1 (G.presFourFifths, G.presFourFifthsMin) (by simp [ListedPiecesGluingData.presentationPairs])).2.2.1
  have hOb : IsOpenSubspace (effectiveLocus W G.presFourFifths G.pieceB) (normalizedBlowup W G.blowupIdealB) :=
    GluingDivisorData.isOpenIn_posPart hW hvb.1 hvb.2.1.1 hSb hMs
  obtain ⟨ov, eq⟩ := over_blowup_and_centre_eq_of_principal hW hJst.1 hG.2.1.1 (by intro R hR; exact hSb.1 hR.1) hp
  intro w hw hψ
  have hw' : w ∈ tube W β (effectiveLocus W G.presFourFifths G.pieceB) := by rw [htube]; exact ⟨hw, hψ⟩
  obtain ⟨R, hR, hc⟩ := hw'
  obtain ⟨R', hR', hc'⟩ := FrameOfVariety.exists_centre_on_model hW hβ (FrameOfVariety.isModel_of_isFrameBlowupModel hW hβ ⟨_, hJst, rfl⟩) w
  have e : R = R' := eq w.pt R R' hR hR' hc hc' (exists_dominated_nbl_of_le_psi hW hβ G hG ch hch w hR' hc' (by linarith))
  obtain ⟨U, hU, hRU, hUO⟩ := exists_open_nhd_subset_of_over hOb hvst.1 ov hR (by rw [e]; exact hR')
  exact ⟨R, hR.1, hc, U, hU, hRU, fun x hx => (hUO hx).1⟩

theorem exists_open_nhd_in_gluedModel_of_mem_window {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) :
    ∀ w ∈ G.window, ∃ R ∈ G.gluedModel ch, w.pt.HasCenter R ∧
      ∃ U : Model k K, IsOpenSubspace U (G.gluedModel ch) ∧ R ∈ U ∧ IsOpenSubspace U (normalizedBlowup G.pieceA (pullback W (G.gluingIdeal ch))) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hJst := ((admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch).2.2.2.2.1
  have hva := (ChartProperties.normalizedBlowupChartDescription k).var hW hG.1.1
  have hvb := (ChartProperties.normalizedBlowupChartDescription k).var hW hG.2.1.1
  have hSa := hG.2.2.1
  have hSb := hG.2.2.2.1
  have hMid := hG.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcent := hG.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hvst := (ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1
  intro w hw
  obtain ⟨⟨Ra, hRa, hca⟩, ⟨Rb, hRb, hcb⟩⟩ := hMid hw
  have eab : Ra = Rb := hcent w hw Ra hRa Rb hRb hca hcb
  obtain ⟨R', hR', hc'⟩ := FrameOfVariety.exists_centre_on_model hW hβ (FrameOfVariety.isModel_of_isFrameBlowupModel hW hβ ⟨_, hJst, rfl⟩) w
  have hdom : Dominates R' Ra := by
    by_cases hψ : G.ψ w ≤ (G.windowStart : ℝ) + 3 / 5
    · obtain ⟨R₁, hR₁, hd₁⟩ := exists_dominated_nbl_of_psi_le hW hβ G hG ch hch w hR' hc' hψ
      have e : R₁ = Ra := (ChartProperties.valuationPointAxioms k).cen_uniq hva.1 hR₁ (hSa.1 hRa) (Seeing.centre_of_dominates hc' hd₁) hca
      rwa [e] at hd₁
    · obtain ⟨R₁, hR₁, hd₁⟩ := exists_dominated_nbl_of_le_psi hW hβ G hG ch hch w hR' hc' (by linarith)
      have e : R₁ = Rb := (ChartProperties.valuationPointAxioms k).cen_uniq hvb.1 hR₁ (hSb.1 hRb) (Seeing.centre_of_dominates hc' hd₁) hcb
      rwa [e, ← eab] at hd₁
  have hSav : IsNormalVariety G.pieceA := (ChartProperties.normalVarietyProperties k).openVar K _ _ hva.1 hSa ⟨Ra, hRa⟩
  have hSaW : LiesOver G.pieceA W := fun R hR => hva.2.1.1 R (hSa.1 hR)
  have hcI := (ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self hSav) hSaW hJst.1
  have hvO := (ChartProperties.normalizedBlowupChartDescription k).var hSav hcI.1
  have hb := (ChartProperties.subalgebraSpectrumProperties k).pt (Seeing.isPoint_of_mem_isVariety hvst.1 hR')
  have hRal : IsLocalSubalgebra Ra := Seeing.isLocalSubalgebra_of_mem_isVariety hSav hRa
  obtain ⟨RW, hRW, hdW⟩ := hSaW Ra hRa
  obtain ⟨g, hg⟩ := hvst.2.2.1 R' hR'
  have hup : ∃ g', spanIn R' (pullback W (G.gluingIdeal ch) Ra) = spanIn R' {g'} :=
    ⟨g, by rw [← Seeing.pull_eq_spanIn_of_dominates hW (G.gluingIdeal ch) hRW hRal hb.1 hdW hdom]; exact hg⟩
  obtain ⟨R'', hR'', hd''⟩ := (ChartProperties.normalizedBlowupChartDescription k).up hSav hcI.1 hRa hb.1 hb.2.1 hdom hup

  have hOstW : LiesOver (normalizedBlowup G.pieceA (pullback W (G.gluingIdeal ch))) W := fun R hR => by
    obtain ⟨R₁, hR₁, hd₁⟩ := hvO.2.1.1 R hR
    obtain ⟨RW, hRW, hdW⟩ := hSaW R₁ hR₁
    exact ⟨RW, hRW, Seeing.dominates_trans hd₁ hdW⟩
  have hp : ∀ R ∈ normalizedBlowup G.pieceA (pullback W (G.gluingIdeal ch)), IsPrincipalAt (pullback W (G.gluingIdeal ch)) R := fun R hR => by
    obtain ⟨R₁, hR₁, hd₁⟩ := hvO.2.1.1 R hR
    have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hvO.1 hR
    obtain ⟨g, hg⟩ := hvO.2.2.1 R hR
    rw [(ChartProperties.idealSheafAxioms k).pull_pull hW hSav hSaW hRl ⟨R₁, hR₁, hd₁⟩] at hg
    exact ⟨g, hg⟩
  have hov : LiesOver (normalizedBlowup G.pieceA (pullback W (G.gluingIdeal ch))) (G.gluedModel ch) :=
    ((ChartProperties.normalizedBlowupProperties k).over_iff hW hJst.1 (fun R hR => Seeing.isPoint_of_mem_isVariety hvO.1 hR) hOstW).1 hp
  obtain ⟨R₃, hR₃, hd₃⟩ := hov R'' hR''
  have e3 : R₃ = R' := (ChartProperties.valuationPointAxioms k).cen_uniq hvst.1 hR₃ hR'
    (Seeing.centre_of_dominates (Seeing.centre_of_dominates hc' hd'') hd₃) hc'
  have e2 : R'' = R' := by
    apply le_antisymm hd''.1
    rw [← e3]; exact hd₃.1
  have hR'O : R' ∈ normalizedBlowup G.pieceA (pullback W (G.gluingIdeal ch)) := e2 ▸ hR''
  obtain ⟨U, hU, hRU, hUO⟩ := exists_open_nhd_subset_of_over (Seeing.isOpenIn_self hvO.1) hvst.1 hov hR'O hR'
  exact ⟨R', hR', hc', U, hU, hRU, ⟨hUO, hU.2⟩⟩

end main

end

end Foliation.AllRanks.Global.JoinOfModels
