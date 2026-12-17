import Foliation.AllRanks.Global.JoinOfModels.GluingNeighbourhoods

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsAllowedGluingOpen {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (ch : GluingExponents) (U : Model k K) : Prop :=
  IsOpenSubspace U (G.gluedModel ch) ∧ (IsOpenSubspace U G.pieceA ∨ IsOpenSubspace U G.pieceB ∨
    ∃ (O : Model k K) (c : IdealSheaf k K), IsOpenSubspace O G.pieceA ∧ IsCoherentIdeal O c ∧ IsCosupportedIn O c (pullback W β) ∧ IsOpenSubspace U (normalizedBlowup O c))

def gluedOpen {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (ch : GluingExponents) : Model k K :=
  {R | ∃ U : Model k K, IsAllowedGluingOpen G ch U ∧ R ∈ U}

end

section main
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem isGluedOpen_gluedOpen {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (G : ListedPiecesGluingData W β)
    (hG : G.IsValid) (ch : GluingExponents) (hch : G.IsAdmissible ch) : G.IsGluedOpen ch (gluedOpen G ch) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hJst := ((admissibleGluingExponentsExist k K W β hW hβ G hG).2 ch hch).2.2.2.2.1
  have hva := (ChartProperties.normalizedBlowupChartDescription k).var hW hG.1.1
  have hvb := (ChartProperties.normalizedBlowupChartDescription k).var hW hG.2.1.1
  have hSa := hG.2.2.1
  have hSb := hG.2.2.2.1
  have hvst := (ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1
  have hsub : ∀ U, IsAllowedGluingOpen G ch U → U ⊆ gluedOpen G ch := fun U hU R hR => ⟨U, hU, hR⟩
  have hVW : gluedOpen G ch ⊆ G.gluedModel ch := fun R ⟨U, hU, hR⟩ => hU.1.1 hR

  have hbelow : ∀ R ∈ gluedOpen G ch, ∃ R₀ ∈ G.pieceA ∪ G.pieceB, Dominates R R₀ := by
    rintro R ⟨U, ⟨-, hU | hU | ⟨O, c, hO, -, -, hUO⟩⟩, hR⟩
    · exact ⟨R, Or.inl (hU.1 hR), Seeing.dominates_refl R⟩
    · exact ⟨R, Or.inr (hU.1 hR), Seeing.dominates_refl R⟩
    · obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hUO.1 hR
      exact ⟨R₀, Or.inl (hO.1 hR₀), hd⟩
  have hprinc : ∀ J : IdealSheaf k K, IsCoherentIdeal W J → (∀ R ∈ G.pieceA, IsPrincipalAt (pullback W J) R) →
      (∀ R ∈ G.pieceB, IsPrincipalAt (pullback W J) R) → ∀ R ∈ gluedOpen G ch, IsPrincipalAt (pullback W J) R := by
    intro J hJ ha hb R hR
    have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hvst.1 (hVW hR)
    obtain ⟨R₀, hR₀ | hR₀, hd⟩ := hbelow R hR
    · exact principal_pull_of_dominates hW hva.1 hva.2.1.1 (hSa.1 hR₀) hRl hd (ha R₀ hR₀)
    · exact principal_pull_of_dominates hW hvb.1 hvb.2.1.1 (hSb.1 hR₀) hRl hd (hb R₀ hR₀)
  refine ⟨⟨hVW, fun R ⟨U, hU, hR⟩ => ?_⟩, fun w hw hψ => ?_, fun w hw hψ => ?_, fun w hw => ?_, fun R ⟨U, hU, hR⟩ => ?_,
    hprinc, fun p p' hpa hpb => ?_, gluedList_isEffectiveOn_gluedModel hW hβ G hG ch hch⟩
  · obtain ⟨A, hA, hRA, hAU⟩ := hU.1.2 R hR
    exact ⟨A, hA, hRA, hAU.trans (hsub U hU)⟩
  · obtain ⟨R, hR, hc, U, hU, hRU, hUS⟩ := exists_open_nhd_in_gluedModel_of_psi_le hW hβ G hG ch hch w hw hψ
    refine ⟨R, hsub U ⟨hU, Or.inl ⟨hUS, hU.2⟩⟩ hRU, hc, fun R' hR' hc' => ?_⟩
    exact (ChartProperties.valuationPointAxioms k).cen_uniq hva.1 (hSa.1 hR') (hSa.1 hR) hc' hc
  · obtain ⟨R, hR, hc, U, hU, hRU, hUS⟩ := exists_open_nhd_in_gluedModel_of_le_psi hW hβ G hG ch hch w hw hψ
    refine ⟨R, hsub U ⟨hU, Or.inr (Or.inl ⟨hUS, hU.2⟩)⟩ hRU, hc, fun R' hR' hc' => ?_⟩
    exact (ChartProperties.valuationPointAxioms k).cen_uniq hvb.1 (hSb.1 hR') (hSb.1 hR) hc' hc
  · obtain ⟨R, -, hc, U, hU, hRU, hUO⟩ := exists_open_nhd_in_gluedModel_of_mem_window hW hβ G hG ch hch w hw
    have hne : G.pieceA.Nonempty := by
      obtain ⟨⟨Ra, hRa, -⟩, -⟩ := hG.2.2.2.2.2.2.2.2.2.2.2.2.1 hw
      exact ⟨Ra, hRa⟩
    have hSav : IsNormalVariety G.pieceA := (ChartProperties.normalVarietyProperties k).openVar K _ _ hva.1 hSa hne
    have hSaW : LiesOver G.pieceA W := fun R hR => hva.2.1.1 R (hSa.1 hR)
    have hcI := (ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self hSav) hSaW hJst.1
    refine ⟨R, hsub U ⟨hU, Or.inr (Or.inr ⟨G.pieceA, pullback W (G.gluingIdeal ch), Seeing.isOpenIn_self hSav, hcI.1, hcI.2.1 β hJst.2,
      hUO⟩)⟩ hRU, hc⟩
  · exact ⟨U, ⟨hsub U hU, hU.1.2⟩, hR, hU.2⟩
  · exact ⟨⟨hpa.1.1, fun R hR => ⟨hprinc _ hpa.1.1.1.1 (fun R hR => (hpa.1.2 R hR).1) (fun R hR => (hpb.1.2 R hR).1) R hR,
      hprinc _ hpa.1.1.2.1.1 (fun R hR => (hpa.1.2 R hR).2) (fun R hR => (hpb.1.2 R hR).2) R hR⟩⟩,
      ⟨hpa.2.1.1, fun R hR => ⟨hprinc _ hpa.2.1.1.1.1 (fun R hR => (hpa.2.1.2 R hR).1) (fun R hR => (hpb.2.1.2 R hR).1) R hR,
      hprinc _ hpa.2.1.1.2.1.1 (fun R hR => (hpa.2.1.2 R hR).2) (fun R hR => (hpb.2.1.2 R hR).2) R hR⟩⟩, hpa.2.2⟩

end main

end

theorem effectivePiecesGlue : EffectivePiecesGlue.{u} := by
  intro k K _ _ _ _ W β hW hβ G hG _ _ ch hch
  exact ⟨gluedOpen G ch, isGluedOpen_gluedOpen hW hβ G hG ch hch, trivial⟩

end Foliation.AllRanks.Global.JoinOfModels
