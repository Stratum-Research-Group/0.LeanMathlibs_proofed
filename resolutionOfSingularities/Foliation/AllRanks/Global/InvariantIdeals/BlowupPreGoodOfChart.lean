import Foliation.AllRanks.Global.InvariantIdeals.BlowupEtaleNeighbourhood
import Foliation.AllRanks.Global.InvariantIdeals.NormalizedBlowupPreGoodSplit
import Foliation.AllRanks.Global.FieldCriterion.EtaleSubalgebraLocalization

noncomputable section

universe u

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts

theorem nbl_isPreGood_of_isGoodAdmissibleCover (hC : NormalizedBlowupChartGoodCover.{u}) : NormalizedBlowupPreGood.{u} := by
  intro k E _ _ _ _ _ _ K hK F W πW V c hset hpre hc hinv R' hR'
  obtain ⟨R, hRV, j, hj, hj0, A0, hA0, hR'A0, hdom⟩ := hR'
  obtain ⟨N, hNl, A₁, hA₁⟩ := hpre R hRV
  obtain ⟨S, hSf, hSB, -, hSgen⟩ := hc N.piece N.isChart_piece N.spec_piece_subset
  have hGen : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn N.piece c S := ⟨hSB, hSgen⟩
  have hvar : IsNormalVariety (spec N.piece) := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).spec_var N.isChart_piece
  have hNBR : N.piece ≤ R := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hNl.1).2.1
  have hR'nbl : R' ∈ normalizedBlowup (spec N.piece) c := ⟨R, hNl.1, j, hj, hj0, A0, hA0, hR'A0, hdom⟩
  obtain ⟨s, hsS, hs0, hR's⟩ :=
    ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).charts hvar subset_rfl hGen).1 ⟨hR'nbl, hNBR.trans hdom.1⟩
  have hsub : spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart N.piece S s) ⊆ normalizedBlowup V c := by
    intro R'' hR''
    obtain ⟨⟨R1, hR1, j1, hj1, hj10, A1, hA1, hR''A1, hdom1⟩, -⟩ :=
      ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).charts hvar subset_rfl hGen).2 ⟨s, hsS, hs0, hR''⟩
    exact ⟨R1, N.spec_piece_subset hR1, j1, hj1, hj10, A1, hA1, hR''A1, hdom1⟩
  have hbc : IsAffineChart (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart N.piece S s) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).blc_chart N.isChart_piece hSf).1
  obtain ⟨hle, hEt⟩ := etale_normalizedBlowupChart_sectionsOnPiece_over_toE_blc K N.isChart_piece hSf hGen hsS N.etaleRing N.piece_le_etaleRing N.etale
  have hnorm : IsIntegrallyClosed (normalizedBlowupChart N.etaleRing (sectionsOnPiece K c N.piece) ((s : K) : E)) :=
    isIntegrallyClosed_of_etale_over hle (LocalGoodness.isIntegrallyClosed_toE hbc) hEt
  obtain ⟨qN, hqN, hqNiff⟩ := hNl.2
  obtain ⟨Q, hQ, hQiff⟩ := exists_prime_normalizedBlowupChart_liesOver_blc K N.isChart_piece hSf hGen hsS hs0 N.etaleRing N.piece_le_etaleRing N.etale hle hNl.1 hR's hdom
    qN hqN hqNiff
  let N' : EtaleNeighborhood K (normalizedBlowup V c) :=
    { piece := Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart N.piece S s
      etaleRing := normalizedBlowupChart N.etaleRing (sectionsOnPiece K c N.piece) ((s : K) : E)
      isChart_piece := hbc
      spec_piece_subset := hsub
      piece_le_etaleRing := hle
      etale := hEt
      isIntegrallyClosed := hnorm }
  refine ⟨N', ⟨hR's, Q, hQ, fun b hb => hQiff b hb⟩, ?_⟩

  have hsE : ((s : K) : E) ∈ spanIn N.etaleRing (sectionsOnPiece K c N.piece) :=
    Submodule.subset_span ⟨s, hSB hsS, fun R2 hR2 => by rw [hSgen R2 hR2]; exact Submodule.subset_span hsS, rfl⟩
  have hsE0 : ((s : K) : E) ≠ 0 := by simpa using hs0
  obtain ⟨hgood, -⟩ := hC k E K hK F W πW V c hset hpre hc hinv N A₁ hA₁ _ hsE hsE0 1 (one_mem _) one_ne_zero
  rw [LocalGoodness.awayE_one] at hgood
  have hAB : N'.etaleRing ≤ normalizationIn N'.etaleRing (fractionFieldIn A₁) := by
    obtain ⟨⟨-, L, hL, -, hBeq, -⟩, -⟩ := hgood
    rw [hBeq]
    exact le_normalizationIn _ L hL
  have hspan := fun (C : Subalgebra k E) (hC' : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart N.piece S s) ≤ C) =>
    spanIn_sectionsOnPiece_pull_eq K hset.1 hset.2.1 hset.2.2.2.1 N.isChart_piece N.spec_piece_subset (subalgebra_le_blc K S s) C hC'
  have hP'B : sectionsOnPiece K (pullback V πW) (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart N.piece S s) ⊆ N'.etaleRing := by
    rintro _ ⟨f, hf, -, rfl⟩
    exact hle (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)
  have hPB : sectionsOnPiece K πW N.piece ⊆ N'.etaleRing := fun x hx => hP'B ((hspan N'.etaleRing hle).1 hx)
  exact ⟨_, FieldCriterion.isGoodAdmissibleCover_congr_spanIn K F hPB hP'B (hspan N'.etaleRing hle).2 (hspan _ (hle.trans hAB)).2 hgood⟩

end Foliation.AllRanks.Global.InvariantIdeals
