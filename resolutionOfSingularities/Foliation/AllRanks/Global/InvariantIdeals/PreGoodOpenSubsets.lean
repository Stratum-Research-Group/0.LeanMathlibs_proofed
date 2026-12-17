import Foliation.AllRanks.Global.InvariantIdeals.LocalizationAwayLemmas
import Foliation.AllRanks.Global.LocalGoodness.LogTangentBasicOpens

universe u

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts

section Aux

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem finiteDimensional_extendScalars_congr {L1 L2 L : IntermediateField k E} (h12 : L1 = L2) (h1 : L1 ≤ L) (h2 : L2 ≤ L)
    (hf : FiniteDimensional L1 (IntermediateField.extendScalars h1)) :
    FiniteDimensional L2 (IntermediateField.extendScalars h2) := by
  subst h12
  exact hf

end Aux

theorem preGoodOpenSubset : PreGoodOpenSubset.{u} := by
  intro k E _ _ _ _ _ _ K hKE F W πW V V' hset hV'V hpre R hR
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  obtain ⟨-, hπW, -, hVW⟩ := hset
  obtain ⟨hV'sub, hV'open⟩ := hV'V
  obtain ⟨A0, hA0, hRA0, hA0V'⟩ := hV'open R hR
  obtain ⟨N, ⟨hRB, q, hq, hqR⟩, A₁, hA₁⟩ := hpre R (hV'sub hR)
  obtain ⟨f, hfB, g, hgA0, hfU, hgU, hfg⟩ := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_away_eq_away_of_mem_spec N.isChart_piece hA0 hRB hRA0
  have hf0 : f ≠ 0 := hfU.2.1
  have hg0 : g ≠ 0 := hgU.2.1
  have hf0E : (f : E) ≠ 0 := by exact_mod_cast hf0
  have hfA : (f : E) ∈ N.etaleRing := N.piece_le_etaleRing (FieldCriterion.mem_toE hfB)
  have hB'ch := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isChart_away_and_spec_away_eq N.isChart_piece hfB hf0
  have hB'sub : spec (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f) ⊆ V' := by
    intro R' hR'
    rw [hfg] at hR'
    exact hA0V' (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_spec_and_isUnitIn_of_mem_spec_away hgA0 hg0 hR').1
  have hRB' : R ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f) := by
    rw [hB'ch.2]; exact ⟨hRB, hfU⟩
  have hEt : IsEtaleOver (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f)) (awayIn N.etaleRing (f : E)) := by
    rw [FieldCriterion.toE_away K N.piece f]
    exact FieldCriterion.isEtaleOver_awayIn ⟨N.piece_le_etaleRing, N.etale⟩ (FieldCriterion.mem_toE hfB) hf0E
  let N' : EtaleNeighborhood K V' :=
    { piece := Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f
      etaleRing := awayIn N.etaleRing (f : E)
      isChart_piece := hB'ch.1
      spec_piece_subset := hB'sub
      piece_le_etaleRing := hEt.1
      etale := hEt.2
      isIntegrallyClosed := isIntegrallyClosed_awayIn N.isIntegrallyClosed hfA hf0E }

  have hfq : (⟨(f : E), hfA⟩ : N.etaleRing) ∉ q := by
    intro hmem
    have := (hqR f hfB).1 hmem
    exact this.2 hfU
  obtain ⟨hq', hiff⟩ := isPrime_map_awayIn q hq hfA hf0E hfq
  have hLies : N'.LiesOver R := by
    refine ⟨hRB', _, hq', fun b hb => ?_⟩
    obtain ⟨n, hn⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_away_iff hfB hf0).1 hb
    have hbR : b ∈ R := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.le_of_mem_spec hRB' hb
    have hy : (f : E) ^ n * (b : E) ∈ N.etaleRing := by
      have := N.piece_le_etaleRing (FieldCriterion.mem_toE hn)
      simpa using this
    rw [hiff _ n hy, ← pow_mul_mem_nonUnits_iff hfU hbR n]
    have h2 := hqR (f ^ n * b) hn
    have heq : (⟨((f ^ n * b : K) : E), N.piece_le_etaleRing (Subalgebra.mem_map.2 ⟨f ^ n * b, hn, rfl⟩)⟩ : N.etaleRing) =
        ⟨(f : E) ^ n * (b : E), hy⟩ := Subtype.ext (by simp)
    rw [heq] at h2
    exact h2

  set P := sectionsOnPiece K πW N.piece with hPdef
  set P' := sectionsOnPiece K πW (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f) with hP'def
  obtain ⟨⟨hAn, L, hL, hfin, hA₁eq, hoff⟩, hpg1, hpg2⟩ := hA₁
  have hAA₁ : N.etaleRing ≤ A₁ := hA₁eq ▸ le_normalizationIn N.etaleRing L hL
  have hfA₁ : (f : E) ∈ A₁ := hAA₁ hfA
  have hPB : P ⊆ Statement.mapToExtension K N.piece := by
    rintro x ⟨g', hg', -, rfl⟩
    exact FieldCriterion.mem_toE hg'
  have hPA : P ⊆ N.etaleRing := fun x hx => N.piece_le_etaleRing (hPB hx)
  have hPA' : P ⊆ awayIn N.etaleRing (f : E) := fun x hx => KummerCharts.le_awayIn _ _ (hPA hx)
  have hPA₁ : P ⊆ A₁ := fun x hx => hAA₁ (hPA hx)
  have hA₁' : awayIn A₁ (f : E) = normalizationIn (awayIn N.etaleRing (f : E)) L := by
    rw [normalizationIn_awayIn hL hfA hf0E, hA₁eq]
  have hAfg : N.etaleRing.FG := fg_of_isEtaleOver (N.isChart_piece.1.map _) ⟨N.piece_le_etaleRing, N.etale⟩
  have hA₁fg : A₁.FG := (admissibleCover_fg_integrallyClosed hAfg ⟨hAn, L, hL, hfin, hA₁eq, hoff⟩).1
  have hKA₁ : K ≤ fractionFieldIn A₁ := FieldCriterion.le_fracE_of_isChart K N.isChart_piece (N.piece_le_etaleRing.trans hAA₁)
  have hEt₁ : IsEtaleOver A₁ (awayIn A₁ (f : E)) := FieldCriterion.isEtaleOver_awayIn_self A₁ hfA₁ hf0E
  have hL' : fractionFieldIn (awayIn N.etaleRing (f : E)) ≤ L := (fractionFieldIn_awayIn hfA).le.trans hL
  have hgoodP : IsGoodAdmissibleCover K F (awayIn N.etaleRing (f : E)) (awayIn A₁ (f : E)) P := by
    refine ⟨⟨isIntegrallyClosed_awayIn N.isIntegrallyClosed hfA hf0E, L, hL',
      finiteDimensional_extendScalars_congr (fractionFieldIn_awayIn hfA).symm hL hL' hfin, hA₁', ?_⟩,
      ⟨(LocalGoodness.tsharp_away_free K hKE F A₁ hA₁fg hKA₁ hfA₁ hf0E hPA₁ hpg1.1).1,
        LocalGoodness.tsharp_away_finite K hKE F A₁ hA₁fg hKA₁ hfA₁ hf0E hPA₁ hpg1.2.1,
        (LocalGoodness.tsharp_away_free K hKE F A₁ hA₁fg hKA₁ hfA₁ hf0E hPA₁ hpg1.1).2.trans hpg1.2.2⟩, ?_⟩
    · intro p hp hp0
      have h1 := hoff p hp hp0
      have hfAp : (f : E) ∈ awayIn N.etaleRing p := KummerCharts.le_awayIn _ _ hfA
      have h2 := FieldCriterion.isEtaleOver_awayIn h1 hfAp hf0E
      rwa [FieldCriterion.awayIn_awayIn_comm N.etaleRing, FieldCriterion.awayIn_awayIn_comm A₁] at h2
    · exact LocalGoodness.latticesInValuationSpans_away K F A₁ hfA₁ hf0E hPA₁ hpg2
  have hBW : spec N.piece ⊆ W := N.spec_piece_subset.trans hVW.1
  have hCA : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f) ≤ awayIn N.etaleRing (f : E) := hEt.1
  have hCA₁ : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f) ≤ awayIn A₁ (f : E) := hEt.1.trans (FieldCriterion.awayIn_mono_left hAA₁ _)
  have hP'A' : P' ⊆ awayIn N.etaleRing (f : E) := by
    rintro x ⟨g', hg', -, rfl⟩
    exact hCA (FieldCriterion.mem_toE hg')
  refine ⟨N', hLies, awayIn A₁ (f : E), ?_⟩
  exact FieldCriterion.isGoodAdmissibleCover_congr_spanIn K F hPA' hP'A'
    (spanIn_sectionsOnPiece_away K hπW N.isChart_piece hBW hfB hf0 _ hCA)
    (spanIn_sectionsOnPiece_away K hπW N.isChart_piece hBW hfB hf0 _ hCA₁) hgoodP

end Foliation.AllRanks.Global.InvariantIdeals
