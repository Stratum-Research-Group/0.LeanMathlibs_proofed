import Foliation.AllRanks.Global.FieldCriterion.FreenessDescent
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceCriteria

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification LocalGoodness InvariantIdeals Module

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def DivisorialSpanConditionDescends (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) :
    Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (Sg : Model k K) (La : DivisorList k K), IsFrameList ff Sg La →
    ∀ x : Subalgebra k K, IsClosedPointIn Sg x → ∀ (A : Subalgebra k K) (h : Fin La.length → K),
    IsTrivializedAffine Sg La A h → x ∈ spec A →
    ∀ C : Subalgebra k E, IsEtaleOver (frameKummerChart ff A La h) C → IsFoliationGood K F C (piGens K X π A) →
    (∃ Q : Ideal C, Q.IsPrime ∧ ∀ b : K, b ∈ A → ∀ hb : (b : E) ∈ C, ((⟨b, hb⟩ : C) ∈ Q ↔ b ∈ nonUnits x)) →
    ∃ f ∈ A, IsUnitIn x f ∧ LatticesInValuationSpans K F (frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.away A f) La h) (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A f))

theorem awayE_awayE_mul (C : Subalgebra k E) {a b : E} (_ha : a ∈ C) (hb : b ∈ C) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    awayIn (awayIn C a) (a * b) = awayIn C (a * b) := by
  apply le_antisymm
  · apply awayIn_le_of_le_of_inv_mem _ (KummerCharts.inv_mem_awayIn C (a * b))
    apply awayIn_le_of_le_of_inv_mem (KummerCharts.le_awayIn C (a * b))
    have h1 : a⁻¹ = b * (a * b)⁻¹ := by field_simp
    rw [h1]
    exact mul_mem (KummerCharts.le_awayIn C (a * b) hb) (KummerCharts.inv_mem_awayIn C (a * b))
  · apply awayIn_le_of_le_of_inv_mem _ (KummerCharts.inv_mem_awayIn (awayIn C a) (a * b))
    exact (KummerCharts.le_awayIn C a).trans (KummerCharts.le_awayIn (awayIn C a) (a * b))

theorem descentSt_of_freeDescends_of_divisorialSpanDescends {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K}
    {π : IdealSheaf k K} (hED : LogDerivationsFreeDescendsAlongEtale K F) (hD2 : DivisorialSpanConditionDescends K F X π) : GoodKummerChartDescends K F X π := by
  intro hS ff Sg La hL x hx A h hA hxA C hCet hgood hQ
  haveI : CharZero k := hS.2.1
  have hKE : Algebra.IsAlgebraic K E := hS.2.2.2.1
  have hKD := EtaleSpreading.isKummerDatum_of_trivAffine hS ff Sg La A h hL hA
  obtain ⟨f₁, hf₁A, hU₁, hpg1⟩ := exists_basicOpen_tsharp_free_of_etale hED hS ff Sg La hL x A h hA hxA C hCet hgood.1 hQ
  obtain ⟨f₂, hf₂A, hU₂, hpg2⟩ := hD2 hS ff Sg La hL x hx A h hA hxA C hCet hgood hQ
  have hf₁0 : f₁ ≠ 0 := hU₁.2.1
  have hf₂0 : f₂ ≠ 0 := hU₂.2.1
  have hgA : f₁ * f₂ ∈ A := mul_mem hf₁A hf₂A
  have hg0 : f₁ * f₂ ≠ 0 := mul_ne_zero hf₁0 hf₂0
  refine ⟨f₁ * f₂, hgA, ⟨mul_mem hU₁.1 hU₂.1, hg0, by rw [mul_inv]; exact mul_mem hU₁.2.2 hU₂.2.2⟩, ?_⟩
  have hKA := kummerChartAwayEq_of_trivializedAffineKummerData K F X π EtaleSpreading.isKummerDatum_of_trivAffine hS ff Sg La A h hL hA
  have hPA := piGeneratorsAwaySpan K F X π hS ff Sg La A h hL hA
  have hfg : (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order).FG :=
    kummerChart_fg K (Statement.mapToExtension K A) _ _ _ _ _ hKD
  have hKC : K ≤ fractionFieldIn (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) := fun y hy =>
    (KummerCharts.mem_fractionFieldIn_kummerChart_iff K (Statement.mapToExtension K A) _ _ _ _ _ hKD y).2 (KummerCharts.mem_kummerField_of_mem K _ _ _ _ hy)
  have hPC : piGens K X π A ⊆ (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) :=
    piGens_subset_frameKummerChart ff A La h
  have hAA : Statement.mapToExtension K A ≤ (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) :=
    KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ hKD.mem_functionField
  have hmemE : ∀ {b : K}, b ∈ A →
      (b : E) ∈ KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order :=
    fun hb => hAA (Subalgebra.mem_map.2 ⟨_, hb, rfl⟩)
  have hle : ∀ {b : K}, b ∈ A → b ≠ 0 → Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A b) ≤
      awayIn (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) (b : E) := by
    intro b _ _
    rw [toE_away]
    exact awayIn_mono_left hAA _
  have hcoe : (((f₁ * f₂ : K)) : E) = (f₁ : E) * (f₂ : E) := rfl
  have hE1 : (f₁ : E) ≠ 0 := fun h0 => hf₁0 (Subtype.ext h0)
  have hE2 : (f₂ : E) ≠ 0 := fun h0 => hf₂0 (Subtype.ext h0)

  rw [hKA f₁ hf₁A hf₁0] at hpg1
  rw [hKA f₂ hf₂A hf₂0] at hpg2
  change LogDerivationsFreeOfRank K F (awayIn (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) (f₁ : E))
    (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A f₁)) at hpg1
  change LatticesInValuationSpans K F (awayIn (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) (f₂ : E))
    (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A f₂)) at hpg2
  have hpg2' := latticesInValuationSpans_congr (hPA f₂ hf₂A hf₂0 _ (hle hf₂A hf₂0)) hpg2
  unfold LogDerivationsFreeOfRank at hpg1
  rw [tsharp_congr (hPA f₁ hf₁A hf₁0 _ (hle hf₁A hf₁0))] at hpg1
  rw [hKA (f₁ * f₂) hgA hg0]
  change IsFoliationGood K F (awayIn (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order)
    ((f₁ * f₂ : K) : E)) (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A (f₁ * f₂)))
  apply isGood_congr_spanIn (h := (hPA (f₁ * f₂) hgA hg0 _ (hle hgA hg0)).symm)
  rw [hcoe]
  have hPCa : ∀ {b : E}, piGens K X π A ⊆ awayIn (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) b := fun hy => KummerCharts.le_awayIn _ _ (hPC hy)
  have hgC : ∀ {a b : E}, a ∈ (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) → b ∈ (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) → a * b ∈ awayIn (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) a := fun ha hb =>
    mul_mem (KummerCharts.le_awayIn _ _ ha) (KummerCharts.le_awayIn _ _ hb)
  refine ⟨?_, ?_⟩
  · rw [← awayE_awayE_mul _ (hmemE hf₁A) (hmemE hf₂A) hE1 hE2]
    have hfgA := LocalGoodness.awayIn_fg _ hfg (f₁ : E)
    have hKCA := le_fractionFieldIn_awayIn K hKC (hmemE hf₁A)
    obtain ⟨hfr, hrk⟩ := tsharp_away_free K hKE F _ hfgA hKCA (hgC (hmemE hf₁A) (hmemE hf₂A))
      (mul_ne_zero hE1 hE2) hPCa hpg1.1
    exact ⟨hfr, tsharp_moduleFinite K F _ (LocalGoodness.awayIn_fg _ hfgA _) _, hrk.trans hpg1.2.2⟩
  · rw [mul_comm (f₁ : E) (f₂ : E), ← awayE_awayE_mul _ (hmemE hf₂A) (hmemE hf₁A) hE2 hE1]
    exact latticesInValuationSpans_away K F _ (hgC (hmemE hf₂A) (hmemE hf₁A)) (mul_ne_zero hE2 hE1) hPCa hpg2'

theorem kummerChartGoodOfHenselianCover_of_freeDescends_of_divisorialSpanDescends (hL6d : EtaleBaseChangeGoodCoverStable.{u}) {K : IntermediateField k E} {F : Submodule K (Derivation k K K)}
    {X : Model k K} {π : IdealSheaf k K} (hNEB : NormalisationCommutesEtaleBaseChange k E) (hL5 : FinerCoverGood.{u})
    (hED : LogDerivationsFreeDescendsAlongEtale K F) (hD2 : DivisorialSpanConditionDescends K F X π) : KummerChartGoodOfHenselianCover K F X π :=
  kummerChartGoodOfHenselianCover_of_descentSt hL6d hNEB hL5 EtaleSpreading.isKummerDatum_of_trivAffine (descentSt_of_freeDescends_of_divisorialSpanDescends hED hD2)

end Foliation.AllRanks.Global.FieldCriterion
