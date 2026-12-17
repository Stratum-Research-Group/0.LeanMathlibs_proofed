import Foliation.AllRanks.Global.FieldCriterion.DivisorialSpanOnEtaleChart

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification LocalGoodness InvariantIdeals Module

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem divisorialSpanConditionDescends_of_kummerInvariant {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K}
    {π : IdealSheaf k K} (hTr : DivisorialSpanConditionKummerInvariant K F) : DivisorialSpanConditionDescends K F X π := by
  intro hS ff Sg La hL x hx A h hA hxA C hCet hgood hQ
  haveI : CharZero k := hS.2.1
  have hKE : Algebra.IsAlgebraic K E := hS.2.2.2.1
  haveI : Module.Finite K F := Module.Finite.iff_fg.2 hS.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hKD := EtaleSpreading.isKummerDatum_of_trivAffine hS ff Sg La A h hL hA
  have hPA' : piGens K X π A ⊆ Statement.mapToExtension K A := piGens_subset K X π A
  have hAA : Statement.mapToExtension K A ≤ (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) := KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ hKD.mem_functionField
  change IsEtaleOver (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) C at hCet
  obtain ⟨hle, hEt⟩ := hCet
  obtain ⟨Q, hQ, hQx⟩ := hQ
  haveI := hQ
  obtain ⟨f, hfp, hpg2⟩ := kummerChart_divisorialSpan_of_etale K hKE F hTr (Statement.mapToExtension K A) (piGens K X π A) (toEFamily ff.equations) ff.rootDegree
    (toEFamily h) La.order hKD hPA' C hle hEt hgood Q
  have hfC : (f : E) ∈ (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) := hAA f.2
  have hf0 : (f : E) ≠ 0 := by
    intro h0
    apply hfp
    rw [show f = 0 from Subtype.ext h0]
    exact zero_mem _
  obtain ⟨f₀, hf₀A, hf₀⟩ := Subalgebra.mem_map.1 f.2
  have hf₀E : ((f₀ : K) : E) = (f : E) := hf₀
  have hf₀0 : f₀ ≠ 0 := by
    intro h0
    apply hf0
    rw [← hf₀E, h0]
    rfl
  have hU : IsUnitIn x f₀ := by
    by_contra hU
    obtain ⟨p, -, rfl⟩ := hxA
    have hmem : f₀ ∈ localizationAt A p := Algebra.subset_adjoin (Or.inl hf₀A)
    have hN : f₀ ∈ nonUnits (localizationAt A p) := ⟨hmem, hU⟩
    have hbC : ((f₀ : K) : E) ∈ C := hle (hf₀E ▸ hfC)
    have := (hQx f₀ hf₀A hbC).2 hN
    apply hfp
    show (Subalgebra.inclusion hle) ((Subalgebra.inclusion hAA) f) ∈ Q
    convert this using 1
    exact Subtype.ext hf₀E.symm
  refine ⟨f₀, hf₀A, hU, ?_⟩
  have hKA := kummerChartAwayEq_of_trivializedAffineKummerData K F X π EtaleSpreading.isKummerDatum_of_trivAffine hS ff Sg La A h hL hA f₀ hf₀A hf₀0
  have hle2 : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f₀) ≤ awayIn (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) ((f₀ : K) : E) := by
    rw [toE_away]
    exact awayIn_mono_left hAA _
  have hsp := piGeneratorsAwaySpan K F X π hS ff Sg La A h hL hA f₀ hf₀A hf₀0 _ hle2
  rw [hKA]
  show LatticesInValuationSpans K F (awayIn (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) ((f₀ : K) : E)) (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A f₀))
  rw [hf₀E] at hsp ⊢
  exact latticesInValuationSpans_congr hsp.symm hpg2

theorem descentSt_of_divisorialSpanConditionKummerInvariant {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K}
    {π : IdealSheaf k K} (hTr : DivisorialSpanConditionKummerInvariant K F) : GoodKummerChartDescends K F X π :=
  descentSt_of_divisorialSpanDescends (divisorialSpanConditionDescends_of_kummerInvariant hTr)

theorem kummerChartGoodOfHenselianCover_of_divisorialSpanConditionKummerInvariant {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K}
    {π : IdealSheaf k K} (hTr : DivisorialSpanConditionKummerInvariant K F) : KummerChartGoodOfHenselianCover K F X π :=
  kummerChartGoodOfHenselianCover_of_divisorialSpanDescends (divisorialSpanConditionDescends_of_kummerInvariant hTr)

end Foliation.AllRanks.Global.FieldCriterion
