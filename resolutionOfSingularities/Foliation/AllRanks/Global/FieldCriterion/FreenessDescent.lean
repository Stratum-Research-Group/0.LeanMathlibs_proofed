import Foliation.AllRanks.Global.FieldCriterion.LogDerivationFreenessAway

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification LocalGoodness InvariantIdeals Module

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_basicOpen_tsharp_free_of_etale {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}
    (hED : LogDerivationsFreeDescendsAlongEtale K F) (hS : FoliationSetting K F X π) (ff : FrameData K F X π) (Sg : Model k K)
    (La : DivisorList k K) (hL : IsFrameList ff Sg La) (x : Subalgebra k K) (A : Subalgebra k K) (h : Fin La.length → K)
    (hA : IsTrivializedAffine Sg La A h) (hxA : x ∈ spec A) (C : Subalgebra k E)
    (hCet : IsEtaleOver (frameKummerChart ff A La h) C) (hC1 : LogDerivationsFreeOfRank K F C (piGens K X π A))
    (hQ : ∃ Q : Ideal C, Q.IsPrime ∧ ∀ b : K, b ∈ A → ∀ hb : (b : E) ∈ C, ((⟨b, hb⟩ : C) ∈ Q ↔ b ∈ nonUnits x)) :
    ∃ f ∈ A, IsUnitIn x f ∧ LogDerivationsFreeOfRank K F (frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.away A f) La h) (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) := by
  haveI : CharZero k := hS.2.1
  have hKE : Algebra.IsAlgebraic K E := hS.2.2.2.1
  have hKD := EtaleSpreading.isKummerDatum_of_trivAffine hS ff Sg La A h hL hA
  have hfg : (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order).FG := kummerChart_fg K (Statement.mapToExtension K A) _ _ _ _ _ hKD
  have hKC : K ≤ fractionFieldIn (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) := fun y hy =>
    (KummerCharts.mem_fractionFieldIn_kummerChart_iff K (Statement.mapToExtension K A) _ _ _ _ _ hKD y).2 (KummerCharts.mem_kummerField_of_mem K _ _ _ _ hy)
  have hPA' : piGens K X π A ⊆ Statement.mapToExtension K A := piGens_subset K X π A
  have hPC : piGens K X π A ⊆ (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) := piGens_subset_frameKummerChart ff A La h
  have hAA : Statement.mapToExtension K A ≤ (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) := KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ hKD.mem_functionField
  change IsEtaleOver (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) C at hCet
  obtain ⟨hle, hEt⟩ := hCet
  obtain ⟨Q, hQ, hQx⟩ := hQ
  obtain ⟨hq, hfree, hrank⟩ := hED inferInstance hKE _ C _ hfg hKC hPC hle hEt Q hQ hC1.1 hC1.2.1
  haveI := hQ
  haveI := hq
  haveI : ((Q.comap (Subalgebra.inclusion hle).toRingHom).comap (Subalgebra.inclusion hAA).toRingHom).IsPrime :=
    Ideal.IsPrime.comap _
  obtain ⟨f, hfp, hfree', -⟩ := tsharp_free_away_of_mem_freeLocus_of_fg K F (Statement.mapToExtension K A) (piGens K X π A)
    (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order hKD hPA' _ (Q.comap (Subalgebra.inclusion hle).toRingHom) rfl hfree
  have hfC : (f : E) ∈ (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) := hAA f.2
  have hf0 : (f : E) ≠ 0 := by
    intro h0
    apply hfp
    rw [show f = 0 from Subtype.ext h0]
    exact zero_mem _
  obtain ⟨hfreeA, hrankA⟩ := tsharp_awayE_free_of_localizedModule_free K hKE F _ hfg hKC hfC hf0 hPC hfree'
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
  show LogDerivationsFreeOfRank K F (awayIn (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order) ((f₀ : K) : E)) (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A f₀))
  unfold LogDerivationsFreeOfRank
  rw [tsharp_congr hsp, hf₀E]
  refine ⟨hfreeA, tsharp_moduleFinite K F _ (LocalGoodness.awayIn_fg _ hfg _) _, ?_⟩
  rw [hrankA, hrank]
  exact hC1.2.2

end Foliation.AllRanks.Global.FieldCriterion
