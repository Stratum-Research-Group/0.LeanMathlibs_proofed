import Foliation.AllRanks.Global.LocalGoodness.TsharpSpanGluing

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem foliationLogDerivationExtensions_congr_spanIn {C : Subalgebra k E} {P P' : Set E} (h : spanIn C P = spanIn C P') :
    InvariantIdeals.foliationLogDerivationExtensions K F C P = InvariantIdeals.foliationLogDerivationExtensions K F C P' := by
  unfold InvariantIdeals.foliationLogDerivationExtensions; rw [tsharp_congr (K := K) (F := F) h]

theorem normalizedBlowup_tsharp_eq_span_local (hP1 : InvariantIdeals.NormalizedBlowupOfInvariantPreGood.{u}) (hg0 : GoodStarLocal K F X π) (hKD : TrivializedAffineKummerData K F X π)
    (hS : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K} {c : IdealSheaf k K}
    (hP : IsListedPiece ff V La) (hc : IsCoherentIdeal V c) (hinv : InvariantIdeals.IsInvariantIdeal K F (pullback X π) V c)
    (hOT : ff.IsFrameOpen (normalizedBlowup V c)) (hdom : ∀ R' ∈ normalizedBlowup V c, ∃ R ∈ V, Dominates R' R)
    (hL' : IsFrameList ff (normalizedBlowup V c) (La.pullback V))
    {A : Subalgebra k K} {h : Fin La.length → K} {A' : Subalgebra k K} (hAh : IsTrivializedAffine V La A h)
    (hA'c : IsAffineChart A') (hA'sub : spec A' ⊆ normalizedBlowup V c) (hAA' : A ≤ A') (hA'h : IsTrivializedAffine (normalizedBlowup V c) (La.pullback V) A' h)
    {R'' : Subalgebra k K} (hR'' : R'' ∈ spec A') :
    ∃ f' ∈ A', IsUnitIn R'' f' ∧
      InvariantIdeals.foliationLogDerivationExtensions K F (InvariantIdeals.awayIn (frameKummerChart ff A' (La.pullback V) h) (f' : E)) (piGens K X π A') =
        InvariantIdeals.derivationSpan (InvariantIdeals.awayIn (frameKummerChart ff A' (La.pullback V) h) (f' : E) : Set E)
          (InvariantIdeals.foliationLogDerivationExtensions K F (frameKummerChart ff A La h) (piGens K X π A)) := by
  have : CharZero k := hS.2.1
  haveI : IsAlgClosed k := hS.1
  haveI : IsAlgClosed E := hS.2.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hlR'' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R'' := (hB.spec_iff.1 hR'').1
  have hA'R'' : A' ≤ R'' := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.le_of_mem_spec hR''
  obtain ⟨R₁, ⟨hR₁A, hd₁⟩, -⟩ := hB.centre hlR'' (hAA'.trans hA'R'')

  have hD := hKD hS ff V La A h hP.1 hAh
  have hPA : piGens K X π A ⊆ Statement.mapToExtension K A := piGens_subset K X π A
  have hadm : InvariantIdeals.IsAdmissibleCover (Statement.mapToExtension K A) (frameKummerChart ff A La h) (piGens K X π A) :=
    KummerCharts.kummerChart_isAdmissibleCover K (Statement.mapToExtension K A) (piGens K X π A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order hD hPA
  have hpi := pull_principal_of_isFrameOpen_of_isNormalVariety hS.2.2.2.2.1 ff hP.1.1
  obtain ⟨p, hp, rfl⟩ := hR₁A
  let e : A ≃ₐ[k] Statement.mapToExtension K A := Subalgebra.equivMapOfInjective A K.val Subtype.val_injective
  obtain ⟨g, hgP, -, hgood⟩ :=
    (hg0 hS V hpi (identityEtaleNbhd hAh.1 hAh.2.1) (frameKummerChart ff A La h) hadm).1 (hP.2 A h hAh)
      (p.comap e.symm.toRingEquiv.toRingHom) (Ideal.IsPrime.comap _)
  set a : A := e.symm g with ha
  have hga : e a = g := e.apply_symm_apply g
  have hgf : ((g : Statement.mapToExtension K A) : E) = (((a : A) : K) : E) := (congrArg (fun x : Statement.mapToExtension K A ↦ (x : E)) hga).symm
  have hap : a ∉ p := hgP
  have hU : IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (a : K) := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hp a).2 hap
  have hf0 : ((a : A) : K) ≠ 0 := hU.2.1
  have htf := isTrivializedAffine_away hAh a.2 hf0
  have hKf := kummerChartAwayEq_of_trivializedAffineKummerData K F X π hKD hS ff V La A h hP.1 hAh _ a.2 hf0
  have hgood1 : InvariantIdeals.IsFoliationGood K F (InvariantIdeals.awayIn (frameKummerChart ff A La h) (((a : A) : K) : E)) (piGens K X π A) := by
    rw [← hgf]; exact hgood
  rw [← hKf] at hgood1
  have hleAf : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K)) ≤ frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K)) La h :=
    fun x hx ↦ KummerCharts.le_kummerChart K _ _ _ _ _ (mem_of_mem_toE K _) hx
  have hspanAf := piGeneratorsAwaySpan K F X π hS ff V La A h hP.1 hAh _ a.2 hf0 _ hleAf
  have hgoodf : InvariantIdeals.IsGoodAdmissibleCover K F (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K))) (frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K)) La h)
      (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K))) :=
    ⟨KummerCharts.kummerChart_isAdmissibleCover K _ _ (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order (hKD hS ff V La _ h hP.1 htf)
      (piGens_subset K X π _), isGood_congr hspanAf.symm hgood1⟩
  set Af := Desingularization.SemistableReduction.BirationalAlgebra.away A (a : K) with hAfdef
  have hR₁Af : Desingularization.LogRegularModels.localizationAt A p ∈ spec Af := by
    rw [((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).away_chart hAh.1 a.2 hf0).2]
    exact ⟨⟨p, hp, rfl⟩, hU⟩

  obtain ⟨WV, hWV, hVWV, hWVdom⟩ := exists_ambientVariety_of_isFrameOpen ff hP.1.1
  obtain ⟨R₀, hR₀V, j, hj, hj0, Bb, hBb, hR''Bb, hd0⟩ := hA'sub hR''
  have hR₀eq : R₀ = Desingularization.LogRegularModels.localizationAt A p :=
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).dom_eq hWV (hVWV.1 hR₀V) (hVWV.1 (htf.2.1 hR₁Af)) hlR'' hd0 hd₁
  obtain ⟨S, hSfin, hSA, -, hSgen⟩ := hc Af htf.1 htf.2.1
  have hGen : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn Af c S := ⟨hSA, hSgen⟩
  have hvarA : IsNormalVariety (spec Af) := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).spec_var htf.1
  have hAfR'' : Af ≤ R'' := (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.le_of_mem_spec hR₁Af).trans hd₁.1
  obtain ⟨s, hs, hs0, hR''s⟩ := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).charts (R' := R'') hvarA subset_rfl hGen).1
    ⟨⟨R₀, hR₀eq ▸ hR₁Af, j, hj, hj0, Bb, hBb, hR''Bb, hd0⟩, hAfR''⟩
  have hBc : IsAffineChart (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart Af S s) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).blc_chart (s := s) htf.1 hSfin).1
  have hsubA : ∀ R2 ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart Af S s), R2 ∈ normalizedBlowup (spec Af) c := fun R2 h2 ↦
    (((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).charts (R' := R2) hvarA subset_rfl hGen).2 ⟨s, hs, hs0, h2⟩).1
  have hBsub : spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart Af S s) ⊆ normalizedBlowup V c := fun R2 h2 ↦ by
    obtain ⟨R3, hR3, j1, hj1, hj10, B1, hB1, h1, hd3⟩ := hsubA R2 h2
    exact ⟨R3, htf.2.1 hR3, j1, hj1, hj10, B1, hB1, h1, hd3⟩
  have hdomB : ∀ R2 ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart Af S s), ∃ R3 ∈ spec Af, Dominates R2 R3 := fun R2 h2 ↦ by
    obtain ⟨R3, hR3, -, -, -, -, -, -, hd3⟩ := hsubA R2 h2
    exact ⟨R3, hR3, hd3⟩
  have hAfB : Af ≤ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart Af S s := fun x hx ↦ mem_normalize_of_mem (Algebra.subset_adjoin (Or.inl hx))
  obtain ⟨hBh, hKle⟩ := (frameList_pullback K F X π hS ff V (normalizedBlowup V c) La hP.1 hOT hdom).2 Af h _ htf hBc hBsub hAfB

  have hX : IsNormalVariety X := hS.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := hS.2.2.2.2.2.2.1
  have hOverWV : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver WV X := fun R hR ↦ by
    obtain ⟨R₂, hR₂, hd2⟩ := hWVdom R hR
    obtain ⟨J0, -, -, hWeq, -⟩ := ff.isNormalizedBlowupModel
    rw [hWeq] at hR₂
    obtain ⟨Rx, hRx, -, -, -, -, -, -, hdx⟩ := hR₂
    exact ⟨Rx, hRx, dominates_trans hd2 hdx⟩
  have hidl : IsCoherentIdeal WV (pullback X π) :=
    ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_idl hX (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isOpenIn_self (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k) hWV) hOverWV hπ).1
  have hinvWV : ∀ R ∈ WV, ∃ g : K, g ≠ 0 ∧ pullback X π R = spanIn R {g} := by
    intro R hR
    obtain ⟨R₂, hR₂, hd2⟩ := hWVdom R hR
    obtain ⟨J, -, -, hWJ, hinv'⟩ := ff.isNormalizedBlowupModel
    obtain ⟨g, hg0', hg⟩ := hinv' R₂ hR₂
    have hR₂' : R₂ ∈ normalizedBlowup X J := by rw [← hWJ]; exact hR₂
    obtain ⟨R₀', hR₀', -, -, -, -, -, -, hd0'⟩ := hR₂'
    exact ⟨g, hg0', Seeing.pull_principal_of_dominates hX π hR₀' (isLocalSubalgebra_of_mem_variety ff.isNormalVariety hR₂) (isLocalSubalgebra_of_mem_variety hWV hR)
      hd0' hd2 hg⟩
  have hset : InvariantIdeals.IsOpenInVarietyWithInvertibleBoundary K WV (pullback X π) V := ⟨hWV, hidl, hinvWV, hVWV⟩
  have hpre : InvariantIdeals.IsPreGood K F (pullback X π) V :=
    preGood_of_isListedPiece_of_exists_good K F X π (exists_good_trivialisedAffine_of_isListedPiece K F X π hg0 hKD) hS ff V La hP
  have hsE : ((s : K) : E) ∈ spanIn (Statement.mapToExtension K Af) (InvariantIdeals.sectionsOnPiece K c Af) :=
    Submodule.subset_span ⟨s, hSA hs, fun R hR ↦ by rw [hSgen R hR]; exact Submodule.subset_span hs, rfl⟩
  have hs0E : ((s : K) : E) ≠ 0 := by
    intro h0; exact hs0 (Subtype.ext h0)
  obtain ⟨-, hTeq⟩ := (hP1 k E K hS.2.2.2.1 F WV (pullback X π) V c hset hpre hc hinv).2 (identityEtaleNbhd htf.1 htf.2.1)
    (frameKummerChart ff Af La h) hgoodf ((s : K) : E) hsE hs0E 1 (one_mem _) one_ne_zero
  rw [awayE_one] at hTeq
  obtain ⟨hle1, hint⟩ := blc_le_normalizedBlowupChart_and_isIntegral htf.1 hGen hs
  have hDf := hKD hS ff V La Af h hP.1 htf
  have hKeq : frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart Af S s) (La.pullback V) h =
      InvariantIdeals.normalizationIn (InvariantIdeals.normalizedBlowupChart (Statement.mapToExtension K Af) (InvariantIdeals.sectionsOnPiece K c Af) ((s : K) : E))
        (InvariantIdeals.fractionFieldIn (frameKummerChart ff Af La h)) :=
    kummerChart_eq_normalizationIn (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order hle1 hint
      (fun y ↦ KummerCharts.mem_fractionFieldIn_kummerChart_iff K (Statement.mapToExtension K Af) _ _ _ _ _ hDf y)

  obtain ⟨f', hf'A', g', hg'B, hUf', hUg', hD'eq⟩ := hB.refine hA'c hBc hR'' hR''s
  refine ⟨f', hf'A', hUf', ?_⟩
  have hf'0 : f' ≠ 0 := hUf'.2.1
  have hg'0 : g' ≠ 0 := hUg'.2.1
  have hK1 := kummerChartAwayEq_of_trivializedAffineKummerData K F X π hKD hS ff (normalizedBlowup V c) (La.pullback V) A' h hL' hA'h f' hf'A' hf'0
  have hK2 := kummerChartAwayEq_of_trivializedAffineKummerData K F X π hKD hS ff (normalizedBlowup V c) (La.pullback V) _ h hL' hBh g' hg'B hg'0
  rw [hD'eq] at hK1
  have hring : InvariantIdeals.awayIn (frameKummerChart ff A' (La.pullback V) h) (f' : E) =
      InvariantIdeals.awayIn (frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart Af S s) (La.pullback V) h) (g' : E) := by
    rw [← hK1, ← hK2]
  rw [hring]

  set Bs := frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart Af S s) (La.pullback V) h with hBsdef
  have hTeq' : InvariantIdeals.foliationLogDerivationExtensions K F Bs (piGens K X π Af) =
      InvariantIdeals.derivationSpan (Bs : Set E) (InvariantIdeals.foliationLogDerivationExtensions K F (frameKummerChart ff Af La h) (piGens K X π Af)) := by
    rw [hKeq]; exact hTeq
  have hDle : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart Af S s) g') ≤ InvariantIdeals.awayIn Bs (g' : E) := by
    rw [← hK2]; exact fun x hx ↦ KummerCharts.le_kummerChart K _ _ _ _ _ (mem_of_mem_toE K _) hx
  have hBtr : IsTrivializedAffine (normalizedBlowup V c) (La.pullback V) (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart Af S s) g') h := by
    rw [← hD'eq]; exact isTrivializedAffine_away hA'h hf'A' hf'0
  have hsp1 : spanIn (InvariantIdeals.awayIn Bs (g' : E)) (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart Af S s) g')) =
      spanIn (InvariantIdeals.awayIn Bs (g' : E)) (piGens K X π A') := by
    rw [← hD'eq] at hDle ⊢
    exact piGeneratorsAwaySpan K F X π hS ff (normalizedBlowup V c) (La.pullback V) A' h hL' hA'h f' hf'A' hf'0 _ hDle
  have hsp2 : spanIn (InvariantIdeals.awayIn Bs (g' : E)) (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart Af S s) g')) =
      spanIn (InvariantIdeals.awayIn Bs (g' : E)) (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart Af S s)) :=
    piGeneratorsAwaySpan K F X π hS ff (normalizedBlowup V c) (La.pullback V) _ h hL' hBh g' hg'B hg'0 _ hDle
  have hBsle : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart Af S s) ≤ Bs := fun x hx ↦ KummerCharts.le_kummerChart K _ _ _ _ _ (mem_of_mem_toE K _) hx
  have hsp3 : spanIn Bs (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart Af S s)) = spanIn Bs (piGens K X π Af) :=
    spanIn_piGens_eq_of_dominates hS ff hP.1.1 htf.1 htf.2.1 hAfB hdomB Bs hBsle
  have hsp4 : spanIn (frameKummerChart ff Af La h) (piGens K X π Af) = spanIn (frameKummerChart ff Af La h) (piGens K X π A) :=
    hspanAf
  have hBsfg : Bs.FG := (InvariantIdeals.admissibleCover_fg_integrallyClosed (hKD hS ff (normalizedBlowup V c) (La.pullback V) _ h hL' hBh).fg
    (KummerCharts.kummerChart_isAdmissibleCover K _ _ (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order (hKD hS ff (normalizedBlowup V c) (La.pullback V) _ h hL' hBh)
      (piGens_subset K X π _))).1
  have hCfg : (frameKummerChart ff A La h).FG := (InvariantIdeals.admissibleCover_fg_integrallyClosed hD.fg hadm).1
  have hg'Bs : (g' : E) ∈ Bs := hBsle (Subalgebra.mem_map.2 ⟨g', hg'B, rfl⟩)
  have hg'0E : (g' : E) ≠ 0 := fun h0 ↦ hg'0 (Subtype.ext h0)
  have haC : (((a : A) : K) : E) ∈ frameKummerChart ff A La h :=
    KummerCharts.le_kummerChart K _ _ _ _ _ (mem_of_mem_toE K A) (Subalgebra.mem_map.2 ⟨a, a.2, rfl⟩)
  have ha0E : (((a : A) : K) : E) ≠ 0 := fun h0 ↦ hf0 (Subtype.ext h0)
  have hCf_le : InvariantIdeals.awayIn (frameKummerChart ff A La h) (((a : A) : K) : E) ≤ InvariantIdeals.awayIn Bs (g' : E) := by
    rw [← hKf]
    exact hKle.trans (KummerCharts.le_awayIn Bs (g' : E))
  rw [foliationLogDerivationExtensions_congr_spanIn (K := K) (F := F) (hsp1.symm.trans hsp2),
    foliationLogDerivationExtensions_awayE_eq_derivationSpan K F Bs hBsfg hg'Bs hg'0E (piGens_subset_frameKummerChart ff _ _ h),
    foliationLogDerivationExtensions_congr_spanIn (K := K) (F := F) hsp3, hTeq', derivationSpan_derivationSpan_of_le (KummerCharts.le_awayIn Bs (g' : E)),
    foliationLogDerivationExtensions_congr_spanIn (K := K) (F := F) hsp4, hKf,
    foliationLogDerivationExtensions_awayE_eq_derivationSpan K F (frameKummerChart ff A La h) hCfg haC ha0E (piGens_subset_frameKummerChart ff A La h),
    derivationSpan_derivationSpan_of_le hCf_le]

end Foliation.AllRanks.Global.LocalGoodness
