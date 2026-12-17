import Foliation.AllRanks.Global.LocalGoodness.NormalizedBlowupKummerChartsGood

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem normalizedBlowup_exists_goodStar_kummerChart (hP1 : InvariantIdeals.NormalizedBlowupOfInvariantPreGood.{u}) (hg0 : GoodStarLocal K F X π) (hKD : TrivializedAffineKummerData K F X π)
    (hS : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K} {c : IdealSheaf k K}
    (hP : IsListedPiece ff V La) (hc : IsCoherentIdeal V c) (hinv : InvariantIdeals.IsInvariantIdeal K F (pullback X π) V c)
    (hOT : ff.IsFrameOpen (normalizedBlowup V c)) (hdom : ∀ R' ∈ normalizedBlowup V c, ∃ R ∈ V, Dominates R' R) :
    ∀ R' ∈ normalizedBlowup V c, ∃ A' h', IsTrivializedAffine (normalizedBlowup V c) (La.pullback V) A' h' ∧ R' ∈ spec A' ∧
      InvariantIdeals.IsFoliationGoodProjective K F (frameKummerChart ff A' (La.pullback V) h') (piGens K X π A') := by
  intro R' hR'
  have : CharZero k := hS.2.1
  haveI : IsAlgClosed k := hS.1
  haveI : IsAlgClosed E := hS.2.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨R₀, hR₀V, j, hj, hj0, Bb, hBb, hR'Bb, hd⟩ := hR'
  obtain ⟨A, h, hAh, hR₀A, hgc⟩ := exists_good_trivialisedAffine_of_isListedPiece K F X π hg0 hKD hS ff V La hP R₀ hR₀V
  obtain ⟨S, hSfin, hSA, -, hSgen⟩ := hc A hAh.1 hAh.2.1
  have hGen : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn A c S := ⟨hSA, hSgen⟩
  have hvarA : IsNormalVariety (spec A) := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).spec_var hAh.1
  have hAR' : A ≤ R' := (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.le_of_mem_spec hR₀A).trans hd.1
  obtain ⟨s, hs, hs0, hR's⟩ := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).charts (R' := R') hvarA subset_rfl hGen).1
    ⟨⟨R₀, hR₀A, j, hj, hj0, Bb, hBb, hR'Bb, hd⟩, hAR'⟩
  have hA'c : IsAffineChart (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).blc_chart (s := s) hAh.1 hSfin).1
  have hsubA : ∀ R'' ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s), R'' ∈ normalizedBlowup (spec A) c := fun R'' h'' ↦
    (((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).charts (R' := R'') hvarA subset_rfl hGen).2 ⟨s, hs, hs0, h''⟩).1
  have hA'sub : spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) ⊆ normalizedBlowup V c := fun R'' h'' ↦ by
    obtain ⟨R1, hR1, j1, hj1, hj10, B1, hB1, h1, hd1⟩ := hsubA R'' h''
    exact ⟨R1, hAh.2.1 hR1, j1, hj1, hj10, B1, hB1, h1, hd1⟩
  have hdomA : ∀ R'' ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s), ∃ R1 ∈ spec A, Dominates R'' R1 := fun R'' h'' ↦ by
    obtain ⟨R1, hR1, -, -, -, -, -, -, hd1⟩ := hsubA R'' h''
    exact ⟨R1, hR1, hd1⟩
  have hAA' : A ≤ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s := fun x hx ↦ mem_normalize_of_mem (Algebra.subset_adjoin (Or.inl hx))
  obtain ⟨hT', -⟩ := (frameList_pullback K F X π hS ff V (normalizedBlowup V c) La hP.1 hOT hdom).2 A h _ hAh hA'c hA'sub hAA'
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s, h, hT', hR's, ?_⟩

  obtain ⟨WV, hWV, hVWV, hWVdom⟩ := exists_ambientVariety_of_isFrameOpen ff hP.1.1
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
    obtain ⟨R₀', hR₀', -, -, -, -, -, -, hd0⟩ := hR₂'
    exact ⟨g, hg0', Seeing.pull_principal_of_dominates hX π hR₀' (isLocalSubalgebra_of_mem_variety ff.isNormalVariety hR₂) (isLocalSubalgebra_of_mem_variety hWV hR)
      hd0 hd2 hg⟩
  have hset : InvariantIdeals.IsOpenInVarietyWithInvertibleBoundary K WV (pullback X π) V := ⟨hWV, hidl, hinvWV, hVWV⟩
  have hpre : InvariantIdeals.IsPreGood K F (pullback X π) V :=
    preGood_of_isListedPiece_of_exists_good K F X π (exists_good_trivialisedAffine_of_isListedPiece K F X π hg0 hKD) hS ff V La hP
  have hsE : ((s : K) : E) ∈ spanIn (Statement.mapToExtension K A) (InvariantIdeals.sectionsOnPiece K c A) :=
    Submodule.subset_span ⟨s, hSA hs, fun R hR ↦ by rw [hSgen R hR]; exact Submodule.subset_span hs, rfl⟩
  have hs0E : ((s : K) : E) ≠ 0 := by
    intro h0; exact hs0 (Subtype.ext h0)
  obtain ⟨hgood', -⟩ := (hP1 k E K hS.2.2.2.1 F WV (pullback X π) V c hset hpre hc hinv).2 (identityEtaleNbhd hAh.1 hAh.2.1)
    (frameKummerChart ff A La h) hgc ((s : K) : E) hsE hs0E 1 (one_mem _) one_ne_zero
  rw [awayE_one] at hgood'
  obtain ⟨hle1, hint⟩ := blc_le_normalizedBlowupChart_and_isIntegral hAh.1 hGen hs
  have hD := hKD hS ff V La A h hP.1 hAh
  have hKeq : frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) (La.pullback V) h =
      InvariantIdeals.normalizationIn (InvariantIdeals.normalizedBlowupChart (Statement.mapToExtension K A) (InvariantIdeals.sectionsOnPiece K c A) ((s : K) : E))
        (InvariantIdeals.fractionFieldIn (frameKummerChart ff A La h)) :=
    kummerChart_eq_normalizationIn (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order hle1 hint
      (fun y ↦ KummerCharts.mem_fractionFieldIn_kummerChart_iff K (Statement.mapToExtension K A) _ _ _ _ _ hD y)
  have hCle : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s) ≤ InvariantIdeals.normalizationIn (InvariantIdeals.normalizedBlowupChart (Statement.mapToExtension K A) (InvariantIdeals.sectionsOnPiece K c A) ((s : K) : E))
        (InvariantIdeals.fractionFieldIn (frameKummerChart ff A La h)) := by
    rw [← hKeq]
    exact KummerCharts.le_kummerChart K _ _ _ _ _ (mem_of_mem_toE K _)
  have hspan := spanIn_piGens_eq_of_dominates hS ff hP.1.1 hAh.1 hAh.2.1 hAA' hdomA _ hCle
  rw [hKeq]
  exact isFoliationGoodProjective_of_isGood (isGood_congr hspan.symm hgood'.2)

def NormalizedBlowupTsharpEqSpan (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) :
    Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (c : IdealSheaf k K),
    ff.residualLocus.Nonempty → IsListedPiece ff V La → IsCoherentIdeal V c → IsCosupportedIn V c (pullback ff.model ff.β) →
    InvariantIdeals.IsInvariantIdeal K F (pullback X π) V c →
    ∀ (A : Subalgebra k K) (h : Fin La.length → K) (A' : Subalgebra k K), IsTrivializedAffine V La A h →
      IsAffineChart A' → spec A' ⊆ normalizedBlowup V c → A ≤ A' →
      InvariantIdeals.foliationLogDerivationExtensions K F (frameKummerChart ff A' (La.pullback V) h) (piGens K X π A') =
        InvariantIdeals.derivationSpan (frameKummerChart ff A' (La.pullback V) h : Set E)
          (InvariantIdeals.foliationLogDerivationExtensions K F (frameKummerChart ff A La h) (piGens K X π A))

theorem normalizedBlowupOfListedPiece_of_tsharpEqSpan (hP1 : InvariantIdeals.NormalizedBlowupOfInvariantPreGood.{u}) (hg0 : GoodStarLocal K F X π) (hg1 : GoodStarFinerCover K F X π)
    (hg2 : GoodStarEtaleDescent K F X π) (hKD : TrivializedAffineKummerData K F X π) (hT : NormalizedBlowupTsharpEqSpan K F X π) :
    NormalizedBlowupOfListedPiece K F X π := by
  refine normalizedBlowupOfListedPiece_of_kummerChartsGoodStar K F X π fun hS ff V La c hBne hP hc hcos hinv hL' ↦ ⟨?_, hT hS ff V La c hBne hP hc hcos hinv⟩
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hdom : ∀ R' ∈ normalizedBlowup V c, ∃ R ∈ V, Dominates R' R := by
    rintro R' ⟨R, hR, -, -, -, -, -, -, hd⟩
    exact ⟨R, hR, hd⟩
  exact (isListedPiece_of_goodStar_cover K F X π hg0 hKD (goodStarIndepOfTrivialisation_of_finerCover_etaleDescent_kummerData hg1 hg2 hKD) hS ff (normalizedBlowup V c) (La.pullback V) hL'
    (normalizedBlowup_exists_goodStar_kummerChart hP1 hg0 hKD hS ff hP hc hinv hL'.1 hdom)).2

end Foliation.AllRanks.Global.LocalGoodness
