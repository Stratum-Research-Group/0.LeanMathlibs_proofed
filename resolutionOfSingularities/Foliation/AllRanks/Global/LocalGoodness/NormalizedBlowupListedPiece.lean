import Foliation.AllRanks.Global.LocalGoodness.NormalizedBlowupTsharpLocalStep
import Foliation.AllRanks.Global.LocalGoodness.PiPrincipalNearPoints

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem normalizedBlowupTsharpEqSpan_of_goodStarLocal_kummerData (hP1 : InvariantIdeals.NormalizedBlowupOfInvariantPreGood.{u}) (hg0 : GoodStarLocal K F X π) (hKD : TrivializedAffineKummerData K F X π) :
    NormalizedBlowupTsharpEqSpan K F X π := by
  intro hS ff V La c hBne hP hc hcos hinv A h A' hAh hA'c hA'sub hAA'
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k

  have hβ : IsCoherentIdeal ff.model ff.β := FieldCriterion.frameReducedIdealIsIdeal_holds k E K F X π hS ff
  obtain ⟨W', hW'⟩ := hP.1.1
  obtain ⟨hBM, hVo, hVξ⟩ := hW'.1 hBne
  obtain ⟨⟨⟨W'', hW'', hopen''⟩, hiff, -, -⟩, -⟩ :=
    FoliationFreePatching.normalizedBlowupStaysOpenInModel k K ff.model ff.β ff.isNormalVariety hβ W' V hBM hVo c hc hcos
  have hOT : ff.IsFrameOpen (normalizedBlowup V c) := by
    refine ⟨W'', fun _ ↦ ⟨hW'', hopen'', fun R hR hnot ↦ ?_⟩, fun hB0 ↦ absurd hB0 hBne.ne_empty⟩
    have h1 : (1 : K) ∈ pullback ff.model ff.β R := by
      by_contra hn; exact hnot hn
    have := (hiff R).1 ⟨hR, h1⟩
    exact hVξ R this.1 (fun h2 ↦ h2 this.2)
  have hdom : ∀ R' ∈ normalizedBlowup V c, ∃ R ∈ V, Dominates R' R := by
    rintro R' ⟨R, hR, -, -, -, -, -, -, hd⟩
    exact ⟨R, hR, hd⟩
  obtain ⟨hL', hL1⟩ := frameList_pullback K F X π hS ff V (normalizedBlowup V c) La hP.1 hOT hdom
  obtain ⟨hA'h, hCC'⟩ := hL1 A h A' hAh hA'c hA'sub hAA'

  set C' := frameKummerChart ff A' (La.pullback V) h with hC'def
  set T := InvariantIdeals.foliationLogDerivationExtensions K F (frameKummerChart ff A La h) (piGens K X π A) with hTdef
  have hA'C' : Statement.mapToExtension K A' ≤ C' := fun x hx ↦ KummerCharts.le_kummerChart K _ _ _ _ _ (mem_of_mem_toE K _) hx
  let t : Set C' := {g | ∃ f' ∈ A', f' ≠ 0 ∧ (g : E) = (f' : E) ∧
    InvariantIdeals.foliationLogDerivationExtensions K F (InvariantIdeals.awayIn C' (f' : E)) (piGens K X π A') =
      InvariantIdeals.derivationSpan (InvariantIdeals.awayIn C' (f' : E) : Set E) T}
  have ht : Ideal.span t = ⊤ := by
    by_contra hne
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hne
    let φ : A' →+* C' := (Subalgebra.inclusion hA'C').toRingHom.comp
      (Subalgebra.equivMapOfInjective A' K.val Subtype.val_injective).toRingEquiv.toRingHom
    have hp : (Q.comap φ).IsPrime := Ideal.IsPrime.comap _
    obtain ⟨f', hf'A', hUf', hloc⟩ := normalizedBlowup_tsharp_eq_span_local hP1 hg0 hKD hS ff hP hc hinv hOT hdom hL' hAh hA'c hA'sub hAA' hA'h
      (R'' := Desingularization.LogRegularModels.localizationAt A' (Q.comap φ)) ⟨Q.comap φ, hp, rfl⟩
    have hf'p : (⟨f', hf'A'⟩ : A') ∉ Q.comap φ := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hp ⟨f', hf'A'⟩).1 hUf'
    apply hf'p
    show φ ⟨f', hf'A'⟩ ∈ Q
    apply hle
    apply Ideal.subset_span
    exact ⟨f', hf'A', hUf'.2.1, rfl, hloc⟩
  have ht0 : ∀ g ∈ t, (g : E) ≠ 0 := by
    rintro g ⟨f', -, hf0, hg, -⟩ h0
    rw [hg] at h0
    exact hf0 (Subtype.ext h0)
  have hPC' : piGens K X π A' ⊆ C' := piGens_subset_frameKummerChart ff A' (La.pullback V) h
  have hfgC' : C'.FG := (InvariantIdeals.admissibleCover_fg_integrallyClosed (hKD hS ff (normalizedBlowup V c) (La.pullback V) A' h hL' hA'h).fg
    (KummerCharts.kummerChart_isAdmissibleCover K _ _ (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order (hKD hS ff (normalizedBlowup V c) (La.pullback V) A' h hL' hA'h)
      (piGens_subset K X π _))).1
  apply Set.Subset.antisymm
  · intro θ hθ
    refine mem_derivationSpan_of_pow_smul_mem_of_span_eq_top C' T t ht θ fun g hg ↦ ?_
    obtain ⟨f', hf'A', hf0, hgf, hloc⟩ := hg
    have hgC : (g : E) ∈ C' := g.2
    have h1 : θ ∈ InvariantIdeals.foliationLogDerivationExtensions K F (InvariantIdeals.awayIn C' (g : E)) (piGens K X π A') :=
      foliationLogDerivationExtensions_subset_awayIn K F C' hgC (ht0 g ⟨f', hf'A', hf0, hgf, hloc⟩) hPC' hθ
    rw [hgf, hloc] at h1
    rw [hgf]
    exact exists_pow_smul_mem_derivationSpan_of_mem_away C' (hgf ▸ hgC) (fun h0 ↦ hf0 (Subtype.ext h0)) T h1
  · intro θ hθ
    refine mem_foliationLogDerivationExtensions_of_mem_awayE_of_span_eq_top K F C' hPC' t ht ht0 θ fun g hg ↦ ?_
    obtain ⟨f', hf'A', hf0, hgf, hloc⟩ := hg
    rw [hgf, hloc]
    exact derivationSpan_subset_derivationSpan_of_le (KummerCharts.le_awayIn C' _) T hθ

theorem normalizedBlowupOfListedPiece_of_goodStar_kummerData (hP1 : InvariantIdeals.NormalizedBlowupOfInvariantPreGood.{u}) (hg0 : GoodStarLocal K F X π) (hg1 : GoodStarFinerCover K F X π)
    (hg2 : GoodStarEtaleDescent K F X π) (hKD : TrivializedAffineKummerData K F X π) : NormalizedBlowupOfListedPiece K F X π :=
  normalizedBlowupOfListedPiece_of_tsharpEqSpan hP1 hg0 hg1 hg2 hKD (normalizedBlowupTsharpEqSpan_of_goodStarLocal_kummerData hP1 hg0 hKD)

theorem normalizedBlowupOfListedPiece_of_finerCover_etaleDescent_kummerData (hP1 : InvariantIdeals.NormalizedBlowupOfInvariantPreGood.{u}) (hg1 : GoodStarFinerCover K F X π)
    (hg2 : GoodStarEtaleDescent K F X π) (hKD : TrivializedAffineKummerData K F X π) : NormalizedBlowupOfListedPiece K F X π :=
  normalizedBlowupOfListedPiece_of_goodStar_kummerData hP1 goodStarLocal_holds hg1 hg2 hKD

end Foliation.AllRanks.Global.LocalGoodness
