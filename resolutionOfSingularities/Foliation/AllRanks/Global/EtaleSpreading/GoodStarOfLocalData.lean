import Foliation.AllRanks.Global.EtaleSpreading.GoodStarShrink
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodLocusProperties
import Foliation.AllRanks.Global.Assembly.DerivationNotionComparison
import Foliation.AllRanks.Local.Slicing.SliceExistence
import Foliation.AllRanks.Global.Assembly.KummerChartTangentReadings

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Loc

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K))

theorem tsharp_isInvolutive (hinv : ∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F) (C : Subalgebra k E) (P : Set E) :
    Local.GoodLocus.IsInvolutive (InvariantIdeals.foliationLogDerivations K F C P) := by
  rintro V ⟨⟨θ, hθF, hθV⟩, hVP⟩ W ⟨⟨η, hηF, hηW⟩, hWP⟩
  refine ⟨⟨⁅θ, η⁆, Local.Slicing.lie_mem_extendedFoliation hinv hθF hηF, fun s => ?_⟩, fun x hx => ?_⟩
  · rw [Derivation.commutator_apply, Derivation.commutator_apply, hηW s, hθV (W s), hθV s, hηW (V s),
      Subalgebra.coe_sub]
  · rw [Derivation.commutator_apply]
    have h := (Submodule.span C P).sub_mem (hVP (W x) (hWP x hx)) (hWP (V x) (hVP x hx))
    simpa [spanIn] using h

def LocallyGoodOn (B : Subalgebra k E) (P : Set E) : Prop :=
  Module.Free B (InvariantIdeals.foliationLogDerivations K F B P) ∧ Module.Finite B (InvariantIdeals.foliationLogDerivations K F B P) ∧
    (∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) ∧
    (∀ (Q : Ideal B) [Q.IsPrime], IsStronglyGood (Statement.localizeDerivationModule (InvariantIdeals.foliationLogDerivations K F B P) Q))

set_option maxHeartbeats 1000000 in

theorem valuationDerivations_le_of_lprimeAt [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (hK : Algebra.IsAlgebraic K E)
    (B : Subalgebra k E) (hfg : B.FG) (hKB : K ≤ InvariantIdeals.fractionFieldIn B) {P : Set E} (hPB : P ⊆ B)
    (μ : AddValuation (InvariantIdeals.fractionFieldIn B) (WithTop ℤ)) (hdiv : Statement.CompleteModels.IsDivisorial k μ) :
    letI : Algebra B (InvariantIdeals.fractionFieldIn B) := (Assembly.toFractionFieldIn B).toAlgebra
    Local.GoodLocus.PreservingDerivationsInValuationSpan μ (InvariantIdeals.foliationLogDerivations K F B P) →
      InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn B) μ ⊆
        InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn B) μ) (InvariantIdeals.foliationLogDerivationExtensions K F B P) := by
  letI : Algebra B (InvariantIdeals.fractionFieldIn B) := (Assembly.toFractionFieldIn B).toAlgebra
  intro hLP θ hθ
  obtain ⟨hθF, hθP, hθO, hθM⟩ := hθ
  have hBL : ∀ b ∈ B, b ∈ InvariantIdeals.fractionFieldIn B := fun b hb => IntermediateField.subset_adjoin k _ hb
  obtain ⟨d, hdB, hd0, hdT⟩ := exists_smul_mem_foliationLogDerivationExtensions K F B hfg hPB (η := θ) ⟨hθF, hθP⟩
  have hdP : ∀ z ∈ InvariantIdeals.fractionFieldIn B, (d • θ) z ∈ InvariantIdeals.fractionFieldIn B := fun z hz => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact (InvariantIdeals.fractionFieldIn B).mul_mem (hBL d hdB) (hθP z hz)
  have hA : Assembly.derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn B) θ hθP ∈
      Submodule.span (InvariantIdeals.fractionFieldIn B) (Local.GoodLocus.fractionFieldExtensions (L := InvariantIdeals.fractionFieldIn B) (InvariantIdeals.foliationLogDerivations K F B P)) := by
    obtain ⟨-, δ, hδ, hδc⟩ := hdT
    have hext : Assembly.derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn B) (d • θ) hdP ∈
        Local.GoodLocus.fractionFieldExtensions (L := InvariantIdeals.fractionFieldIn B) (InvariantIdeals.foliationLogDerivations K F B P) := by
      refine ⟨δ, hδ, fun b => Subtype.ext ?_⟩
      rw [Assembly.derivationRestrictIntermediateField_coe]
      exact hδc b
    have heq : Assembly.derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn B) θ hθP =
        (⟨d, hBL d hdB⟩ : InvariantIdeals.fractionFieldIn B)⁻¹ • Assembly.derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn B) (d • θ) hdP := by
      ext z
      show θ (z : E) = d⁻¹ * (d * θ z)
      field_simp
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hext)
  have hB : Local.GoodLocus.PreservesValuation μ (Assembly.derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn B) θ hθP) := by
    intro f
    by_cases hf0 : f = 0
    · subst hf0
      rw [show (Assembly.derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn B) θ hθP) 0 = 0 from map_zero _]
    · have hfE : (f : E) ≠ 0 := fun h => hf0 (Subtype.ext h)
      obtain ⟨hq, hq0⟩ := (InvariantIdeals.mem_valuationLogDerivations_iff_dlog k E (InvariantIdeals.fractionFieldIn B) μ hdiv θ hθP).1 ⟨hθP, hθO, hθM⟩ f f.2 hfE
      have e : Assembly.derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn B) θ hθP f = ⟨θ f / f, hq⟩ * f := by
        apply Subtype.ext
        show θ (f : E) = θ f / f * f
        rw [div_mul_cancel₀ _ hfE]
      rw [e, AddValuation.map_mul]
      exact le_add_of_nonneg_left hq0
  obtain ⟨n, a, D, ha, hD, hsum⟩ := hLP _ hA hB
  choose δ hδ hext using hD
  choose θi hθiF hθi using fun i => (hδ i).1
  refine ⟨n, fun i => (a i : E), θi, fun i => ⟨(a i).2, ha i⟩, fun i => ⟨hθiF i, δ i, hδ i, hθi i⟩, ?_⟩
  apply InvariantIdeals.derivation_ext_of_agree_on_chart K hK B hKB
  intro c hc
  have h1 : θ c = ((Assembly.derivationRestrictIntermediateField (InvariantIdeals.fractionFieldIn B) θ hθP ⟨c, hBL c hc⟩ : InvariantIdeals.fractionFieldIn B) : E) := rfl
  rw [h1, hsum, Assembly.derivation_sum_smul_apply', Assembly.derivation_sum_smul_apply', IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IntermediateField.coe_mul]
  have h2 : ((D i ⟨c, hBL c hc⟩ : InvariantIdeals.fractionFieldIn B) : E) = ((δ i ⟨c, hc⟩ : B) : E) :=
    congrArg Subtype.val (hext i ⟨c, hc⟩)
  rw [h2, hθi i ⟨c, hc⟩]

set_option maxHeartbeats 1000000 in

theorem pg2_of_locallyGoodOn [CharZero k] [IsAlgClosed k] [IsAlgClosed E]
    (hK : Algebra.IsAlgebraic K E) (hinv : ∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F) (B : Subalgebra k E) (hfg : B.FG) (hKB : K ≤ InvariantIdeals.fractionFieldIn B)
    {P : Set E} (hPB : P ⊆ B) (hB : LocallyGoodOn K F B P) : InvariantIdeals.LatticesInValuationSpans K F B P := by
  obtain ⟨hfree, hfin, hreg, hsg⟩ := hB
  have hTinv := tsharp_isInvolutive K F hinv B P
  intro μ hμ
  letI : Algebra B (InvariantIdeals.fractionFieldIn B) := (Assembly.toFractionFieldIn B).toAlgebra
  haveI : IsFractionRing B (InvariantIdeals.fractionFieldIn B) :=
    InvariantIdeals.algebraOfLe_isFractionRing (InvariantIdeals.fractionFieldIn B) B (fun a ha => IntermediateField.subset_adjoin k _ ha)
      (fun x hx => InvariantIdeals.exists_div_ne_zero_of_mem_fractionFieldIn x hx)
  haveI : IsScalarTower k B (InvariantIdeals.fractionFieldIn B) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hfg
  refine valuationDerivations_le_of_lprimeAt K F hK B hfg hKB hPB μ hμ.1 ?_
  have hC : ∀ x ∈ B, x ∈ InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn B) μ := hμ.2.1
  have hQ : (valuationCenterIdeal B (InvariantIdeals.fractionFieldIn B) μ hC).IsPrime := valuationCenterIdeal_isPrime B _ μ hC
  refine Local.GoodLocus.preservingDerivationsInValuationSpan_of_isStronglyGood k B (InvariantIdeals.fractionFieldIn B) (fun Q' _ => hreg Q') _ hfree hfin hTinv
    (valuationCenterIdeal B (InvariantIdeals.fractionFieldIn B) μ hC) (hsg _) μ hμ.1 ?_
  intro b
  obtain ⟨h1, h2⟩ := hC b b.2
  refine ⟨h2, ⟨fun h => ⟨h1, h⟩, fun h => ?_⟩⟩
  obtain ⟨h3, h4⟩ := h
  exact h4

end Loc

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

variable (K F X π)

def AdaptedChartsLocallyGood : Prop :=
  FoliationSetting K F X π → ∀ (P : StrongVGPoint K F X π) (V : Model k K), IsAdaptedNbhd P V →
    ∀ A : Subalgebra k K, IsAffineChart A → spec A ⊆ V →
    ∀ Q : Ideal (InvariantIdeals.normalizationIn (Statement.mapToExtension K A) (kummerExtension K P.roots P.rootDegree)), Q.IsPrime →
      ∃ h : InvariantIdeals.normalizationIn (Statement.mapToExtension K A) (kummerExtension K P.roots P.rootDegree), h ∉ Q ∧
        LocallyGoodOn K F (InvariantIdeals.awayIn (InvariantIdeals.normalizationIn (Statement.mapToExtension K A) (kummerExtension K P.roots P.rootDegree)) (h : E)) (piGens K X π A)

set_option maxHeartbeats 1000000 in

theorem adaptedChartsGoodStar_of_locallyGood (h : AdaptedChartsLocallyGood K F X π) :
    AdaptedChartsGoodStar K F X π := by
  intro hS P V hV A hA hAV
  have : CharZero k := hS.2.1
  have : IsAlgClosed k := hS.1
  have : IsAlgClosed E := hS.2.2.1
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hadm := isAdmissibleCover_of_adapted hS P V hV A hA hAV
  obtain ⟨-, hK, hfg, hle, hKC, hPA⟩ := admissibleCover_properties hS (identityEtaleNbhd hA hAV) hadm
  have hinv : ∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F := hS.2.2.2.2.2.2.2.2.2.2.2.1
  have hloc := h hS P V hV A hA hAV
  set C' := InvariantIdeals.normalizationIn (Statement.mapToExtension K A) (kummerExtension K P.roots P.rootDegree) with hC'
  have hPC : piGens K X π A ⊆ C' := hPA.trans hle
  let Sg : Set C' := {c | (c : E) ≠ 0 ∧ LocallyGoodOn K F (InvariantIdeals.awayIn C' (c : E)) (piGens K X π A)}
  have hspan : Ideal.span Sg = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hSM⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨g, hgM, hgG⟩ := hloc M hM.isPrime
    have hg0 : (g : E) ≠ 0 := fun h0 => hgM (by rw [show g = 0 from Subtype.ext h0]; exact M.zero_mem)
    exact hgM (hSM (Ideal.subset_span ⟨hg0, hgG⟩))
  obtain ⟨t, htS, ht⟩ := (Ideal.span_eq_top_iff_finite Sg).1 hspan
  have hPF := tsharp_projective_finite_of_cover K hK F C' hfg hKC hPC t ht (fun r hr => (htS hr).1) (fun r hr => by
    haveI := (htS hr).2.1
    exact ⟨Module.Projective.of_free, (htS hr).2.2.1⟩)
  refine ⟨hPF.1, hPF.2, ?_⟩
  apply latticesInValuationSpans_of_local K F C' hfg hPC
  intro μ hμ
  obtain ⟨g, hgQ, hgG⟩ := hloc _ (valuationCenterIdeal_isPrime C' (InvariantIdeals.fractionFieldIn C') μ hμ.2.1)
  have hg0 : (g : E) ≠ 0 := fun h0 => hgQ (by rw [show g = 0 from Subtype.ext h0]; exact Ideal.zero_mem _)
  obtain ⟨hgF, hμg⟩ := hμ.2.1 g g.2
  refine ⟨g, g.2, hg0, ⟨hgF, le_antisymm ?_ hμg⟩, ?_⟩
  · by_contra hlt
    exact hgQ ⟨hgF, lt_of_not_ge hlt⟩
  · exact pg2_of_locallyGoodOn K F hK hinv (InvariantIdeals.awayIn C' (g : E)) (awayIn_fg C' hfg _) (le_fractionFieldIn_awayIn K hKC g.2)
      (hPC.trans (KummerCharts.le_awayIn C' _)) hgG

theorem adaptedChartsNormalisationGood_of_locallyGood (h : AdaptedChartsLocallyGood K F X π) : AdaptedChartsNormalisationGood K F X π :=
  adaptedChartsNormalisationGood_of_goodStar K F X π (adaptedChartsGoodStar_of_locallyGood K F X π h)

end Foliation.AllRanks.Global.EtaleSpreading
