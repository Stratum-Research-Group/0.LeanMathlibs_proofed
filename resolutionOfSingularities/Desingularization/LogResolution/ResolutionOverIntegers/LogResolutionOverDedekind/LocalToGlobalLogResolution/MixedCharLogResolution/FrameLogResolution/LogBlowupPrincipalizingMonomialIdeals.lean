import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentConductor
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodChartSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorTailReindexing
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncPrincipalLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogBlowupInModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalIdealProduct
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mul_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ boundaryMonoid π R) (hm' : m' ∈ boundaryMonoid π R) :
    m * m' ∈ boundaryMonoid π R := by
  refine ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := hm.2.2 hf
  obtain ⟨-, n', hn'⟩ := hm'.2.2 hf
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hn'
  refine ⟨hfR, n + n', Submodule.mem_span_singleton.2 ⟨a * b, ?_⟩⟩
  rw [pow_add, ← ha, ← hb, Subalgebra.smul_def, Subalgebra.smul_def, Subalgebra.smul_def]
  push_cast
  ring

theorem isMonomialIdealAt_idealMul {π J J' : IdealSheaf k K} {R : Subalgebra k K} (h : IsMonomialIdealAt π J R) (h' : IsMonomialIdealAt π J' R) :
    IsMonomialIdealAt π (idealMul J J') R := by
  unfold IsMonomialIdealAt at *
  apply Set.Subset.antisymm
  · show (Submodule.span R {f | ∃ a ∈ J R, ∃ b ∈ J' R, f = a * b} : Set K) ⊆
      (Submodule.span R (idealMul J J' R ∩ boundaryMonoid π R) : Set K)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro f ⟨a, ha, b, hb, rfl⟩
    rw [h] at ha
    rw [h'] at hb
    have hab := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at hab
    refine Submodule.span_mono ?_ hab
    rintro _ ⟨x, ⟨hxJ, hx⟩, y, ⟨hyJ, hy⟩, rfl⟩
    exact ⟨Submodule.subset_span ⟨x, hxJ, y, hyJ, rfl⟩, mul_mem_boundaryMonoid hx hy⟩
  · intro x hx
    have hle : Submodule.span R (idealMul J J' R ∩ boundaryMonoid π R) ≤
        Submodule.span R {f | ∃ a ∈ J R, ∃ b ∈ J' R, f = a * b} :=
      Submodule.span_le.2 (fun y hy => hy.1)
    exact hle hx
end

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem isPrincipalAt_pullback_of_idealMul {W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {I J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (vW : IsNormalVariety W) (hI : IsCoherentIdeal W I)
    (hJ : IsCoherentIdeal W J) {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hS : IsLocalSubalgebra S) (hdom : ∃ R ∈ W, Dominates S R)
    (h : IsPrincipalAt (pullback W (idealMul I J)) S) : IsPrincipalAt (pullback W I) S ∧ IsPrincipalAt (pullback W J) S := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hi := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hv := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  obtain ⟨g, hg⟩ := h
  rw [(hi.pull_ops vW hS hdom).1] at hg
  let M₁ : Submodule S K := Submodule.span S {f | ∃ R ∈ W, Dominates S R ∧ f ∈ I R}
  let M₂ : Submodule S K := Submodule.span S {f | ∃ R ∈ W, Dominates S R ∧ f ∈ J R}
  have hMM : M₁ * M₂ = Submodule.span S {g} := by
    apply SetLike.coe_injective
    rw [Submodule.mul_eq_span_mul_set]
    refine Eq.trans ?_ hg
    show (Submodule.span S ((M₁ : Set K) * (M₂ : Set K)) : Set K) =
      (Submodule.span S {f | ∃ a ∈ pullback W I S, ∃ b ∈ pullback W J S, f = a * b} : Set K)
    congr 2
    ext f
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  obtain ⟨R, hR, hSR⟩ := hdom
  have hWW : IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hv.pt vW hR⟩
  obtain ⟨-, -, T₁, -, ⟨f₁, hf₁T, hf₁⟩, hIdealEqSpan⟩ := hi.at_pt hWW hI hR
  obtain ⟨-, -, T₂, -, ⟨f₂, hf₂T, hf₂⟩, hJR⟩ := hi.at_pt hWW hJ hR
  have h1 : f₁ ∈ M₁ := Submodule.subset_span ⟨R, hR, hSR, by rw [hIdealEqSpan]; exact Submodule.subset_span hf₁T⟩
  have h2 : f₂ ∈ M₂ := Submodule.subset_span ⟨R, hR, hSR, by rw [hJR]; exact Submodule.subset_span hf₂T⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    have h12 := Submodule.mul_mem_mul h1 h2
    rw [hMM, Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at h12
    exact mul_ne_zero hf₁ hf₂ h12
  obtain ⟨a, -, ha⟩ := hb.princ_factor hS hg0 hMM
  obtain ⟨c, -, hc⟩ := hb.princ_factor hS hg0 ((mul_comm M₂ M₁).trans hMM)
  refine ⟨⟨a, ?_⟩, ⟨c, ?_⟩⟩
  · show (M₁ : Set K) = _
    rw [ha]
    rfl
  · show (M₂ : Set K) = _
    rw [hc]
    rfl

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalIdealProduct

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalIdealProduct

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem existsLogBlowupPrincipalizingMonomialIdeals (hK1 : LogBlowupPreservesGoodChartSpace.{u} p) (hT : ToricResolutionMonomialIdeal.{u} p) (hSt : GoodSetOfSncOpenInModel.{u} p) : ExistsLogBlowupPrincipalizingMonomialIdeals.{u} p := by
  intro K _ _ _ F hF m D hD Wa N Wb Vb c₁ c₂ hWa hN hNsnc hNπ hlog hWb hVb hVbπ hVbpts hc₁ hc₂ hmono hcos₁ hcos₂
  have hVar := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hMo := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  have hNb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties.{u} p
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hi := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  rcases Vb.eq_empty_or_nonempty with hE | ⟨R0, hR0⟩
  · subst hE
    refine ⟨∅, ⟨c₁, hc₁, fun R hR => by simp at hR, fun R hR => by simp at hR, ?_⟩, fun R hR => by simp at hR,
      fun R hR => by simp at hR, Wb, hWb, ⟨Set.empty_subset _, fun R hR => by simp at hR⟩⟩
    ext R
    simp only [Set.mem_empty_iff_false, false_iff]
    rintro ⟨R₁, hR₁, -⟩
    simp at hR₁
  have vWb : IsNormalVariety Wb := (hMo.var hWb).1
  have vVb : IsNormalVariety Vb := hVar.openVar K Vb Wb vWb hVb ⟨R0, hR0⟩
  have hVbVb : IsOpenSubspace Vb Vb := ⟨subset_rfl, fun R hR => hVar.pt vVb hR⟩
  have hover : LiesOver Vb F.X := fun R hR => (hMo.var hWb).2.2.1.1 R (hVb.1 hR)
  have hNsncP : ∀ R ∈ N, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback F.X F.π) D R := fun R hR => by
    by_cases h1 : (1 : K) ∈ pullback F.X F.π R
    · exact isSncWithDivisors_of_off_boundary p K F D hF hD Wa hWa R (hN.1 hR) h1
    · exact ⟨hNsnc R hR h1, hNπ R hR⟩
  obtain ⟨J, hJ, hJm, hJc, hJeq⟩ := hlog
  have hpt : ∀ R ∈ Vb, Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsGoodBoundaryPoint p (pullback F.X F.π) D R ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogRegularWithDivisorsPrincipal (pullback F.X F.π) D R := by
    intro R hR
    by_cases hs : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback F.X F.π) D R
    · have hSo := sncPrincipalLocusIsOpen p K F D hF hD Wb Vb hWb hVb
      have hSW : IsOpenSubspace {R ∈ Vb | Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback F.X F.π) D R} Wb := ⟨fun R h => hVb.1 h.1, hSo.2⟩
      exact (hSt K F D hF hD Wb _ hWb hSW ⟨R, hR, hs⟩ (fun R h => h.2)).2.2.2.2 R ⟨hR, hs⟩
    · have h1 : (1 : K) ∉ pullback F.X F.π R := fun h1 => hs (isSncWithDivisors_of_off_boundary p K F D hF hD Wb hWb R (hVb.1 hR) h1)
      rcases hVbpts R hR h1 with h | ⟨T, hT, hDominatesPoint⟩
      · exact absurd ⟨h, hVbπ R hR⟩ hs
      · have hRJ : R ∈ normalizedBlowup N J := by
          rw [← hJeq]
          exact ⟨hVb.1 hR, T, hT, hDominatesPoint⟩
        have gN : IsGoodChartSpace p F D N := hSt K F D hF hD Wa N hWa hN ⟨T, hT⟩ hNsncP
        exact (hK1 K F D N J gN hJ hJm hJc).1.2.2.2.2 R hRJ
  have gVb : IsGoodChartSpace p F D Vb := ⟨hF, hD, vVb, hover, hpt⟩
  have hmmI : IsCoherentIdeal Vb (idealMul c₁ c₂) := (hi.ops hc₁ hc₂).1
  have hmmM : ∀ R ∈ Vb, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback F.X F.π) D (idealMul c₁ c₂) R := fun R hR =>
    isMonomialIdealAt_idealMul (π := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) (hmono R hR).1 (hmono R hR).2
  have hmmC : IsCosupportedIn Vb (idealMul c₁ c₂) (pullback F.X F.π) := (hi.ops_cos hVbVb hc₁ hc₂ hcos₁).1 hcos₂
  obtain ⟨m', hm'I, hm'M, hm'C, hsnc, -⟩ := hT K F D Wb Vb hWb hVb gVb (idealMul c₁ c₂) hmmI hmmM hmmC
  have hL : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) D Vb (normalizedBlowup Vb m') := ⟨m', hm'I, hm'M, hm'C, rfl⟩
  have vV'' : IsNormalVariety (normalizedBlowup Vb m') := (hNb.var vVb hm'I).1
  refine ⟨normalizedBlowup Vb m', hL, fun R hR _ => (hsnc R hR).1.1, fun R hR => ?_,
    logBlowupOpenInModel p K F D hF hD Wb Vb _ hWb hVb hL⟩
  obtain ⟨A, hA, hRA, -⟩ := hVar.pt vV'' hR
  have hloc : IsLocalSubalgebra R := (hb.pt ⟨A, hA, hRA⟩).1
  exact ⟨(hsnc R hR).1.2, isPrincipalAt_pullback_of_idealMul vVb hc₁ hc₂ hloc (TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup hR) (hsnc R hR).2⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
