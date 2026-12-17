import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RelativeResolutionHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.OpenLociOfGradedCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealProductPower
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormDeterminesIntegralClosure
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

theorem localizedFrameProperties (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CommutativeAlgebraHypotheses kb := @Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.generalProperties kb _ _

theorem tiltSideProperties (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : TiltSideProperties kb :=
  ⟨@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.gaussPointExistsUnique kb _ _, @Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.modelProperties kb _ _, @Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.chainProperties kb _ _,
    @Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.subalgebraSpecProperties kb _ _⟩

theorem seeingCenterLogBlowupProperties (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : SeeingCenterAndLogBlowupProperties kb :=
  have E := @Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.orderCalculus kb _ _
  ⟨E.see, E.cn, E.lb⟩

namespace PrincipalIdealNormPower
variable {kb : Type u} [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb]

theorem toFun_pow {K : Type u} [Field K] [Algebra kb K] (w : SeminormPoint kb K) {x : K} (hx : x ∈ w.R) : ∀ n : ℕ, w.v (x ^ n) = w.v x ^ n
  | 0 => by simpa using w.one
  | n + 1 => by rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, toFun_pow w hx n, pow_succ]

theorem isPrincipalAt_pullback_of_idealNorm_pow_eq (hL : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CommutativeAlgebraHypotheses kb) (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) {J₁ J₂ s : IdealSheaf kb A.K} {c d : ℕ}
    (hJ₁ : A.F.IsAdmissibleIdeal A.space J₁) (hJ₂ : A.F.IsAdmissibleIdeal A.space J₂) (hc : 1 ≤ c)
    (h : ∀ w ∈ A.F.tube A.space, A.idealNorm J₁ w ^ c = A.idealNorm J₂ w ^ d) (hs : A.F.IsAdmissibleIdeal A.space s) {R' : Subalgebra kb A.K}
    (hR : R' ∈ normalizedBlowup A.space s) (hP : IsPrincipalAt (pullback A.space J₂) R') : IsPrincipalAt (pullback A.space J₁) R' := by
  have hMX : A.F.IsNormalizedBlowup A.space := (hL.model.self A.F).1
  have hMs := hL.model.isModel_normalizedBlowup hMX hs
  obtain ⟨hVs, -, hMod, hQπ, htube, -⟩ := hL.model.var hMs
  have hos : IsOpenIn (normalizedBlowup A.space s) (normalizedBlowup A.space s) := ⟨subset_rfl, fun _ hR => hL.var.pt hVs hR⟩
  have hQ₂ := hL.localResolutionHypotheses.pq _ _ A.F _ _ J₂ hMs hos hJ₂
  obtain ⟨hsub, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hL.idls.at_pt hos hQ₂.1 hR
  obtain ⟨hπsub, -⟩ := hL.idls.at_pt hos hQπ.1 hR
  obtain ⟨g, hg⟩ := hP
  have hgg : g ∈ spanIn R' {g} := Submodule.subset_span rfl
  have hgR : g ∈ R' := hsub (hg ▸ hgg)
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hf : f ∈ pullback A.space J₂ R' := by rw [hT]; exact Submodule.subset_span hfT
    rw [hg] at hf
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hf
    exact hf0 (by rw [← ha, smul_zero])
  have hm₁ : g ^ d ∈ monomials (pullback A.F.X A.F.π) R' := by
    refine ⟨pow_mem hgR d, pow_ne_zero d hg0, fun x hx => ?_⟩
    obtain ⟨hxR, n, hn⟩ := hQ₂.2.2 R' hR hx
    refine ⟨hxR, n * d, ?_⟩
    have hn' : x ^ n ∈ Submodule.span R' {g} := by
      have hn2 := hn
      rw [hg] at hn2
      simpa only [spanIn, Submodule.span_eq, SetLike.mem_coe] using hn2
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn'
    refine Submodule.mem_span_singleton.2 ⟨a ^ d, ?_⟩
    rw [pow_mul, ← ha]
    simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_pow, mul_pow]
  have hm₂ : (1 : A.K) ∈ monomials (pullback A.F.X A.F.π) R' := by
    refine ⟨one_mem _, one_ne_zero, fun x hx => ⟨hπsub hx, 1, ?_⟩⟩
    exact Submodule.mem_span_singleton.2 ⟨⟨x, hπsub hx⟩, by simp [Subalgebra.smul_def]⟩
  refine Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.isPrincipalAt_of_idealNorm_pow_mul_eq hL hs hJ₁ hR (N := c) hc hm₁ hm₂ fun w hw => ?_
  obtain ⟨hw1, hw2, R₀, hR₀, hwc⟩ := hw
  rw [Set.mem_singleton_iff] at hR₀
  subst hR₀
  have hwT : w ∈ A.F.tube A.space := htube ▸ (⟨hw1, hw2, R₀, hR, hwc⟩ : w ∈ A.F.tube (normalizedBlowup A.space s))
  have e1 := hL.valuation_point.norm_pull A.F.var hVs hMod.1 hJ₂.1 ⟨R₀, hR, hwc⟩
  obtain ⟨g', hg', e2⟩ := (hL.valuation_point.norm hVs hR hwc (Set.finite_singleton g) (Set.singleton_nonempty g)
    (Set.singleton_subset_iff.2 hgR) hg).1
  rw [Set.mem_singleton_iff] at hg'
  subst hg'
  rw [w.one, mul_one, toFun_pow w (hwc.1 hgR), ← e2, e1]
  exact h w hwT

end PrincipalIdealNormPower

def IsPrincipalPullbackIffOfNormPowEq (kb : Type u) [Field kb] : Prop := ∀ (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (J₁ J₂ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb A.K) (c d : ℕ),
  A.F.IsAdmissibleIdeal A.space J₁ → A.F.IsAdmissibleIdeal A.space J₂ → 1 ≤ c → 1 ≤ d → (∀ w ∈ A.F.tube A.space, A.idealNorm J₁ w ^ c = A.idealNorm J₂ w ^ d) →
  ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ R' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalizedBlowup A.space s, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt A.boundaryIdeal R' →
    (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback A.space J₁) R' ↔ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback A.space J₂) R')

theorem isPrincipalPullbackIffOfNormPowEq_of_frameProperties {kb : Type u} [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hL : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CommutativeAlgebraHypotheses kb) : IsPrincipalPullbackIffOfNormPowEq kb :=
  fun A _ _ _ _ hJ₁ hJ₂ hc hd h _ hs _ hR _ =>
    ⟨PrincipalIdealNormPower.isPrincipalAt_pullback_of_idealNorm_pow_eq hL A hJ₂ hJ₁ hd (fun w hw => (h w hw).symm) hs hR,
      PrincipalIdealNormPower.isPrincipalAt_pullback_of_idealNorm_pow_eq hL A hJ₁ hJ₂ hc h hs hR⟩

theorem isPrincipalPullbackIffOfNormPowEq (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : IsPrincipalPullbackIffOfNormPowEq kb := isPrincipalPullbackIffOfNormPowEq_of_frameProperties (localizedFrameProperties kb)

def NormalizedBlowupEqOfNormPowEq (kb : Type u) [Field kb] : Prop := ∀ (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (I₁ I₂ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb A.K) (a b : ℕ),
  A.F.IsAdmissibleIdeal A.space I₁ → A.F.IsAdmissibleIdeal A.space I₂ → 1 ≤ a → 1 ≤ b → (∀ w ∈ A.F.tube A.space, A.idealNorm I₁ w ^ a = A.idealNorm I₂ w ^ b) →
  Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalizedBlowup A.space I₁ = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalizedBlowup A.space I₂

theorem normalizedBlowupEqOfNormPowEq_of_localizedFrameProperties (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (L : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CommutativeAlgebraHypotheses kb) : NormalizedBlowupEqOfNormPowEq kb := by
  intro A I₁ I₂ a b h1 h2 ha hb hn
  have hX : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsNormalSeparatedVariety A.space := A.F.var
  have hM : A.F.IsNormalizedBlowup A.F.X := Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.spaceIsNormalizedBlowup_of_normalizedBlowupIsVariety L.nbl2.normalizedBlowupVariety A.K A.j A.F
  have hO : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsOpenIn A.F.X A.F.X := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupCompEqBlowupMul.isOpenIn_self L.var hX
  have hp1 := (L.idls.ops h1.1 h1.1).2.2.1 a
  have hp2 := (L.idls.ops h2.1 h2.1).2.2.1 b
  have hloc := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureEqOfNormEq kb L.base L.var L.idls L.icl L.valTest L.normalizedBlowup L.nbl2 L.valuation_point A.K A.j A.F A.F.X A.F.X
    (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.powIdeal I₁ a) (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.powIdeal I₂ b) hM hO hp1 hp2 (fun w hw => by
      have e1 : A.idealNorm (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.powIdeal I₁ a) w = A.idealNorm I₁ w ^ a := (L.valuation_point.norm_ops A.F.var h1.1 h1.1 hw.2.2).2.2.1 a
      have e2 : A.idealNorm (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.powIdeal I₂ b) w = A.idealNorm I₂ w ^ b := (L.valuation_point.norm_ops A.F.var h2.1 h2.1 hw.2.2).2.2.1 b
      exact e1.trans ((hn w hw).trans e2.symm))
  rw [← L.nbl2.pow hX h1.1 (by omega : 0 < a), hloc.2, L.nbl2.pow hX h2.1 (by omega : 0 < b)]

theorem normalizedBlowupEqOfNormPowEq (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : NormalizedBlowupEqOfNormPowEq kb := normalizedBlowupEqOfNormPowEq_of_localizedFrameProperties kb (localizedFrameProperties kb)

def SeeingReductionInputs (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  (∀ n, HasPointwiseSeeingAndReductionOfDimLE kb n) ∧ HasLogOrderEventuallyEqBound kb ∧ StableIdealAndLocalizationProperties kb ∧ SeeingCenterAndLogBlowupProperties kb

theorem dominationReductionHypotheses_of_resolutionHypotheses (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ] (h : ResolutionHypothesesOfCharP p κ) :
    letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
    SeeingReductionInputs κ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
