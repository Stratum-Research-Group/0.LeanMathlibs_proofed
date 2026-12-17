import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.PowerSeriesExtension.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.PowerSeriesExtension.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BallIndependentOfChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.HomogeneousParts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PositivePart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceIdealPrimality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RestrictedModIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLemma
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.DerivationsFormallyEtale
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TorusTwistLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RestrictedEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels

namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RestrictedEvaluation end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RestrictedEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RestrictedEvaluation end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RestrictedEvaluation

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization


open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RestrictedEvaluation
universe u

namespace MonomialLiftNorm

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.MonomialLiftNorm.untiltNorm_lift_prod_coord_pow {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    (j : S →+* WittVector p O) (τ : Fin n → O) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) :
    untiltNorm V ξ (j (∏ i, C.coord i ^ C.α i)) = V.v (∏ i, τ i ^ C.α i) := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  let u : WittVector p O →* NNReal :=
    { toFun := untiltNorm V ξ, map_one' := hN.2.2.2.2.2.2.2.2.2.1 1 isUnit_one, map_mul' := hN.2.1 }
  have hu : ∀ x, untiltNorm V ξ x = u x := fun _ => rfl
  rw [map_prod j, hu, map_prod u, map_prod V.v]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow j, map_pow u, map_pow V.v]
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, hw, he⟩ := hL.1 i hi
    rw [he]
    show (untiltNorm V ξ (WittVector.teichmuller p (τ i) * w)) ^ _ = _
    rw [hN.2.1, hN.1, hN.2.2.2.2.2.2.2.2.2.1 w hw, mul_one]
  · rw [C.α_zero i hi, pow_zero, pow_zero]

end MonomialLiftNorm

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {mm : ℕ} {tt : Fin mm → Λ}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.liftThroughLogLiftIsChartLift_of_chartAxioms [FaithfulSMul Λ K] (hM : ModelProperties Λ) (hB : ChartAxioms Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.LiftThroughLogLiftIsChartLift Vp tt F := by
  intro _ V W hV hW _ c c' L hAA hΦ Q jQ τQ hQ jQ' τQ' hQ' hspan hcong
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldIsValued_of_untiltNormIsValuation Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) Q.ξ Q.dist
  have : IsDomain (UntiltRing Vp Q.ξ) := hCy.2.1
  have hFF : jQ (c.C.definingEquation p) ∈ Ideal.span {Q.ξ} := by
    obtain ⟨h, he⟩ := hQ.2.2 0 (c.C.definingEquation p)
      (by rw [map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
    have e : (⟨_, h⟩ : Q.R) = 0 := Subtype.ext (by simp)
    rw [e, map_zero] at he
    exact Ideal.Quotient.eq_zero_iff_mem.1
      (IsFractionRing.injective (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (he.trans (map_zero _).symm))
  have hsub : Ideal.span {jQ (c.C.definingEquation p)} ≤ Ideal.span {Q.ξ} :=
    (Ideal.span_singleton_le_iff_mem _).2 hFF
  have hFF' : jQ' (c'.C.definingEquation p) ∈ Ideal.span {Q.ξ} := hsub (hspan ▸ Ideal.mem_span_singleton_self _)
  let g : c'.S →+* UntiltField Vp Q.ξ :=
    (algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ)).comp ((Ideal.Quotient.mk _).comp jQ')
  have hg : ∀ s ∈ Ideal.span {c'.C.definingEquation p}, g s = 0 := by
    intro s hs
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    simp [g, Ideal.Quotient.eq_zero_iff_mem.2 hFF']
  let θ : c'.A →+* UntiltField Vp Q.ξ := (Ideal.Quotient.lift _ g hg).comp c'.fch.ι
  have hθ : ∀ (a : c'.A) (s : c'.S), Ideal.Quotient.mk _ s = c'.fch.ι a → θ a = g s := by
    intro a s hs
    show Ideal.Quotient.lift _ g hg (c'.fch.ι a) = g s
    rw [← hs, Ideal.Quotient.lift_mk]
  have hAQ : c.A ≤ Q.R := fun a ha => (hQ.1 a ha).1
  have hθψ : ∀ a : c.A, θ (Subalgebra.inclusion hAA a) = Q.η ⟨a, hAQ a.2⟩ := by
    intro a
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (c.fch.ι a)
    have hs' := hΦ a a.2 (hAA a.2) s hs
    rw [show Subalgebra.inclusion hAA a = ⟨a, hAA a.2⟩ from rfl, hθ _ _ hs']
    obtain ⟨h, he⟩ := hQ.2.2 a s hs
    have e2 : g (L.Φ s) = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (jQ s)) := by
      simp only [g, RingHom.comp_apply]
      congr 1
      exact Ideal.Quotient.eq.2 (hsub (hcong s))
    exact e2.trans he
  have hp := RingHom.ker_isPrime (restrictEval Q c.A hAQ)
  have hp' := RingHom.ker_isPrime θ
  have hRV : localizationAt c.A (RingHom.ker (restrictEval Q c.A hAQ)) ∈ V := c.sub ⟨_, hp, rfl⟩
  have hR'W : localizationAt c'.A (RingHom.ker θ) ∈ W := c'.sub ⟨_, hp', rfl⟩
  have hdom : Dominates (localizationAt c'.A (RingHom.ker θ)) (localizationAt c.A (RingHom.ker (restrictEval Q c.A hAQ))) :=
    dominates_localizationAt_ker hAA θ (restrictEval Q c.A hAQ) (fun a => hθψ a)
  set m : c.A := ∏ i, c.xA i ^ c.C.α i with hm
  have hms : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (∏ i, c.C.coord i ^ c.C.α i) = c.fch.ι m := by
    simp only [hm, map_prod, map_pow, c.hx]
  have hπR : (1 : K) ∈ frameBoundaryIdeal F (localizationAt c.A (RingHom.ker (restrictEval Q c.A hAQ))) := by
    rw [c.pi _ ⟨_, hp, rfl⟩]
    obtain ⟨hmQ, he⟩ := hQ.2.2 m _ hms
    have hpos : 0 < Vp.v (∏ i, τQ i ^ c.C.α i) :=
      pos_iff_ne_zero.2 fun e => hQ.2.1.2.1 (Vp.eq_zero _ e)
    have hQm : untiltFieldNorm Vp Q.ξ (Q.η ⟨(m : K), hmQ⟩) = Vp.v (∏ i, τQ i ^ c.C.α i) := by
      rw [show Q.η ⟨(m : K), hmQ⟩ = _ from he.symm, hCy.2.2.2.2.2.1, hCy.1,
        MonomialLiftNorm.untiltNorm_lift_prod_coord_pow Q.dist c.C jQ τQ hQ.2.1]
    have hne : restrictEval Q c.A hAQ m ≠ 0 := by
      intro h0
      have h00 : Q.η ⟨(m : K), hmQ⟩ = 0 := h0
      rw [h00, (hCy.2.2.2.2.1 0).2 rfl] at hQm
      exact hpos.ne hQm
    have hnk : m ∉ RingHom.ker (restrictEval Q c.A hAQ) := fun h => hne (RingHom.mem_ker.1 h)
    have hxa0 := NormalizedBlowupLocalization.coe_ne_zero_of_not_mem hnk
    have hinv : ((m : c.A) : K)⁻¹ ∈ localizationAt c.A (RingHom.ker (restrictEval Q c.A hAQ)) :=
      Algebra.subset_adjoin (Or.inr ⟨_, hnk, rfl⟩)
    have h1 : (1 : K) =
        (⟨_, hinv⟩ : localizationAt c.A (RingHom.ker (restrictEval Q c.A hAQ))) • ((m : c.A) : K) := by
      rw [Subalgebra.smul_def]
      exact (inv_mul_cancel₀ hxa0).symm
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨⟨MV, hMV, hVMV⟩, -⟩ := hV
  obtain ⟨⟨MW, hMW, hWMW⟩, -⟩ := hW
  have hRX := ((hM.var hMV).2.2.2.2.2 _).1 ⟨hVMV.1 hRV, hπR⟩
  have hπR' : (1 : K) ∈ frameBoundaryIdeal F (localizationAt c'.A (RingHom.ker θ)) :=
    Submodule.subset_span ⟨_, hRX.1, hdom, hRX.2⟩
  have hR'X := ((hM.var hMW).2.2.2.2.2 _).1 ⟨hWMW.1 hR'W, hπR'⟩
  have hRR := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties.eq_of_dominates_common hB F.var hR'X.1 hRX.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hp')
    ⟨le_rfl, fun _ h => h⟩ hdom
  have hA'R : ∀ a ∈ c'.A, a ∈ localizationAt c.A (RingHom.ker (restrictEval Q c.A hAQ)) := fun a ha => by
    rw [← hRR]
    exact Algebra.subset_adjoin (Or.inl ha)
  have hRQ := localizationAt_ker_restrictEval_le_support Q c.A hAQ
  refine ⟨fun a ha => ?_, hQ', fun a s hs => ?_⟩
  · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (c'.fch.ι ⟨a, ha⟩)
    have haQ : a ∈ Q.R := hRQ (hA'R a ha)
    refine ⟨haQ, ?_⟩
    have hv := apply_eq_eval_of_mem_localizationAt Q hAA hAQ θ hθψ ha (hA'R a ha) haQ
    show Q.seminorm a ≤ 1
    unfold UntiltPoint.seminorm
    rw [dif_pos haQ, ← hv, hθ _ _ hs]
    exact_mod_cast (hCy.2.2.2.2.2.2 _).2 ⟨_, rfl⟩
  · have ha := hA'R _ a.2
    refine ⟨hRQ ha, ?_⟩
    exact (hθ a s hs).symm.trans (apply_eq_eval_of_mem_localizationAt Q hAA hAQ θ hθψ a.2 ha (hRQ ha))

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
