import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.SuccessorBoundaryIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BaseRestriction end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BaseRestriction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BaseRestriction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Set
open Classical
universe u

section
variable {k K K₁ K₂ : Type u} [CommRing k] [Field K] [Field K₁] [Field K₂] [Algebra k K] [Algebra k K₁] [Algebra k K₂]
  [Algebra K K₁] [Algebra K K₂] [Algebra K₁ K₂] [IsScalarTower k K K₁] [IsScalarTower k K K₂] [IsScalarTower k K₁ K₂]
  [IsScalarTower K K₁ K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {nb : ℕ} {tb : Fin nb → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses.isLiftOf_restrict {π : IdealSheaf k K} {U : PointSpace k K} {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {P : UntiltPoint V k K₂ tb} {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (IsScalarTower.toAlgHom k K K₂) P j τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (IsScalarTower.toAlgHom k K K₁) (OrderReductionOnBalls.MonomialNormOnUnitBall.restrict (K := K₁) P) j τ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a ha => ?_, h2, fun a s hsa => ?_⟩
  · obtain ⟨ha1, ha2⟩ := h1 a ha
    refine ⟨show algebraMap K₁ K₂ _ ∈ P.R by rw [algebraMap_toAlgHom_eq (K₁ := K₁)]; exact ha1, ?_⟩
    rw [OrderReductionOnBalls.MonomialNormOnUnitBall.restrict_seminorm, algebraMap_toAlgHom_eq (K₁ := K₁)]; exact ha2
  · obtain ⟨hs, he⟩ := h3 a s hsa
    have hs' : IsScalarTower.toAlgHom k K K₁ (a : K) ∈ (OrderReductionOnBalls.MonomialNormOnUnitBall.restrict (K := K₁) P).R := by
      show algebraMap K₁ K₂ _ ∈ P.R
      rw [algebraMap_toAlgHom_eq (K₁ := K₁)]; exact hs
    refine ⟨hs', he.trans ?_⟩
    rw [OrderReductionOnBalls.MonomialNormOnUnitBall.restrict_eval]
    congr 1
    exact Subtype.ext (algebraMap_toAlgHom_eq (K₁ := K₁) _).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses.restrict_mem_ball {π : IdealSheaf k K} {U : PointSpace k K} {P Q : UntiltPoint V k K₂ tb} {r : NNReal} {s : Bool}
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := π) (U := U) (IsScalarTower.toAlgHom k K K₂) P Q r s) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := π) (U := U) (IsScalarTower.toAlgHom k K K₁) (OrderReductionOnBalls.MonomialNormOnUnitBall.restrict (K := K₁) P)
      (OrderReductionOnBalls.MonomialNormOnUnitBall.restrict (K := K₁) Q) r s := by
  obtain ⟨c, j, j', τ, τ', hP, hQ, hs, hd⟩ := h
  exact ⟨c, j, j', τ, τ', isLiftOf_restrict hP, isLiftOf_restrict hQ, hs, hd⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses.isTiltAt_restrict {P : UntiltPoint V k K₂ tb} {x : K₁} {c : O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsTiltAt P (algebraMap K₁ K₂ x) c) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsTiltAt (OrderReductionOnBalls.MonomialNormOnUnitBall.restrict (K := K₁) P) x c := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1, h2⟩
end

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses.isStable_pullback_move : PullOfStableNormInvariantUnderMoves k p κ red sb tb φ := by
  intro hR K _ _ _ O _ _ _ V B T hV hB i a ha P hP Q hm
  have := hasBoundaryVariety_of_frobeniusLiftBase hR
  have hCy : UntiltFieldIsValued V := hV.2.2.1
  obtain ⟨hP1, hQ1, hball, htilt⟩ := hm
  have hcP := hP1.2.2.1
  have hcQ := hQ1.2.2.1
  rw [untiltIdealNorm_pullToExtension_eq_restrict k T i hCy ha.1 Q hcQ, untiltIdealNorm_pullToExtension_eq_restrict k T i hCy ha.1 P hcP]
  refine ha.2.2.2 _ (restrict_mem_tube k T i hCy P hP) _ ⟨restrict_mem_tube k T i hCy P hP1, restrict_mem_tube k T i hCy Q hQ1, ?_, ?_⟩
  · have hb := restrict_mem_ball (K₁ := T.Kf i) hball
    rw [untiltIdealNorm_boundaryIdeal_succ_eq_restrict k T i hCy P hcP] at hb
    exact hb
  · intro l
    obtain ⟨vb, c, h1, h2, h3⟩ := htilt l.castSucc
    rw [T.v_cast] at h1 h2
    exact ⟨vb, c, isTiltAt_restrict h1, isTiltAt_restrict h2, h3⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses.germAxioms_of_up_trans_mulDown_loc (hup : MonomialAtPullToExtension k p κ red sb tb φ) (htr : MonomialAtTrans k p κ red sb tb φ) (hmd : MonomialAtLeftFactorOfMonomialAtMul k p κ red sb tb φ) (hlo : MonomialAtOfLogRatioLevelSet k p κ red sb tb φ) :
    BaseGermConditions k p κ red sb tb φ :=
  baseGermConditions_of_pullOfStable_of_monomialAt k p κ red sb tb φ (isStable_pullback_inv k p κ red sb tb φ) (isStable_pullback_move k p κ red sb tb φ) hup htr hmd hlo
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GermAxiomClauses
