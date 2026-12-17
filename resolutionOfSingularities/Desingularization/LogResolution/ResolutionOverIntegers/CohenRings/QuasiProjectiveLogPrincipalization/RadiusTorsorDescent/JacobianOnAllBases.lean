import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.SncInvariantOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianBoundedOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.SncStableIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianBoundInputs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BaseInvertibleBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialHull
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

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization


open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace CenteredPullback
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CenteredPullback.isCentredAt_of_dominates {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t} {R R0 : Subalgebra Λ K} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R)
    (hd : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R0) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R0 := by
  refine ⟨hd.1.trans hc.1, fun g hg => ⟨(hc.2 g (hd.1 hg)).1, ?_⟩⟩
  rw [(hc.2 g (hd.1 hg)).2]
  exact ⟨fun h h' => h ⟨hd.1 h'.1, h'.2.1, hd.1 h'.2.2⟩, fun h => (hd.2 ⟨hg, h⟩).2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CenteredPullback.one_notMem_pullback_of_untiltIdealNorm_lt_one {j : ℕ} (F : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K j) {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t} {R : Subalgebra Λ K}
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) (hπ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P < 1) : (1 : K) ∉ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R := by
  intro h1
  let Q := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) P
  have hnn : ∀ x, 0 ≤ P.seminorm x := Q.nonneg
  have hS : ∀ f ∈ {f | ∃ R0 ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R0 ∧ f ∈ F.π R0},
      f ∈ R ∧ P.seminorm f ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := by
    rintro f ⟨R0, hR0, hd, hf⟩
    have hfR0 : f ∈ R0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.subset_of_isCoherentIdeal F.idl (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.exists_isNormalAffineChart_of_mem F.var hR0) hf
    refine ⟨hd.1 hfR0, le_csSup ⟨1, ?_⟩ ⟨R0, hR0, isCentredAt_of_dominates hc hd, f, hf, rfl⟩⟩
    rintro r ⟨R1, hR1, hc1, g, hg, rfl⟩
    exact (hc1.2 g (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.subset_of_isCoherentIdeal F.idl (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.exists_isNormalAffineChart_of_mem F.var hR1) hg)).1
  have hu0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := Real.sSup_nonneg fun r ⟨_, _, _, _, _, hr⟩ => hr ▸ hnn _
  have key : ∀ x ∈ Submodule.span R {f | ∃ R0 ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R0 ∧ f ∈ F.π R0},
      x ∈ R ∧ P.seminorm x ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hS x hx
    | zero =>
      refine ⟨R.zero_mem, ?_⟩
      have : P.seminorm 0 = 0 := by
        rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.seminorm_eq_untiltFieldNorm P P.R.zero_mem]
        have e : (⟨0, P.R.zero_mem⟩ : P.R) = 0 := rfl
        rw [e, map_zero, (((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) P.ξ P.dist).2.2.2.2.1 0).2 rfl]
        simp
      rw [this]; exact hu0
    | add x y _ _ hx hy =>
      exact ⟨R.add_mem hx.1 hy.1, (Q.add x (hc.1 hx.1) y (hc.1 hy.1)).trans (max_le hx.2 hy.2)⟩
    | smul a x _ hx =>
      have e : a • x = (a : K) * x := rfl
      rw [e]
      refine ⟨R.mul_mem a.2 hx.1, ?_⟩
      have hm : P.seminorm ((a : K) * x) = P.seminorm a * P.seminorm x := Q.mul _ (hc.1 a.2) _ (hc.1 hx.1)
      rw [hm]
      exact (mul_le_of_le_one_left (hnn x) (hc.2 _ a.2).1).trans hx.2
  have h1v : P.seminorm 1 = 1 := Q.one
  have := (key 1 h1).2
  rw [h1v] at this
  linarith
end
end CenteredPullback

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)
variable [Fact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters B.F tt)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.jacobian_of_jacobianMultiplicativeAndBoundedOnBall [IsLocalRing k] [FaithfulSMul k K] (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sb tt φb) (hAC : MonicPolynomialsHaveRoots V) (h2a : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.JacobianIsInvertibleMonomialIdeal V tt (T.X' i).F) (h2b : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.JacobianMultiplicativeAndBoundedOnBall V tt (T.X' i).F)
    (hO : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.IsOpenInBlowupOfStableIdeal V tt T i) (hG : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.ExistsBoundaryPointOverGaussPoint V tt T i) (hC : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableIdealNormConstantOnGaussBall V tt T i)
    (hM : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.InvertibleMonomialNormEqAtGaussPoint V tt T i) : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.JacobianNormLowerBound V tt T i := by
  intro i w ε Ψ m s' Vt V' hw hε hΨ hsnc hSD hmI hmInv hmMono hVt hVtD hs' hV' hV'D hOv P hP hu a hJ n hn r hr0 hr
  obtain ⟨u, huL, hPu, hlev⟩ := hu
  have hVtS := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.DominatedSncLocus.isSncInvariantOpen_of_isChainDomain V (some B.N) (T.X' (i+1)) Vt hVtD
  have hV'S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.DominatedSncLocus.isSncInvariantOpen_of_isChainDomain V (some B.N) (T.X' (i+1)) V' hV'D
  obtain ⟨⟨Jc, hJcM, hJcJ⟩, hJuniq, -⟩ := h2a (i+1) hAC Vt V' hVtS hV'S hOv
  obtain ⟨P₁, hP₁, hP₁u⟩ := hG i V' hV'D P hP u huL hPu
  obtain ⟨hIdl, hOpen⟩ := hO i s' Vt V' hVtD hs' hV' hV'D hOv
  have hr1 : r ≤ 1 := by
    have : Real.exp (-(2 * ε)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hconst := hC i w ε Ψ m s' Vt V' hw hε hΨ hsnc hSD hmI hmInv hmMono hVt hVtD hs' hV' hV'D hOv u huL hlev
    P₁ hP₁ hP₁u r hr0 hr
  have hδn : ∃ R ∈ V', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P₁ R ∧ ∃ δ ≤ n, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R δ := by
    have hf1 : FaithfulSMul k (T.Kf (i+1)) := by
      rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k K (T.Kf (i+1))]
      exact (algebraMap K (T.Kf (i+1))).injective.comp (FaithfulSMul.algebraMap_injective k K)
    have hFN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ k red eb mm sb tt φb hD
    have hMod := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hD hFN
    have hsc1 : BoundaryContainsParameters (T.X' (i+1)).F tt :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hD) (Fact.out : BoundaryContainsParameters B.F tt) (T.X' (i+1))
    obtain ⟨⟨-, -, ⟨R, hR, hcR⟩, -⟩, hπ1⟩ := hP₁
    obtain ⟨W, hW, hV'W⟩ := hV'D.1
    have h1R := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CenteredPullback.one_notMem_pullback_of_untiltIdealNorm_lt_one (T.X' (i+1)).F hcR hπ1
    have hδR := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.dimAddPDegreeEq_of_mem_boundary hD hFN _ hsc1 W hW R (hV'W.1 hR) h1R
    obtain ⟨R₀, hR₀, hd₀⟩ := (hMod.var hW).2.2.1.1 R (hV'W.1 hR)
    have h1R₀ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CenteredPullback.one_notMem_pullback_of_untiltIdealNorm_lt_one (T.X' (i+1)).F
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CenteredPullback.isCentredAt_of_dominates hcR hd₀) hπ1
    obtain ⟨δ, hδn, hδ⟩ := hn R₀ hR₀ h1R₀
    have hδ₀ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.dimAddPDegreeEq_of_mem_boundary hD hFN _ hsc1 _ (hMod.self (T.X' (i+1)).F).1 R₀ hR₀ h1R₀
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DepthDimension.dimAddPDegreeEq_unique hδ hδ₀] at hδn
    exact ⟨R, hR, hcR, _, hδn, hδR⟩
  have hb := (h2b (i+1) hAC).2 Vt V' (pullback (T.X' (i+1)).F.X s') hVtS hV'S hIdl hOpen P₁ hP₁ r hr0 hr1 hconst n hδn
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V' Jc P₁) (hJcJ P₁ hP₁)
  have ha : a = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V' Jc P := hJuniq P hP a _ hJ (hJcJ P hP)
  rw [ha, ← hM i V' Jc hV'D hJcM u huL P P₁ hP hP₁ hPu hP₁u]
  exact hb

end

section
variable (k : Type u) [CommRing k] [IsDomain k] [IsLocalRing k] [IsNoetherianRing k] [CharZero k] [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] (p : ℕ) [Fact p.Prime]
variable {mm : ℕ} {tt : Fin mm → k}
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.jacobianOnAllBases_of_multiplicativeAndBounded (h2a : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.JacobianIdealPropertyOnAllBases k p κ red sb tt φb) (h2b : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.JacobianMultiplicativeAndBoundedOnBallAtAllTowerLevels k p κ red sb tt φb) (hgl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.JacobianBoundInputsOnAllBases k p κ red sb tt φb) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.JacobianNormLowerBoundOnAllBases k p κ red sb tt φb := by
  intro hk K _ _ _ O _ _ _ V B T hT hV hB
  haveI : Fact (BoundaryContainsParameters B.F tt) := ⟨(by assumption : _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsAdmissibleBase _ p tt B).2.1⟩
  have hgl' := hgl hk K O V B T hT hV hB
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.jacobian_of_jacobianMultiplicativeAndBoundedOnBall V T hk hV.1 (h2a hk K O V B T hT hV hB) (h2b hk K O V B T hT hV hB) (fun i => (hgl' i).1)
    (fun i => (hgl' i).2.1) (fun i => (hgl' i).2.2.1) (fun i => (hgl' i).2.2.2)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
