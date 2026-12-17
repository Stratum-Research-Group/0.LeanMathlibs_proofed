import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LaurentEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.HomogeneousCubeChartTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableBlowupLogLiftCharts end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableBlowupLogLiftCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization 

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)
variable [Fact (BoundaryContainsParameters B.F tt)]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.cubeChartTower (A : Subalgebra k (T.Kf 0)) (S₀ : Set (T.Kf 0)) :
    (n : ℕ) → Subalgebra k (T.Kf n) × Set (T.Kf n)
  | 0 => (A, S₀)
  | n + 1 => (toricExtensionChart (cubeChartTower A S₀ n).1 (cubeChartTower A S₀ n).2 1 (T.μ n),
      algebraMap (T.Kf n) (T.Kf (n+1)) '' (cubeChartTower A S₀ n).2)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.IsBoundaryGeneratingChart (n : ℕ) (C : Subalgebra k (T.Kf n)) (S : Set (T.Kf n)) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart C ∧ (T.X' n).F.G.IsHomogeneous C ∧ spec C ⊆ (T.X' n).F.X ∧ S ⊆ (C : Set (T.Kf n)) ∧
    (∀ f ∈ S, f ∈ (T.X' n).F.G.pc 0) ∧ ∀ R ∈ spec C, (T.X' n).F.π R = spanIn R S

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.mem_gradedPiece_succ_of_mem_liftedGrading (n : ℕ) (m : Fin (n+1) → ℤ) {x : T.Kf (n+1)}
    (hx : x ∈ extendedGradingPiece (T.X' n).F.G (T.μ n) m) : x ∈ (T.X' (n+1)).F.G.pc m := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨x', hx', rfl⟩ := Submodule.mem_map.1 hy
  simp only [LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom']
  have h1 := (T.isCubeOf n).2.2.2.2.2.1 _ x' hx'
  have h2 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.zpow_mem_piece (T.X' (n+1)).F.G (T.isCubeOf n).2.2.2.2.2.2 (m (Fin.last n))
  rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.zsmul_snoc_zero_one] at h2
  have := (T.X' (n+1)).F.G.mul _ _ _ _ h2 h1
  rwa [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.snoc_zero_last_add_snoc_init] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.gradingInv_succ_of_eq_liftedGrading (n : ℕ) {C : Subalgebra k (T.Kf (n+1))} {G' : TorusGrading k (T.Kf (n+1)) (n+1)}
    (hG' : G'.pc = extendedGradingPiece (T.X' n).F.G (T.μ n)) (h : G'.IsHomogeneous C) : (T.X' (n+1)).F.G.IsHomogeneous C :=
  le_trans h (iSup_mono fun l => inf_le_inf_right _ (fun x hx => mem_gradedPiece_succ_of_mem_liftedGrading T n l (by rw [← hG']; exact hx)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.faithfulSMul_field [FaithfulSMul k K] (i : ℕ) : FaithfulSMul k (T.Kf i) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k K (T.Kf i)]
  exact (algebraMap K (T.Kf i)).injective.comp ((faithfulSMul_iff_algebraMap_injective k K).1 inferInstance)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.chartChain_invariant_succ_and_spec_eq [FaithfulSMul k K] (hV : ToricExtensionIsVariety k) (hG : ToricExtensionGradingExists k) (A : Subalgebra k (T.Kf 0))
    (S₀ : Set (T.Kf 0)) (n : ℕ) (h : IsBoundaryGeneratingChart T n (cubeChartTower T A S₀ n).1 (cubeChartTower T A S₀ n).2) :
    IsBoundaryGeneratingChart T (n+1) (cubeChartTower T A S₀ (n+1)).1 (cubeChartTower T A S₀ (n+1)).2 ∧
    spec (cubeChartTower T A S₀ (n+1)).1 =
      {R' | R' ∈ (T.X' (n+1)).F.X ∧ mapToExtensionField (K' := T.Kf (n+1)) (cubeChartTower T A S₀ n).1 ≤ R'} := by
  have := faithfulSMul_field T n
  obtain ⟨hCc, hCi, hCX, hSC, hS0, hπ⟩ := h
  have htr := (T.isCubeOf n).1
  have hadj := (T.isCubeOf n).2.1
  obtain ⟨G', hG'⟩ := hG (T.Kf n) n (T.X' n).F.G (T.Kf (n+1)) (T.μ n) htr hadj
  obtain ⟨-, -, hch⟩ := hV (T.Kf n) n (T.X' n).F 1 one_pos (T.Kf (n+1)) (T.μ n) G' htr hadj hG'
  obtain ⟨hC1, hGi, hspec, hpull⟩ := hch _ _ hCc hCi hCX hSC hS0 hπ
  have e1 : (cubeChartTower T A S₀ (n+1)).1 = toricExtensionChart (cubeChartTower T A S₀ n).1 (cubeChartTower T A S₀ n).2 1 (T.μ n) := rfl
  have e2 : (cubeChartTower T A S₀ (n+1)).2 = algebraMap (T.Kf n) (T.Kf (n+1)) '' (cubeChartTower T A S₀ n).2 := rfl
  have hspec' : spec (cubeChartTower T A S₀ (n+1)).1 =
      {R' | R' ∈ (T.X' (n+1)).F.X ∧ mapToExtensionField (K' := T.Kf (n+1)) (cubeChartTower T A S₀ n).1 ≤ R'} := by
    rw [e1, hspec, T.isCube n]
  refine ⟨⟨e1 ▸ hC1, gradingInv_succ_of_eq_liftedGrading T n hG' (e1 ▸ hGi), fun R hR => (hspec' ▸ hR).1, ?_, ?_, ?_⟩, hspec'⟩
  · rw [e1, e2]; rintro _ ⟨s, hs, rfl⟩; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.algebraMap_mem_toricExtensionChart _ _ _ _ (hSC hs)
  · rw [e2]; rintro _ ⟨s, hs, rfl⟩
    have := (T.isCubeOf n).2.2.2.2.2.1 0 s (hS0 s hs)
    rwa [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.snoc_zero_zero] at this
  · intro R hR
    have hRX : R ∈ (T.X' (n+1)).F.X := (hspec' ▸ hR).1
    rw [(T.isCubeOf n).2.2.2.1 R hRX, e2]
    exact hpull R (e1 ▸ hR)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.mem_gradedPiece_zero_level (x : T.Kf 0) : x ∈ (T.X' 0).F.G.pc 0 := by
  obtain ⟨b, rfl⟩ := T.base_bij.2 x; exact (T.X' 0).deg0 b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.chartChain_invariant_zero (A : Subalgebra k (T.Kf 0)) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAX : spec A ⊆ (T.X' 0).F.X)
    (S₀ : Set (T.Kf 0)) (hS : S₀ ⊆ (A : Set (T.Kf 0))) (hπ : ∀ R ∈ spec A, (T.X' 0).F.π R = spanIn R S₀) :
    IsBoundaryGeneratingChart T 0 (cubeChartTower T A S₀ 0).1 (cubeChartTower T A S₀ 0).2 :=
  ⟨hA, fun x hx => (le_iSup (fun l => (T.X' 0).F.G.pc l ⊓ Subalgebra.toSubmodule A) 0) ⟨mem_gradedPiece_zero_level T x, hx⟩,
    hAX, hS, fun f _ => mem_gradedPiece_zero_level T f, hπ⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.chartChain_invariant [FaithfulSMul k K] (hV : ToricExtensionIsVariety k) (hG : ToricExtensionGradingExists k) (A : Subalgebra k (T.Kf 0))
    (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAX : spec A ⊆ (T.X' 0).F.X) (S₀ : Set (T.Kf 0)) (hS : S₀ ⊆ (A : Set (T.Kf 0)))
    (hπ : ∀ R ∈ spec A, (T.X' 0).F.π R = spanIn R S₀) :
    ∀ n, IsBoundaryGeneratingChart T n (cubeChartTower T A S₀ n).1 (cubeChartTower T A S₀ n).2
  | 0 => chartChain_invariant_zero T A hA hAX S₀ hS hπ
  | n + 1 => (chartChain_invariant_succ_and_spec_eq T hV hG A S₀ n (chartChain_invariant hV hG A hA hAX S₀ hS hπ n)).1

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower
