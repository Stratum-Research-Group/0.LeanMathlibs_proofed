import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PositivePart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherentIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundedNonarchAbsValue
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RestrictedModIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.StalkSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.SpanSubmodule
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.StalkSpan end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.StalkSpan

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace NormalizedBlowupIdealSum

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.StalkSpan

section
variable {k : Type u} [CommRing k] [IsDomain k] [IsLocalRing k] [IsNoetherianRing k] [CharZero k] [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)]
variable {mm : ℕ} {tt : Fin mm → k}
variable {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.isOpenSubspace_self {Y : PointSpace k K} (hY : IsNormalVariety Y) : IsOpenSubspace Y Y :=
  ⟨subset_rfl, fun _ hR => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.varietyProperties k).pt hY hR⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.isOpenSubspace_trans {A B C : PointSpace k K} (h₁ : IsOpenSubspace A B) (h₂ : IsOpenSubspace B C) : IsOpenSubspace A C :=
  ⟨h₁.1.trans h₂.1, h₁.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.isCoherentIdeal_mono {Y Y' : PointSpace k K} {J : IdealSheaf k K} (h : Y' ⊆ Y) (hJ : IsCoherentIdeal Y J) : IsCoherentIdeal Y' J :=
  fun A hA hAs => hJ A hA (hAs.trans h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.exists_dominates_of_mem_normalizedBlowup {W : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ normalizedBlowup W J) :
    ∃ R₀ ∈ W, Dominates R R₀ := by
  obtain ⟨R₀, h0, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R₀, h0, hd⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.isLocalRing_of_isNormalVariety {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.varietyProperties k).pt hW hR
  exact ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.chartAxioms k).spec_iff.1 hA).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.isCentredAt_of_dominates {w : LocalSeminorm k K} {R R₀ : Subalgebra k K} (hd : Dominates R R₀) (hc : w.IsCentredAt R) :
    w.IsCentredAt R₀ := by
  refine ⟨le_trans hd.1 hc.1, fun f hf => ?_⟩
  have hfR : f ∈ R := hd.1 hf
  refine ⟨(hc.2 f hfR).1, ?_⟩
  constructor
  · intro hlt hU
    have hU' : IsUnitIn R f := ⟨hfR, hU.2.1, hd.1 hU.2.2⟩
    exact ((hc.2 f hfR).2.mp hlt) hU'
  · intro hnU
    have hN : f ∈ nonUnitsIn R₀ := ⟨hf, hnU⟩
    exact (hc.2 f hfR).2.mpr (hd.2 hN).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.idealNorm_congr {Y : PointSpace k K} {I J : IdealSheaf k K} (h : ∀ R ∈ Y, I R = J R) (w : LocalSeminorm k K) :
    idealNorm Y I w = idealNorm Y J w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rwa [← h R hR], rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rwa [h R hR], rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.spanIn_spanIn_singleton {R₀ R : Subalgebra k K} (h : R₀ ≤ R) (g : K) : spanIn R (spanIn R₀ {g}) = spanIn R {g} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨r, h r.2⟩, rfl⟩
  · exact Submodule.span_mono (fun x hx => by
      rw [Set.mem_singleton_iff.1 hx]
      exact Submodule.mem_span_singleton_self g)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.spanIn_subset_extendByClosure {Y : PointSpace k K} (hYo : IsOpenSubspace Y Y) {J : IdealSheaf k K} (hJ : IsCoherentIdeal Y J) {R : Subalgebra k K}
    {S : Set K} (hS : S ⊆ extendByClosure Y J R) : spanIn R S ⊆ extendByClosure Y J R := by
  intro x hx
  have hsp : ∀ R' ∈ Y, ((Submodule.span R' (J R') : Submodule R' K) : Set K) = J R' := fun R' hR' =>
    ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties k).at_pt hYo hJ hR').2.1
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero =>
    exact ⟨R.zero_mem, fun R' hR' _ => by
      rw [← hsp R' hR']
      exact (Submodule.span R' (J R')).zero_mem⟩
  | add y z _ _ hy hz =>
    refine ⟨R.add_mem hy.1 hz.1, fun R' hR' hle => ?_⟩
    have h1 := hy.2 R' hR' hle
    have h2 := hz.2 R' hR' hle
    rw [← hsp R' hR'] at h1 h2 ⊢
    exact Submodule.add_mem _ h1 h2
  | smul r y _ hy =>
    refine ⟨?_, fun R' hR' hle => ?_⟩
    · show (r : K) * y ∈ R
      exact R.mul_mem r.2 hy.1
    · have h1 := hy.2 R' hR' hle
      rw [← hsp R' hR'] at h1 ⊢
      have e : r • y = (⟨(r : K), hle r.2⟩ : R') • y := rfl
      rw [e]
      exact Submodule.smul_mem _ _ h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.mul_mem_extendByClosure_idealAdd_idealPow {Y : PointSpace k K} {J₁ J'' : IdealSheaf k K} {d : ℕ} (hd : 1 ≤ d) {R : Subalgebra k K} {a b : K}
    (ha : a ∈ extendByClosure Y J₁ R) (hb : b ∈ extendByClosure Y (idealPow J₁ (d - 1)) R) :
    a * b ∈ extendByClosure Y (idealAdd J'' (idealPow J₁ d)) R := by
  refine ⟨R.mul_mem ha.1 hb.1, fun R' hR' hle => ?_⟩
  have h1 := ha.2 R' hR' hle
  have h2 := hb.2 R' hR' hle
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.idealAdd_apply]
  apply Submodule.mem_sup_right
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.spanSubmodule_idealPow]
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [pow_succ']
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.idealPow_apply, Nat.add_sub_cancel] at h2
  exact Submodule.mul_mem_mul (Submodule.subset_span h1) h2

end

end NormalizedBlowupIdealSum

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves
