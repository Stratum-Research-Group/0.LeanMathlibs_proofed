import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTowerGerm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.EventuallyEmptyWalls
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CenterValuationRank
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ChartKrullDimBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels

namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RationalIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RationalIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm

namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization


open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RationalIdeals Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm
universe u

namespace EmptyOfLowDimension


open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension 

variable {k K : Type u} [CommRing k] [IsDomain k] [IsLocalRing k] [IsNoetherianRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F}
variable [Fact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters B.F tt)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.EmptyOfLowDimension.exists_empty_of_ringKrullDim_le {dd : ℕ} (hk : ringKrullDim k ≤ ((dd : ℕ) : WithBot ℕ∞)) (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms V tt B T) : ∃ D, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeTowerGerm h).WallsEmptyAboveDim D := by
  obtain ⟨d, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.exists_ringKrullDim_chart_le_of_isNormalVariety hk (T.X' 0).F.var
  refine ⟨d, fun S k' hk' hW => Set.eq_empty_iff_forall_notMem.2 fun w hw => ?_⟩
  obtain ⟨φ, c, hφ, hli⟩ := hW
  have hwL : w.1 ∈ (T.X' 0).F.normSphere := w.2
  obtain ⟨⟨-, -, Rc, hRc, hc⟩, hπ⟩ := hwL
  obtain ⟨A, hch, q, hq, rfl, hA⟩ := hd Rc hRc
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hch.1
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨hloc, hnoeth, hdim⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.localizationAt_isLocalRing_isNoetherianRing hq
  have hlg : ∀ a : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StableRationalIdeal V tt B T 0, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm a w ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.logValueSpan w.1 (localizationAt A q) := by
    intro a
    have hm := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.log_idealNorm_mem_logValueSpan (T.X' 0).F.var a.hJ.1 hRc hc (h.norm_pos 0 a.J a.hJ w).1
    have hs := Submodule.smul_mem _ ((a.D : ℚ)⁻¹) hm
    rw [Rat.smul_def] at hs
    push_cast at hs
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.logNorm]
    rw [div_eq_inv_mul]
    exact_mod_cast hs
  have hone : (1 : ℝ) ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.logValueSpan w.1 (localizationAt A q) := by
    have hm := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.log_idealNorm_mem_logValueSpan (T.X' 0).F.var (T.X' 0).F.idl hRc hc (by rw [hπ]; exact Real.exp_pos _)
    rw [hπ, Real.log_exp] at hm
    simpa using Submodule.neg_mem _ hm
  have hmem : ∀ j, (Fin.cons (1 : ℝ) c : Fin (k' + 1) → ℝ) j ∈
      Submodule.span ℚ (Set.range fun x : {x : T.Kf 0 // x ∈ localizationAt A q ∧ 0 < w.1.v x} => Real.log (w.1.v x.1)) := by
    intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [Fin.cons_zero]; exact hone
    · simp only [Fin.cons_succ]
      rw [← hφ l w hw]
      exact Submodule.sub_mem _ (hlg _) (hlg _)
  obtain ⟨e, he⟩ := Desingularization.Patching.PointwiseModelSystem.CubeCombinatorics.exists_linearIndependent_comp_of_mem_span _ hli hmem
  have hr := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.card_le_ringKrullDim_of_linearIndependent_log w.1 hc (fun j => (e j).1) (fun j => (e j).2.1) (fun j => (e j).2.2) he
  have h1 : (((k' + 1 : ℕ)) : WithBot ℕ∞) ≤ ((d : ℕ) : WithBot ℕ∞) := (hr.trans hdim).trans hA
  have h2 : k' + 1 ≤ d := by exact_mod_cast h1
  omega

end EmptyOfLowDimension

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.exists_empty_germ (k : Type u) [CommRing k] [IsDomain k] [IsLocalRing k] [IsNoetherianRing k] [CharZero k] {mm : ℕ} {tt : Fin mm → k} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] (p : ℕ)
    [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k} : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermEventuallyEmpty k p κ red sb tt φb := by
  intro hB K _ _ _ O _ _ _ V B T h _
  haveI : Fact (BoundaryContainsParameters B.F tt) := ⟨(by assumption : _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsAdmissibleBase _ p tt B).2.1⟩
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.EmptyOfLowDimension.exists_empty_of_ringKrullDim_le hB.dim.le h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
