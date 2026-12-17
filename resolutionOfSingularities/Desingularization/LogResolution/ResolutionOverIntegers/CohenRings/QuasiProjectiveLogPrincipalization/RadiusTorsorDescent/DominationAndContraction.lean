import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.PrincipalPointDominatesCenter
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.DominationComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorPullUp
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PullToExtensionInvertibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.CenteredTubePoints end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.CenteredTubePoints
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.RadiusTorsorFrame
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution 

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen

namespace Contraction

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.RadiusTorsorFrame.Contraction.dominates_trans {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R S U : Subalgebra k K}
    (h1 : Dominates R S) (h2 : Dominates S U) : Dominates R U :=
  ⟨le_trans h2.1 h1.1, fun _ hx => h1.2 (h2.2 hx)⟩

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.RadiusTorsorFrame.Contraction.mem_contract {S : Subalgebra k K'} {x : K} : x ∈ comapBase (K := K) S ↔ algebraMap K K' x ∈ S := by
  show IsScalarTower.toAlgHom k K K' x ∈ S ↔ _
  rw [IsScalarTower.toAlgHom_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.RadiusTorsorFrame.Contraction.isLocalRing_contract (S : Subalgebra k K') [IsLocalRing S] : IsLocalRing (comapBase (K := K) S) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  obtain ⟨x, hx⟩ := x
  have hx' : algebraMap K K' x ∈ S := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.RadiusTorsorFrame.Contraction.mem_contract (K := K)).1 hx
  have unit_of : ∀ y : K, ∀ hy : y ∈ comapBase (K := K) S,
      IsUnit (⟨algebraMap K K' y, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.RadiusTorsorFrame.Contraction.mem_contract (K := K)).1 hy⟩ : S) →
      IsUnit (⟨y, hy⟩ : comapBase (K := K) S) := by
    intro y hy hu
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.1 hu
    have e : algebraMap K K' y * (z : K') = 1 := congrArg Subtype.val hz
    have hy0 : y ≠ 0 := by rintro rfl; rw [map_zero, zero_mul] at e; exact zero_ne_one e
    have hz' : (z : K') = algebraMap K K' y⁻¹ := by
      rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right e
    have hyi : y⁻¹ ∈ comapBase (K := K) S :=
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.RadiusTorsorFrame.Contraction.mem_contract (K := K)).2 (hz' ▸ z.2)
    exact IsUnit.of_mul_eq_one ⟨y⁻¹, hyi⟩ (Subtype.ext (mul_inv_cancel₀ hy0))
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (⟨algebraMap K K' x, hx'⟩ : S) with h | h
  · exact Or.inl (unit_of x hx h)
  · right
    have h1 : (1 : K) - x ∈ comapBase (K := K) S := sub_mem (one_mem _) hx
    refine unit_of _ h1 ?_
    convert h using 1
    exact Subtype.ext (by simp)

end

section
variable {k K1 Kc K2 : Type u} [CommRing k] [Field K1] [Field Kc] [Field K2] [Algebra k K1] [Algebra k Kc]
  [Algebra k K2] [Algebra K1 Kc] [IsScalarTower k K1 Kc] [Algebra Kc K2] [IsScalarTower k Kc K2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.RadiusTorsorFrame.Contraction.mem_of_mem_pullback_pullUp_pullUp (X1 : PointSpace k K1) (Xc : PointSpace k Kc) (X2 : PointSpace k K2) (s : IdealSheaf k K1) (R : Subalgebra k K2)
    (M : Submodule R K2)
    (hM : ∀ R₂ ∈ X2, Dominates R R₂ → ∀ Rc ∈ Xc, Dominates (comapBase (K := Kc) R₂) Rc →
      ∀ R1 ∈ X1, Dominates (comapBase (K := K1) Rc) R1 → ∀ f ∈ s R1, algebraMap Kc K2 (algebraMap K1 Kc f) ∈ M) :
    ∀ x ∈ pullback X2 (pullToExtension Xc (pullToExtension X1 s)) R, x ∈ M := by
  intro x hx
  have hx' : x ∈ Submodule.span R {f | ∃ R₂ ∈ X2, Dominates R R₂ ∧ f ∈ pullToExtension Xc (pullToExtension X1 s) R₂} := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | zero => exact M.zero_mem
  | add x y _ _ hx hy => exact M.add_mem hx hy
  | smul a x _ hx => exact M.smul_mem a hx
  | mem y hy =>
    obtain ⟨R₂, hR₂, hd₂, hy⟩ := hy
    have hy' : y ∈ Submodule.span R₂ ((algebraMap Kc K2) ''
        {f | ∃ Rc ∈ Xc, Dominates (comapBase (K := Kc) R₂) Rc ∧ f ∈ pullToExtension X1 s Rc}) := hy
    clear hy
    induction hy' using Submodule.span_induction with
    | zero => exact M.zero_mem
    | add x y _ _ hx hy => exact M.add_mem hx hy
    | smul a x _ hx =>
      have : a • x = (⟨(a : K2), hd₂.1 a.2⟩ : R) • x := rfl
      rw [this]; exact M.smul_mem _ hx
    | mem z hz =>
      obtain ⟨c, ⟨Rc, hRc, hdc, hc⟩, rfl⟩ := hz
      have hc' : c ∈ Submodule.span Rc ((algebraMap K1 Kc) ''
          {f | ∃ R1 ∈ X1, Dominates (comapBase (K := K1) Rc) R1 ∧ f ∈ s R1}) := hc
      clear hc
      induction hc' using Submodule.span_induction with
      | zero => rw [map_zero]; exact M.zero_mem
      | add x y _ _ hx hy => rw [map_add]; exact M.add_mem hx hy
      | smul a x _ hx =>
        have ha : algebraMap Kc K2 (a : Kc) ∈ R :=
          hd₂.1 ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.RadiusTorsorFrame.Contraction.mem_contract (K := Kc)).1 (hdc.1 a.2))
        have : algebraMap Kc K2 (a • x) = (⟨algebraMap Kc K2 (a : Kc), ha⟩ : R) • algebraMap Kc K2 x := by
          show algebraMap Kc K2 ((a : Kc) * x) = algebraMap Kc K2 (a : Kc) * algebraMap Kc K2 x
          rw [map_mul]
        rw [this]; exact M.smul_mem _ hx
      | mem w hw =>
        obtain ⟨f, ⟨R1, hR1, hd1, hf⟩, rfl⟩ := hw
        exact hM R₂ hR₂ hd₂ Rc hRc hdc R1 hR1 hd1 f hf

end

end Contraction

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.RadiusTorsorFrame
