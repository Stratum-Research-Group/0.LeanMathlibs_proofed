import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuationSubalgebraOfPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.HomogeneousParts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RestrictedExponent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.BoundaryRegularOpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CenteredValuationIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.TorsorLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.PrincipalPointDominatesCenter
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.DominationComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PullToExtensionInvertibility
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.PrincipalLevelIdeals end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.PrincipalLevelIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LogBlowupTube
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution 

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.TorsorLogResolution

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
universe u

namespace PrincipalPullback

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.TorsorLogResolution 

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LogBlowupTube.PrincipalPullback.v_zero (w : LocalSeminorm k K) : w.v 0 = 0 :=
  (w.supp 0 (zero_mem _)).2 (fun h => h.2.1 rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LogBlowupTube.PrincipalPullback.v_le_of_mem_span (w : LocalSeminorm k K) {R₁ : Subalgebra k K} (hc : w.IsCentredAt R₁) {S : Set K} (hS : S ⊆ R₁) {M : ℝ}
    (hM0 : 0 ≤ M) (hValLeOnGenerators : ∀ s ∈ S, w.v s ≤ M) : ∀ x ∈ spanIn R₁ S, x ∈ R₁ ∧ w.v x ≤ M := by
  intro x hx
  have hx' : x ∈ Submodule.span R₁ S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact ⟨hS hy, hValLeOnGenerators y hy⟩
  | zero => exact ⟨zero_mem _, by rw [v_zero]; exact hM0⟩
  | add x y _ _ hx hy =>
    exact ⟨add_mem hx.1 hy.1, (w.add _ (hc.1 hx.1) _ (hc.1 hy.1)).trans (max_le hx.2 hy.2)⟩
  | smul a x _ hx =>
    have e : a • x = (a : K) * x := rfl
    rw [e]
    refine ⟨mul_mem a.2 hx.1, ?_⟩
    rw [w.mul _ (hc.1 a.2) _ (hc.1 hx.1)]
    have := (hc.2 _ a.2).1
    nlinarith [w.nonneg (a : K), w.nonneg x, hx.2, mul_le_mul this hx.2 (w.nonneg x) zero_le_one]

end

variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LogBlowupTube.PrincipalPullback.tubeCentredOnLogBlowup_of_modelProperties (hM : ModelProperties k) (hP : ValuativePointProperties k) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.TorsorLogResolution.TubeCentredOnLogBlowup k := by
  intro K _ _ _ j F W V mm hW hVW hmI hmM w hw
  obtain ⟨hwX, hw1, R₀, hR₀V, hc₀⟩ := hw
  have hcos : IsCosupportedIn V mm (pullback F.X F.π) := by
    intro R hR g hg
    obtain ⟨A, hA, hRA, hAV⟩ := hVW.2 R hR
    obtain ⟨S, _, _, ⟨f, hfS, hf0⟩, hSR⟩ := hmI A hA hAV
    have hf : f ∈ mm R := by rw [hSR R hRA]; exact Submodule.subset_span hfS
    have hne : (mm R ∩ boundaryMonoid (pullback F.X F.π) R).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : f ∈ spanIn R (mm R ∩ boundaryMonoid (pullback F.X F.π) R) := by rw [← hmM R hR]; exact hf
      rw [hne] at h0
      have h0' : f ∈ Submodule.span R (∅ : Set K) := h0
      rw [Submodule.span_empty, Submodule.mem_bot] at h0'
      exact hf0 h0'
    obtain ⟨m, hmm, hmono⟩ := hne
    obtain ⟨hgR, n, hn⟩ := hmono.2.2 hg
    exact ⟨hgR, n, Submodule.span_mono (Set.singleton_subset_iff.2 hmm) hn⟩
  have hpos := hM.pos hW hVW hmI hcos ⟨hwX, hw1, R₀, hR₀V, hc₀⟩
  obtain ⟨R₁, hR₁, hc₁, f, hf, hvf⟩ : ∃ R₁ ∈ V, w.IsCentredAt R₁ ∧ ∃ f ∈ mm R₁, 0 < w.v f := by
    by_contra hno
    push Not at hno
    have : idealNorm V mm w ≤ 0 := by
      apply Real.sSup_nonpos
      rintro t ⟨R, hR, hc, f, hf, rfl⟩
      exact hno R hR hc f hf
    linarith
  obtain ⟨A, hA, hR₁A, hAV⟩ := hVW.2 R₁ hR₁
  obtain ⟨S, hSfin, hSA, ⟨f0, hf0S, _⟩, hSR⟩ := hmI A hA hAV
  have hAR₁ : A ≤ R₁ := by
    obtain ⟨p, _, rfl⟩ := hR₁A
    intro x hx
    first
    | exact Algebra.subset_adjoin (Or.inl hx)
    | exact Algebra.subset_adjoin (Set.mem_union_left _ hx)
    | exact?
  have hSR₁ : S ⊆ R₁ := fun x hx => hAR₁ (hSA hx)
  obtain ⟨jj, hjS, hjmax⟩ := hSfin.toFinset.exists_max_image w.v ⟨f0, hSfin.mem_toFinset.2 hf0S⟩
  rw [Set.Finite.mem_toFinset] at hjS
  have hjmax' : ∀ s ∈ S, w.v s ≤ w.v jj := fun s hs => hjmax s (hSfin.mem_toFinset.2 hs)
  have hbd := v_le_of_mem_span w hc₁ hSR₁ (w.nonneg jj) hjmax'
  have hmR : mm R₁ = spanIn R₁ S := hSR R₁ hR₁A
  have hvj : 0 < w.v jj := lt_of_lt_of_le hvf (hbd f (hmR ▸ hf)).2
  have hjR : jj ∈ w.R := hc₁.1 (hSR₁ hjS)
  have hu : IsUnitIn w.R jj := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.isUnitIn_point_of_toFun_ne_zero hjR hvj.ne'
  have hjm : jj ∈ mm R₁ := by rw [hmR]; exact Submodule.subset_span hjS
  have hCow : Algebra.adjoin k ((R₁ : Set K) ∪ (fun f => f / jj) '' mm R₁) ≤ RadiusTorsor.valuationSubalgebra w := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨g, hg, rfl⟩)
    · exact ⟨hc₁.1 hx, (hc₁.2 x hx).1⟩
    · have hg' := hbd g (hmR ▸ hg)
      have hgR : g ∈ w.R := hc₁.1 hg'.1
      refine ⟨?_, ?_⟩
      · show g / jj ∈ w.R
        rw [div_eq_mul_inv]; exact mul_mem hgR hu.2.2
      · show w.v (g / jj) ≤ 1
        rw [div_eq_mul_inv, w.mul _ hgR _ hu.2.2]
        have hi := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.toFun_mul_toFun_inv_eq_one hu
        nlinarith [w.nonneg (jj⁻¹), hg'.2]
  have hnorm : ∀ x : K, IsIntegral w.R x → x ∈ w.R := by
    obtain ⟨⟨s, _, _, hch, hX⟩, _⟩ := F.var
    rw [hX] at hwX
    obtain ⟨AX, hAXs, p, hp, hwp⟩ := Set.mem_iUnion₂.1 hwX
    rw [hwp]
    have hN := (hch AX hAXs).2.2
    exact?
  have hAow := RadiusTorsor.normalization_le_valuationSubalgebra w (hCow.trans (fun x hx => hx.1)) (fun c hc => (hCow hc).2) hnorm
  obtain ⟨R', hR'sp, hcR'⟩ := hP.cen_ex (A := normalization (Algebra.adjoin k ((R₁ : Set K) ∪ (fun f => f / jj) '' mm R₁)))
    (fun x hx => (hAow hx).1) (fun x hx => (hAow hx).2)
  have hR₁R' : R₁ ≤ R' := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := hR'sp
    have hm : x ∈ Algebra.adjoin k ((R₁ : Set K) ∪ (fun f => f / jj) '' mm R₁) :=
      Algebra.subset_adjoin (Or.inl hx)
    have hxN : x ∈ (normalization (Algebra.adjoin k ((R₁ : Set K) ∪ (fun f => f / jj) '' mm R₁)) :
        Subalgebra k K) :=
      Algebra.subset_adjoin (isIntegral_algebraMap (x := (⟨x, hm⟩ :
        Algebra.adjoin k ((R₁ : Set K) ∪ (fun f => f / jj) '' mm R₁))))
    first
    | exact Algebra.subset_adjoin (Or.inl hxN)
    | exact Algebra.subset_adjoin (Set.mem_union_left _ hxN)
    | exact?
  have hdom : Dominates R' R₁ := by
    refine ⟨hR₁R', ?_⟩
    rintro x ⟨hx, hn⟩
    have hlt := (hc₁.2 x hx).2.2 hn
    exact ⟨hR₁R' hx, (hcR'.2 x (hR₁R' hx)).2.1 hlt⟩
  exact ⟨hwX, hw1, R', ⟨R₁, hR₁, jj, hjm, hu.2.1, _, rfl, hR'sp, hdom⟩, hcR'⟩

end PrincipalPullback

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LogBlowupTube
