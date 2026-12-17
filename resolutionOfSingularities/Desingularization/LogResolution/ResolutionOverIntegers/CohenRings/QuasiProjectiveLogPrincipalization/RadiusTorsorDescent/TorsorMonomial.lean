import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.GeneratorIdealStability
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherentIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialDegreeIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundedNonarchAbsValue
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RestrictedModIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AbsoluteValueCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LastCoordinateStability
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.StalkSpan
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.UntiltPointRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ExtensionByClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RadiusTorsorFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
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


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace LambdaIdeal

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction 

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]
variable {mm : ℕ} {tt : Fin mm → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.mem_spanIn_singleton {R : Subalgebra k L} {x y : L} : x ∈ spanIn R {y} ↔ ∃ a ∈ R, x = a * y := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.spanIn_subset_spanIn_of_subset {R : Subalgebra k L} {S S' : Set L} (h : S ⊆ spanIn R S') : spanIn R S ⊆ spanIn R S' := by
  unfold spanIn at *
  exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.mem_spanIn_singleton_self (R : Subalgebra k L) (y : L) : y ∈ spanIn R {y} :=
  Submodule.subset_span rfl

end

section
variable {k K : Type u} [CommRing k] [IsDomain k] [IsLocalRing k] [IsNoetherianRing k] [CharZero k] [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i r₀ : ℕ} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.RadiusTorsorFrame T i r₀)
variable [Fact (BoundaryContainsParameters B.F tt)]

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.cubeVariableImage : D.K₂ := algebraMap (T.Kf (i+2)) D.K₂ (T.μ (i+1))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.exists_mem_frame_dominates [FaithfulSMul k D.K₂] {R₀ : Subalgebra k D.K₂} (hR₀ : R₀ ∈ D.X2.F.X) :
    ∃ Rc ∈ (T.X' (i+2)).F.X, Dominates (comapBase (K := T.Kf (i+2)) R₀) Rc := by
  obtain ⟨-, -, S, -, ⟨f, hfS, hf0⟩, hS⟩ :=
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties k).at_pt (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.isOpenSubspace_self D.X2.F.var) D.X2.F.idl hR₀
  have hf : f ∈ D.X2.F.π R₀ := by rw [hS]; exact Submodule.subset_span hfS
  rw [D.rad.2.2.2.1 R₀ hR₀] at hf
  by_contra hne
  push Not at hne
  apply hf0
  have e : ((algebraMap (T.Kf (i+2)) D.K₂) '' {g | ∃ R ∈ (T.X' (i+2)).F.X,
      Dominates (comapBase (K := T.Kf (i+2)) R₀) R ∧ g ∈ pullback (T.X' (i+2)).F.X (T.X' (i+2)).F.π R}) = ∅ := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨g, ⟨R, hR, hd, -⟩, -⟩
    exact hne R hR hd
  unfold pullToExtension spanIn at hf
  rw [e, Submodule.span_empty] at hf
  exact hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.mu_mem_of_mem_frame {Rc : Subalgebra k (T.Kf (i+2))} (hRc : Rc ∈ (T.X' (i+2)).F.X) : T.μ (i+1) ∈ Rc := by
  have h := T.isCube (i+1)
  exact CubeExtension.generator_mem_of_mem_cube (h ▸ hRc)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.torsorMu_mem_of_mem_space [FaithfulSMul k D.K₂] {R₀ : Subalgebra k D.K₂} (hR₀ : R₀ ∈ D.X2.F.X) : cubeVariableImage D ∈ R₀ := by
  obtain ⟨Rc, hRc, hd⟩ := exists_mem_frame_dominates D hR₀
  exact hd.1 (mu_mem_of_mem_frame hRc)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.torsorMu_ne_zero : cubeVariableImage D ≠ 0 := by
  have h := (T.X' (i+2)).indep.ne_zero (Fin.last (i+1))
  rw [T.v_last (i+1)] at h
  exact (map_ne_zero (algebraMap (T.Kf (i+2)) D.K₂)).2 h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.exists_torsorMu_mem_homogeneous : ∃ l, cubeVariableImage D ∈ D.X2.F.G.pc l := by
  have h := D.X2.degv (Fin.castSucc (Fin.last (i+1)))
  rw [D.v_cast (Fin.last (i+1)), T.v_last (i+1)] at h
  exact ⟨_, h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.lambdaIdeal_eq_spanIn_torsorMu [FaithfulSMul k D.K₂] {R : Subalgebra k D.K₂} (hR : ∃ R₀ ∈ D.X2.F.X, Dominates R R₀) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.cubeVariableIdeal D R = spanIn R {cubeVariableImage D} := by
  obtain ⟨R₀, hR₀, hd⟩ := hR
  obtain ⟨Rc, hRc, hdc⟩ := exists_mem_frame_dominates D hR₀
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.cubeVariableIdeal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.pullFromCube pullback
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn_of_subset
    rintro f ⟨R₁, hR₁, hd₁, hf⟩
    have hsub : ((algebraMap (T.Kf (i+2)) D.K₂) '' {g | ∃ R ∈ (T.X' (i+2)).F.X,
        Dominates (comapBase (K := T.Kf (i+2)) R₁) R ∧ g ∈ cubeVariableIdeal T (i+1) R}) ⊆ spanIn R₁ {cubeVariableImage D} := by
      rintro _ ⟨g, ⟨R₂, -, hd₂, hg⟩, rfl⟩
      obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton.1 hg
      exact mem_spanIn_singleton.2 ⟨_, hd₂.1 ha, by rw [map_mul]; rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton.1 (spanIn_subset_spanIn_of_subset hsub hf)
    exact mem_spanIn_singleton.2 ⟨a, hd₁.1 ha, rfl⟩
  · apply spanIn_subset_spanIn_of_subset
    rintro _ rfl
    refine Submodule.subset_span ⟨R₀, hR₀, hd, Submodule.subset_span ⟨T.μ (i+1), ⟨Rc, hRc, hdc, ?_⟩, rfl⟩⟩
    exact mem_spanIn_singleton_self Rc _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.lambdaIdeal_isCoherent_and_invariant [FaithfulSMul k D.K₂] {Y : PointSpace k D.K₂} (hY : ∀ R ∈ Y, ∃ R₀ ∈ D.X2.F.X, Dominates R R₀) :
    IsCoherentIdeal Y (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.cubeVariableIdeal D) ∧ D.X2.F.G.IsHomogeneousIdeal Y (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.cubeVariableIdeal D) := by
  have hμR : ∀ R ∈ Y, cubeVariableImage D ∈ R := fun R hR => by
    obtain ⟨R₀, hR₀, hd⟩ := hY R hR
    exact hd.1 (torsorMu_mem_of_mem_space D hR₀)
  have hμA : ∀ A, spec A ⊆ Y → cubeVariableImage D ∈ A := fun A hA =>
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms.mem_of_forall_mem_spec (fun R hR => hμR R (hA hR))
  refine ⟨fun A _ hA => ⟨{cubeVariableImage D}, Set.finite_singleton _, ?_, ⟨cubeVariableImage D, rfl, torsorMu_ne_zero D⟩,
    fun R hR => lambdaIdeal_eq_spanIn_torsorMu D (hY R (hA hR))⟩, fun A _ _ hA => ⟨{cubeVariableImage D}, ?_, ?_, fun R hR => lambdaIdeal_eq_spanIn_torsorMu D (hY R (hA hR))⟩⟩
  · rintro _ rfl
    exact hμA A hA
  · rintro _ rfl
    exact hμA A hA
  · rintro _ rfl
    exact exists_torsorMu_mem_homogeneous D

end

end LambdaIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves
