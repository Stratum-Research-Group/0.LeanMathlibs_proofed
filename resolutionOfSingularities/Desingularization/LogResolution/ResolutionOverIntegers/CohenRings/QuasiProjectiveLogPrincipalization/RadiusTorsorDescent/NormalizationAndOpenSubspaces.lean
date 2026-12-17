import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PositivePart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.MonomialHull end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.MonomialHull
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.OpenLoci end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.OpenLoci
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.SeparatedNormalizedBlowup
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution 

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization   

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
variable {mm : ℕ} {tt : Fin mm → k}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.SeparatedNormalizedBlowup.IsSeparated (W : PointSpace k K) : Prop :=
  ∀ R ∈ W, ∀ R' ∈ W, ∀ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) → Dominates O R → Dominates O R' → R = R'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.SeparatedNormalizedBlowup.dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.SeparatedNormalizedBlowup.dominates_trans {R R' R'' : Subalgebra k K} (h1 : Dominates R'' R') (h2 : Dominates R' R) : Dominates R'' R :=
  ⟨h2.1.trans h1.1, fun _ h => h1.2 (h2.2 h)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.SeparatedNormalizedBlowup.isOpenIn_trans {A B C : PointSpace k K} (hAB : IsOpenSubspace A B) (hBC : IsOpenSubspace B C) : IsOpenSubspace A C :=
  ⟨hAB.1.trans hBC.1, hAB.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.SeparatedNormalizedBlowup.isOpenIn_of_subset {A B C : PointSpace k K} (hAC : IsOpenSubspace A C) (hAB : A ⊆ B) : IsOpenSubspace A B := ⟨hAB, hAC.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.SeparatedNormalizedBlowup.mem_normalize_of_mem {C : Subalgebra k K} {x : K} (hx : x ∈ C) : x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization C :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_normalization_iff.2 (by
    have : IsIntegral C (algebraMap C K ⟨x, hx⟩) := isIntegral_algebraMap
    simpa using this)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.SeparatedNormalizedBlowup.normalize_mono (hB : ChartAxioms k) {C C' : Subalgebra k K} (h : C ≤ C') : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization C ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization C' := by
  intro x hx
  refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_normalization_iff.2 (hB.normal_val.2 fun O hO hC'O => ?_)
  exact hB.normal_val.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_normalization_iff.1 hx) O hO (h.trans hC'O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.SeparatedNormalizedBlowup.top_mem_of_isOpenSubspace (hB : ChartAxioms k) {V W : PointSpace k K} (h : IsOpenSubspace V W) (hne : V.Nonempty) : ⊤ ∈ V := by
  obtain ⟨R, hR⟩ := hne
  obtain ⟨A, hA, -, hAV⟩ := h.2 R hR
  exact hAV (hB.top hA.2.1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.SeparatedNormalizedBlowup.top_mem_normalizedBlowup (hB : ChartAxioms k) {W : PointSpace k K} {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    {A : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAW : spec A ⊆ W) : ⊤ ∈ normalizedBlowup W J := by
  have htop : (⊤ : Subalgebra k K) ∈ spec A := hB.top hA.2.1
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hJS⟩ := hJ A hA hAW
  have hf : f ∈ J ⊤ := by rw [hJS ⊤ htop]; exact Submodule.subset_span hfS
  refine ⟨⊤, hAW htop, f, hf, hf0, _, rfl, hB.top fun x => ⟨x, ?_, 1, ?_, one_ne_zero, by simp⟩, dominates_refl _⟩
  · exact mem_normalize_of_mem (Algebra.subset_adjoin (Or.inl (Algebra.mem_top (x := x))))
  · exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization _).one_mem

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.SeparatedNormalizedBlowup.mem_normalizedBlowup_of_subset_of_dominates (hB : ChartAxioms k) {W V0 : PointSpace k K} {m : IdealSheaf k K} (hsep : IsSeparated W) (hV0 : V0 ⊆ W)
    {R R₀ : Subalgebra k K} (hR : R ∈ normalizedBlowup W m) (hR₀ : R₀ ∈ V0) (hd : Dominates R R₀) : R ∈ normalizedBlowup V0 m := by
  obtain ⟨R₁, hR₁, j, hj, hj0, A, hA, hRA, hd1⟩ := hR
  obtain ⟨O, hO, hdO⟩ := hB.val_ex (hB.spec_iff.1 hRA).1
  have := hsep R₁ hR₁ R₀ (hV0 hR₀) O hO (dominates_trans hdO hd1) (dominates_trans hdO hd)
  subst this
  exact ⟨R₁, hR₀, j, hj, hj0, A, hA, hRA, hd1⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
variable {mm : ℕ} {tt : Fin mm → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.SeparatedNormalizedBlowup.mem_normalizedBlowup_pullback_of_dominates (hB : ChartAxioms k) {X Y : PointSpace k K} {J : IdealSheaf k K} (hsep : IsSeparated X)
    (hYX : ∀ R₁ ∈ Y, ∃ R₀ ∈ X, Dominates R₁ R₀) {R R₁ : Subalgebra k K} (hR : R ∈ normalizedBlowup X J) (hRn : IsNormal R)
    (hR₁ : R₁ ∈ Y) (hd : Dominates R R₁) : R ∈ normalizedBlowup Y (pullback X J) := by
  obtain ⟨R₀, hR₀, j, hj, hj0, A, hA, hRA, hd0⟩ := hR
  obtain ⟨O, hO, hdO⟩ := hB.val_ex (hB.spec_iff.1 hRA).1
  have heq : ∀ R₂ ∈ X, Dominates R₁ R₂ → R₂ = R₀ := fun R₂ hR₂ hd2 =>
    hsep R₂ hR₂ R₀ hR₀ O hO (dominates_trans hdO (dominates_trans hd hd2)) (dominates_trans hdO hd0)
  obtain ⟨R₀', hR₀', hd1⟩ := hYX R₁ hR₁
  have h0 := heq R₀' hR₀' hd1
  subst h0
  have hJsub : J R₀' ⊆ pullback X J R₁ := fun f hf => Submodule.subset_span ⟨R₀', hR₀, hd1, hf⟩
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  refine ⟨R₁, hR₁, j, hJsub hj, hj0, _, rfl, hB.mid hRA ?_ ?_, hd⟩
  · rw [hA]
    refine normalize_mono hB (Algebra.adjoin_mono ?_)
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact Or.inl (hd1.1 hx)
    · exact Or.inr ⟨f, hJsub hf, rfl⟩
  · refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties.normalization_le hB (Algebra.adjoin_le ?_) hRn
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hd.1 hx
    · show f / j ∈ R
      induction hf using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨R₂, hR₂, hd2, hg2⟩ := hg
        have := heq R₂ hR₂ hd2
        subst this
        apply hAR
        rw [hA]
        exact mem_normalize_of_mem (Algebra.subset_adjoin (Or.inr ⟨g, hg2, rfl⟩))
      | zero => simp
      | add a b _ _ ha hb => rw [add_div]; exact R.add_mem ha hb
      | smul r a _ ha =>
        rw [Algebra.smul_def, mul_div_assoc]
        exact R.mul_mem (hd.1 r.2) ha

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.SeparatedNormalizedBlowup
