import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrincipalLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeLogPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkImageRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntegrallyClosedNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupLocalizedIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.QuasiProjectiveFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FlatSeparatedModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveSpaceCoordinateRatios
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StrictNormalCrossingsRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EffectiveCartierPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ReducedInverseImage
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.VanishingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionBlowupFrame
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StalkIdealCartier
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification

section
variable {S : Scheme.{u}} [IsIntegral S] {k K : Type u} [CommRing k] [Field K] [Algebra k K] (M : FunctionFieldModel S k K)

theorem isUnitIn_stalkToField_of_isUnit {x : S} {a : S.presheaf.stalk x} (ha : IsUnit a) : IsUnitIn (M.point x) (IdealSheaves.ValuativeSeparation.stalkToField M x a) := by
  obtain ⟨u, rfl⟩ := ha
  have hmem : ∀ b, IdealSheaves.ValuativeSeparation.stalkToField M x b ∈ M.point x := fun b => by
    have : IdealSheaves.ValuativeSeparation.stalkToField M x b ∈ (M.point x : Set K) := by rw [IdealSheaves.ValuativeSeparation.coe_point_eq_range_stalkToField]; exact ⟨b, rfl⟩
    exact this
  have h1 : IdealSheaves.ValuativeSeparation.stalkToField M x u * IdealSheaves.ValuativeSeparation.stalkToField M x (u⁻¹ : (S.presheaf.stalk x)ˣ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  refine ⟨hmem _, left_ne_zero_of_mul_eq_one h1, ?_⟩
  rw [inv_eq_of_mul_eq_one_right h1]
  exact hmem _

theorem one_mem_closedSubsetIdeal_of_not_mem (Z : Closeds S) (x : S) (hx : x ∉ Z) : (1 : K) ∈ M.closedSubsetIdeal Z (M.point x) := by
  obtain ⟨U, hxU⟩ := LogRegularFrames.exists_affineOpens_mem x
  have hT : IsClosed (U.2.fromSpec.base ⁻¹' (Z : Set S)) := Z.2.preimage U.2.fromSpec.base.hom.continuous
  let T : Set (PrimeSpectrum Γ(S, U)) := U.2.fromSpec.base ⁻¹' (Z : Set S)
  have hT' : IsClosed T := hT
  have hq : U.2.primeIdealOf ⟨x, hxU⟩ ∉ T := by
    intro h
    apply hx
    have := U.2.fromSpec_primeIdealOf ⟨x, hxU⟩
    change U.2.fromSpec.base (U.2.primeIdealOf ⟨x, hxU⟩) ∈ (Z : Set S) at h
    rw [this] at h
    exact h
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal T).mp hT'
  rw [hI, PrimeSpectrum.mem_zeroLocus, Set.not_subset] at hq
  obtain ⟨f, hf, hfq⟩ := hq
  have hfI : f ∈ (Scheme.IdealSheafData.vanishingIdeal Z).ideal U := by
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
    intro q hq'
    have hq'' : q ∈ T := hq'
    rw [hI] at hq''
    exact hq'' hf
  have hxb : x ∈ S.basicOpen f := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.StrictNormalCrossingsCartier.mem_basicOpen_of_mem_primeCompl U x hxU f hfq
  rw [Scheme.mem_basicOpen S f x hxU] at hxb
  have hu := isUnitIn_stalkToField_of_isUnit M hxb
  refine ⟨x, rfl, ?_⟩
  have hg : IdealSheaves.ValuativeSeparation.stalkToField M x ((S.presheaf.germ (U : S.Opens) x hxU).hom f) ∈
      (⋃ V : S.affineOpens, ⋃ h : x ∈ (V : S.Opens),
        (fun a => M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (V : S.Opens) x h).hom a))) ''
          ((Scheme.IdealSheafData.vanishingIdeal Z).ideal V : Set Γ(S, V))) := by
    simp only [Set.mem_iUnion, Set.mem_image]
    exact ⟨U, hxU, f, hfI, rfl⟩
  have e1 : (1 : K) = (⟨_, hu.2.2⟩ : M.point x) • IdealSheaves.ValuativeSeparation.stalkToField M x ((S.presheaf.germ (U : S.Opens) x hxU).hom f) := by
    rw [Subalgebra.smul_def, smul_eq_mul]; exact (inv_mul_cancel₀ hu.2.1).symm
  rw [e1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hg)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer
