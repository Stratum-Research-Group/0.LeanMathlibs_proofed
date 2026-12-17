import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DominatingPreimagePoint
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

theorem isLocalSubalgebra_of_mem_normalizedBlowup {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (hB : ChartAxioms k)
    {W : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ normalizedBlowup W J) : IsLocalSubalgebra R := by
  obtain ⟨_, _, _, _, _, _, _, hsp, _⟩ := h
  exact (hB.spec_iff.1 hsp).1

variable {Λ : Type u} [CommRing Λ]

noncomputable def ambientToExtensionField (D : DivisorData Λ) : D.ym.η →ₐ[Λ] D.Hp.K := (IsScalarTower.toAlgHom Λ D.H.K D.Hp.K).comp D.ym.ρ

theorem ambientToExtensionField_apply (D : DivisorData Λ) (x : D.ym.η) : ambientToExtensionField D x = algebraMap D.H.K D.Hp.K (D.ym.ρ x) := rfl

theorem le_normalization {k K : Type u} [CommRing k] [Field K] [Algebra k K] (A : Subalgebra k K) : A ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A :=
  fun x hx => Algebra.subset_adjoin (show IsIntegral A x from isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
