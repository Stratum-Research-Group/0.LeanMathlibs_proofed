import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.BlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.EquivariantBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem existsBoundaryContainsParametersVariety : ExistsBoundaryContainsParametersVariety Λ p κ red s t φ := by
  intro _hB KY _ _ _ FY nn hFp hO
  obtain ⟨hI, hp, hsub, N, y, b, -, hOp, -, hnn⟩ := hO
  refine ⟨{ toEquivariantBoundaryVariety := ⟨FY.X, FY.G, nn, FY.var, FY.inv, hI, NormalizationAtCenters.isHomogeneousIdeal_zero FY.G hI, ?_, FY.p, FY.p_prime,
      FY.p_nonunit, ?_, ?_⟩, pe := hFp, boundaryContainsParameters := ?_ }, rfl, rfl⟩
  · intro R hR h1
    obtain ⟨A, hA, hRA, hAX⟩ := LiftedSeminorms.exists_isNormalAffineChart_of_mem FY.var hR
    obtain ⟨S, -, hSA, -, e⟩ := FY.idl A hA hAX
    have hπR : FY.π R ⊆ R := by
      rw [e R hRA]
      exact Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.SpanContainment.spanIn_subset (hSA.trans (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.SpanContainment.le_of_mem_spec hRA))
    obtain ⟨T, -, -, -, e'⟩ := hI A hA hAX
    have hRn : (R : Set KY) ⊆ nn R := by
      rw [e' R hRA] at h1 ⊢
      exact Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.SpanContainment.subset_spanIn_of_one_mem h1
    have heq : nn R = FY.π R := (hsub R hR).antisymm (hπR.trans hRn)
    have hg := FY.reg R hR (hsub R hR h1)
    show Nonempty (LogCoordinates R (nn R))
    rw [heq]
    exact hg
  · intro R hR
    rw [hFp]
    exact hp R hR
  · intro R hR
    obtain ⟨A, hA, hRA, hAX⟩ := LiftedSeminorms.exists_isNormalAffineChart_of_mem FY.var hR
    obtain ⟨S, -, hSA, -, e⟩ := hI A hA hAX
    refine ⟨A, hA, ?_, hRA, hAX, S, hSA, fun f _ => NormalizationAtCenters.mem_piece_zero FY.G f, e⟩
    intro x hx
    exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.mpr ⟨NormalizationAtCenters.mem_piece_zero FY.G x, hx⟩)
  · intro R hR i
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (hOp.1 hR)
    show algebraMap Λ KY (t i) ∈ nn R
    rw [hnn a R hR ha]
    exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
