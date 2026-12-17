import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PrincipalIdealGluing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace AdmissibleIdealProducts
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_dominates_of_mem_normalizedBlowup {W : PointSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup W J) :
    ∃ R ∈ W, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R, hR, hd⟩

theorem isLocalSubalgebra_of_mem_normalizedBlowup (hB : ChartAxioms k) (hv : VarietyProperties k) (hN : NormalizedBlowupProperties k) {W : PointSpace k K} {J : IdealSheaf k K} (hW : IsNormalVariety W)
    (hJ : IsCoherentIdeal W J) {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup W J) : IsLocalSubalgebra R' := by
  obtain ⟨A, -, hRA, -⟩ := hv.pt (hN.var hW hJ).1 h
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.isLocalSubalgebra_of_mem_spec hB hRA

theorem normalizedBlowup_nonempty (hB : ChartAxioms k) (hv : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupCalculus k) {W : PointSpace k K} {J : IdealSheaf k K}
    (hW : IsNormalVariety W) (hJ : IsCoherentIdeal W J) (hne : W.Nonempty) : (normalizedBlowup W J).Nonempty := by
  obtain ⟨R, hR⟩ := hne
  obtain ⟨R', hR', -⟩ := hN2.surj hW (hN.var hW hJ).2.1 (fun R' h => isLocalSubalgebra_of_mem_normalizedBlowup hB hv hN hW hJ h) hR
  exact ⟨R', hR'⟩

end AdmissibleIdealProducts
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
