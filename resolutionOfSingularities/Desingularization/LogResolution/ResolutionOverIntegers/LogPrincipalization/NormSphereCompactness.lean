import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SeenMonomiallyOperations
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IntegralClosureIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Set
open Classical
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem compactSpace_normSphere (hL : SeminormSpaceCompactTubesClosed k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) :
    @CompactSpace {w : LocalSeminorm k K // w ∈ F.normSphere} (TopologicalSpace.induced Subtype.val F.topology) := by
  letI := F.topology
  exact isCompact_iff_compactSpace.mp (hL K j F).1

theorem hausdorffSpace_normSphere (hL : SeminormSpaceCompactTubesClosed k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) :
    @T2Space {w : LocalSeminorm k K // w ∈ F.normSphere} (TopologicalSpace.induced Subtype.val F.topology) := by
  have hR1 : @R1Space (LocalSeminorm k K) F.topology := R1Space.iInf (fun _ => R1Space.induced _)
  letI := F.topology
  letI : TopologicalSpace {w : LocalSeminorm k K // w ∈ F.normSphere} := TopologicalSpace.induced Subtype.val F.topology
  have hR1' : R1Space {w : LocalSeminorm k K // w ∈ F.normSphere} := R1Space.induced _
  have hT0 : T0Space {w : LocalSeminorm k K // w ∈ F.normSphere} := by
    refine ⟨fun x y hxy => Subtype.ext ?_⟩
    exact (hL K j F).2.1 x.1 x.2 y.1 y.2 (hxy.map continuous_subtype_val)
  infer_instance

theorem continuous_log_idealNorm_div (hM : ModelProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) (D : ℕ) :
    @Continuous {w : LocalSeminorm k K // w ∈ F.normSphere} ℝ (TopologicalSpace.induced Subtype.val F.topology) _
      (fun w => Real.log (idealNorm F.X J w.1) / D) := by
  letI := F.topology
  letI : TopologicalSpace {w : LocalSeminorm k K // w ∈ F.normSphere} := TopologicalSpace.induced Subtype.val F.topology
  have hc : Continuous (fun w : {w : LocalSeminorm k K // w ∈ F.normSphere} => idealNorm F.X J w.1) :=
    (continuous_idealNorm F hJ.1 (isCosupportedIn_boundaryIdeal_of_pullback F hJ.2.2)).comp continuous_subtype_val
  exact (hc.log (fun w => (idealNorm_pos_of_isAdmissibleIdeal hM F hJ w.2).ne')).div_const _

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
