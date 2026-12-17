import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CenteredCoordsOfUnitCoefficient
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm
open Pointwise
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] [Algebra Λ (WittVector p O)]

theorem not_isUnitIn_of_mem_boundaryIdeal (hVar : VarietyProperties Λ) (hId : IdealSheafProperties Λ) {jj : ℕ} (F : EquivariantBoundaryVariety Λ K jj) {R : Subalgebra Λ K} (hRX : R ∈ F.X)
    (hRz : (1 : K) ∉ pullback F.X F.π R) {x : K} (hx : x ∈ F.π R) : ¬ IsUnitIn R x := by
  have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hVar.pt F.var hR⟩
  intro hu
  apply hRz
  rw [hId.pull_self F.var F.idl hRX, ← (hId.at_pt hXX F.idl hRX).2.1]
  have h1 : (1 : K) = (⟨x⁻¹, hu.2.2⟩ : R) • x := by
    rw [Subalgebra.smul_def]
    exact (inv_mul_cancel₀ hu.2.1).symm
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
