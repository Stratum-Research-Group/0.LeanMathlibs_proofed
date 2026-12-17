import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GeneratorsOfEvalCoords
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm
open Pointwise
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] [Algebra Λ (WittVector p O)]

theorem algebraMap_mem_idealPow_of_mem_pow {jj jj' : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (Fh : EquivariantBoundaryVariety Λ Kh jj')
    (hπ : ∀ R' ∈ Fh.X, pullback Fh.X Fh.π R' = pullToExtension F.X (pullback F.X F.π) R') {R : Subalgebra Λ K} (hRX : R ∈ F.X)
    {R'' : Subalgebra Λ Kh} (hR''X : R'' ∈ Fh.X) (hd : Dominates (comapBase R'') R) (Sπ : Set K)
    (hSπ : Sπ ⊆ pullback F.X F.π R) : ∀ (M : ℕ), ∀ c ∈ Sπ ^ M, algebraMap K Kh c ∈ idealPow (pullback Fh.X Fh.π) M R'' := by
  intro M
  induction M with
  | zero =>
    intro c hc
    rw [pow_zero, Set.mem_one] at hc
    rw [hc, map_one]
    show (1 : Kh) ∈ ((Submodule.span R'' (pullback Fh.X Fh.π R'')) ^ 0 : Submodule R'' Kh)
    rw [pow_zero]
    exact Submodule.one_le.mp le_rfl
  | succ M ih =>
    intro c hc
    rw [pow_succ] at hc
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hc
    rw [map_mul]
    show algebraMap K Kh a * algebraMap K Kh b ∈
      ((Submodule.span R'' (pullback Fh.X Fh.π R'')) ^ (M + 1) : Submodule R'' Kh)
    rw [pow_succ]
    refine Submodule.mul_mem_mul (ih a ha) (Submodule.subset_span ?_)
    rw [hπ R'' hR''X]
    exact Submodule.subset_span ⟨b, ⟨R, hRX, hd, hSπ hb⟩, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
