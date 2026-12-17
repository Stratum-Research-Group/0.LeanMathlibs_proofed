import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CenteredCoordsOnAwayIntersection
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] [Algebra Λ (WittVector p O)]

theorem exists_generators_mvPolynomialEvalCoords (hB : ChartAxioms Λ) {W : PointSpace Λ Kh} {J : IdealSheaf Λ Kh} (hJ : IsCoherentIdeal W J) (A : Subalgebra Λ K) {n : ℕ}
    (z : Fin n → Kh) {D : Kh} (hD : D ∈ adjoinCoords A z) (hD0 : D ≠ 0) (hch : IsNormalAffineChart (away (adjoinCoords A z) D))
    (hsub : spec (away (adjoinCoords A z) D) ⊆ W) :
    ∃ (S : Set Kh) (g : Kh → MvPolynomial (Fin n) A) (k : Kh → ℕ), S.Finite ∧ S.Nonempty ∧
      S ⊆ away (adjoinCoords A z) D ∧ (∀ R' ∈ spec (away (adjoinCoords A z) D), J R' = spanIn R' S) ∧
      ∀ s ∈ S, mvPolynomialEvalCoords A z (g s) = D ^ k s * s := by
  obtain ⟨S, hSfin, hSB, ⟨s0, hs0, -⟩, hJS⟩ := hJ _ hch hsub
  have hex : ∀ s : Kh, ∃ (k : ℕ) (m : MvPolynomial (Fin n) A),
      s ∈ away (adjoinCoords A z) D → mvPolynomialEvalCoords A z m = D ^ k * s := by
    intro s
    by_cases hs : s ∈ away (adjoinCoords A z) D
    · obtain ⟨k, hk⟩ := (hB.mem_away (A := adjoinCoords A z) hD hD0).mp hs
      obtain ⟨m, hm⟩ := exists_mvPolynomialEvalCoords_eq_of_mem A z hk
      exact ⟨k, m, fun _ => hm⟩
    · exact ⟨0, 0, fun h => absurd h hs⟩
  choose k g hg using hex
  exact ⟨S, g, k, hSfin, ⟨s0, hs0⟩, hSB, hJS, fun s hs => hg s (hSB hs)⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
