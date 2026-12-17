import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.RestrictUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DescendedNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] [Algebra Λ (WittVector p O)]

theorem exists_dominates_and_mem_preimageSpace (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) {X' : PointSpace Λ Kh} (hX' : IsNormalVariety X') {O' : PointSpace Λ K}
    {A : Subalgebra Λ K} (hAO : spec A ⊆ O') {R' : Subalgebra Λ Kh} (hR'X : R' ∈ X')
    (hup : mapToExtensionField (K' := Kh) A ≤ R') : ∃ R₁ ∈ spec A, Dominates (comapBase R') R₁ ∧ R' ∈ preimageSpace X' O' := by
  obtain ⟨A', hA', hR'A', -⟩ := hVar.pt hX' hR'X
  have hloc : IsLocalSubalgebra R' := (hB.pt ⟨A', hA', hR'A'⟩).1
  have hAd : A ≤ comapBase R' := fun a ha => hup (Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩)
  obtain ⟨R₁, ⟨hR₁, hd₁⟩, -⟩ := hB.centre (isLocalSubalgebra_comapBase hloc) hAd
  exact ⟨R₁, hR₁, hd₁, hR'X, R₁, hAO hR₁, hd₁⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
