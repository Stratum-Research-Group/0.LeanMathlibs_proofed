import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K KY : Type u} [CommRing k] [Field K] [Algebra k K] [Field KY] [Algebra k KY]

def imageIdeal {F : EquivariantBoundaryVariety k K 0} {FY : EquivariantBoundaryVariety k KY 0} (e : ClosedEmbedding F FY) (J : IdealSheaf k KY) : IdealSheaf k K := fun R =>
  {g | ∃ RY ∈ FY.X, ∃ _ : RY ≤ e.η, (RY.comap e.η.val).map e.ρ = R ∧ ∃ x : e.η, (x : KY) ∈ J RY ∧ e.ρ x = g}
end

variable (Λ : Type u) [CommRing Λ]

def ImageIdealIsCoherent : Prop :=
  ∀ (K KY : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
    (F : EquivariantBoundaryVariety Λ K 0) (FY : EquivariantBoundaryVariety Λ KY 0) (e : ClosedEmbedding F FY) (J : IdealSheaf Λ KY),
    IsCoherentIdeal FY.X J → IsCosupportedIn FY.X J FY.π → IsCoherentIdeal F.X (imageIdeal e J)

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
