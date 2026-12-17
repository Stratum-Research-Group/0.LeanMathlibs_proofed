import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

variable (Λ : Type u) [CommRing Λ]

def NormalizedStrictTransformIsOpen : Prop :=
  ∀ (K KY : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
    (F : EquivariantBoundaryVariety Λ K 0) (FY : EquivariantBoundaryVariety Λ KY 0) (e : ClosedEmbedding F FY) (J : IdealSheaf Λ KY) (V : PointSpace Λ KY),
    FY.IsAdmissibleIdeal FY.X J → IsOpenSubspace V (normalizedBlowup FY.X J) → e.η ∈ V →
    ∃ JX : IdealSheaf Λ K, F.IsAdmissibleIdeal F.X JX ∧ IsOpenSubspace (normalizedClosure V e.η e.ρ) (normalizedBlowup F.X JX) ∧
      ∀ S ∈ normalizedClosure V e.η e.ρ, ∃ R ∈ V, R ≤ e.η ∧ (R.comap e.η.val).map e.ρ ≤ S ∧
        pullback F.X F.π S = spanIn S (e.ρ '' {x : e.η | (x : KY) ∈ pullback FY.X FY.π R})

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
