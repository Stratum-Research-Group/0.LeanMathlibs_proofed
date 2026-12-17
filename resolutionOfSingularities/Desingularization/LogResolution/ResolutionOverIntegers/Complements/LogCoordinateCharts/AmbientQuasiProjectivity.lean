import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectivityStability
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

variable (Λ : Type u) [CommRing Λ]

def NormSphereTopologyInduced : Prop :=
  ∀ (K KY : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
    (F : EquivariantBoundaryVariety Λ K 0) (FY : EquivariantBoundaryVariety Λ KY 0) (e : ClosedEmbedding F FY) (UY : Set (LocalSeminorm Λ KY)), @IsOpen _ FY.topology UY →
    ∀ w ∈ F.normSphere, ∀ wY ∈ FY.normSphere, e.PointOver wY w → wY ∈ UY →
      ∃ U : Set (LocalSeminorm Λ K), @IsOpen _ F.topology U ∧ w ∈ U ∧ ∀ w₀ ∈ U ∩ F.normSphere, ∃ wY₀ ∈ UY ∩ FY.normSphere, e.PointOver wY₀ w₀

def NormClosureOpenInBoundaryBlowupModel : Prop :=
  ∀ (K KY K0 : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
    [Field K0] [Algebra Λ K0] [FaithfulSMul Λ K0]
    (F : EquivariantBoundaryVariety Λ K 0) (FY : EquivariantBoundaryVariety Λ KY 0) (e : ClosedEmbedding F FY) (σ : SncModelStructure FY) (F0 : EquivariantBoundaryVariety Λ K0 0) (base : K ≃ₐ[Λ] K0),
    (∀ R : Subalgebra Λ K0, R ∈ F0.X ↔ R.comap base.toAlgHom ∈ normalizedBlowup F.X F.π) →
    (∀ R ∈ F0.X, F0.π R = (fun f => base f) '' pullback F.X F.π (R.comap base.toAlgHom)) →
    e.η ∈ σ.V →
    ∃ W, F0.IsBlowupModel W ∧ IsOpenSubspace (normalizedClosure σ.V e.η (base.toAlgHom.comp e.ρ)) W

def AmbientHasQuasiProjectiveSections : Prop :=
  ∀ (KY : Type u) [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] (FY : EquivariantBoundaryVariety Λ KY 0) (N : ℕ) (s : Fin (N + 1) → KY),
    IsOpenInProjectiveSpaceWith FY N s → Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections FY)

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
