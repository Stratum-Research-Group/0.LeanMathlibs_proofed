import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GlobalStabilization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

def ExistsDominatingIdealOnSphere (F : EquivariantBoundaryVariety Λ K 0) : Prop :=
  ∀ s₀ I : IdealSheaf Λ K, F.IsAdmissibleIdeal F.X s₀ → F.IsAdmissibleIdeal F.X I → ∃ t₀ : IdealSheaf Λ K, F.IsAdmissibleIdeal F.X t₀ ∧
    ∀ w ∈ F.normSphere, IsDominatedByMonomials F s₀ unitIdeal w → IsDominatedByMonomials F t₀ I w ∧ IsDominatedByMonomials F t₀ s₀ w ∧ (IsDominatedByMonomials F s₀ I w → IsDominatedByMonomials F s₀ t₀ w)
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable (stab : PointSpace Λ K → IdealSheaf Λ K → Prop)

def StableOfEqOn : Prop := ∀ (V : PointSpace Λ K) (J J' : IdealSheaf Λ K), (∀ R ∈ V, J R = J' R) → stab V J → stab V J'
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
