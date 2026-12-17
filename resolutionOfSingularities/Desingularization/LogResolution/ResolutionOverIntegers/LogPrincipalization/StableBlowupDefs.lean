import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

namespace StablePrincipalization

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

def dominatingPart (W O : PointSpace Λ K) : PointSpace Λ K := {R | R ∈ W ∧ ∃ R₀ ∈ O, Dominates R R₀}

def LiesOver (W V : PointSpace Λ K) : Prop := ∀ R ∈ W, ∃ R₀ ∈ V, Dominates R R₀

def principalIdeal (f : K) : IdealSheaf Λ K := fun R => spanIn R {f}
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [Algebra Λ (WittVector p O)]
variable {Vp : PerfectCompleteValuation p O} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

abbrev frameBoundaryIdeal : IdealSheaf Λ K := pullback F.X F.π

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [Algebra Λ (WittVector p O)]
variable (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (stab : PointSpace Λ K → IdealSheaf Λ K → Prop) (eqv : PointSpace Λ K → Prop)

def IsSncDomain (V : PointSpace Λ K) : Prop :=
  (∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) ∧ V.Nonempty ∧ (∀ R ∈ V, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) ∧ F.G.IsCoveredByHomogeneousCharts V ∧ eqv V

def IsStableAdmissibleIdeal (s : IdealSheaf Λ K) : Prop := F.IsAdmissibleIdeal F.X s ∧ stab F.X s

end

end StablePrincipalization
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
