import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ToricPrincipalization
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k]

theorem toricResolution_of_starSubdivision (hL : LocalToricProperties k) (hP1 : StarSubdivisionShrinksMinNonSimplicial k) (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k)
    (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k) : ToricResolution k :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups.toricResolution_of_starSubdivision hL hP1 hP2 hC hN hB

theorem toricResolutionPrincipalizing_of_starSubdivision (hL : LocalToricProperties k) (hP1 : StarSubdivisionShrinksMinNonSimplicial k) (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k)
    (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) : ToricResolutionPrincipalizing k :=
  SimplicialLogBlowups.toricResolutionPrincipalizing_of_toricResolution (toricResolution_of_starSubdivision k hL hP1 hP2 hC hN hB) hL hC hN hB hI

theorem globalToricResolution_of_toricResolution (hT : ToricResolution k) (hM : ModelProperties k) (hVar : VarietyProperties k) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.ToricResolution k := by
  intro K _ _ j F W V hW hVW hgood
  rcases V.eq_empty_or_nonempty with h | h
  · subst h
    refine ⟨∅, ⟨unitIdeal, SimplicialLogBlowups.isCoherentIdeal_unitIdeal ∅, fun R hR => by simp at hR, ?_⟩, fun R hR => by simp at hR,
      fun R hR => by simp at hR⟩
    ext R'
    simp [normalizedBlowup]
  · obtain ⟨hWv, -, hmod, -⟩ := hM.var hW
    have hV : IsNormalSeparatedVariety V := hVar.openVar K V W hWv hVW h
    have hG : IsGoodOver F.X F.π V := ⟨F.var, F.idl, hV, fun R hR => hmod.1 R (hVW.1 hR), hgood⟩
    exact hT K F.X F.π V hG

theorem globalToricResolution_of_starSubdivision (hL : LocalToricProperties k) (hP1 : StarSubdivisionShrinksMinNonSimplicial k) (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k)
    (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k) (hM : ModelProperties k) (hVar : VarietyProperties k) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.ToricResolution k :=
  globalToricResolution_of_toricResolution k (toricResolution_of_starSubdivision k hL hP1 hP2 hC hN hB) hM hVar

theorem toricResolution_and_principalizing_and_global (hL : LocalToricProperties k) (hP1 : StarSubdivisionShrinksMinNonSimplicial k) (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k)
    (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hM : ModelProperties k) (hVar : VarietyProperties k) :
    ToricResolution k ∧ ToricResolutionPrincipalizing k ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.ToricResolution k :=
  ⟨toricResolution_of_starSubdivision k hL hP1 hP2 hC hN hB, toricResolutionPrincipalizing_of_starSubdivision k hL hP1 hP2 hC hN hB hI,
    globalToricResolution_of_starSubdivision k hL hP1 hP2 hC hN hB hM hVar⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
