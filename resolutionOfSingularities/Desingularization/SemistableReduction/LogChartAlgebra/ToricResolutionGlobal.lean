import Desingularization.SemistableReduction.LogChartAlgebra.PrincipalizationByProductIdeals
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u
variable (k : Type u) [Field k]

theorem toricResolution_of_starSubdivision (hL : LocalToricStructure k) (hP1 : StarSubdivisionRemovesMinimalNonSimplicial k) (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k)
    (hN : NormalizedBlowupChartDescription k) (hB : SubalgebraSpectrumProperties k) : ToricResolution k :=
  PrincipalMonomialIdeals.toricResolution_of_starSubdivisionSteps hL hP1 hP2 hC hN hB

theorem toricResolutionPrincipalizing_of_starSubdivision (hL : LocalToricStructure k) (hP1 : StarSubdivisionRemovesMinimalNonSimplicial k) (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k)
    (hN : NormalizedBlowupChartDescription k) (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) : ToricResolutionPrincipalizing k :=
  PrincipalMonomialIdeals.toricResolutionPrincipalizing_of_toricResolution (toricResolution_of_starSubdivision k hL hP1 hP2 hC hN hB) hL hC hN hB hI

theorem globalToricResolution_of_toricResolution (hT : ToricResolution k) (hM : NormalizedBlowupModelProperties k) (hVar : NormalVarietyProperties k) : Desingularization.SemistableReduction.BallPresentations.ToricResolution k := by
  intro K _ _ j F W V hW hVW hgood
  rcases V.eq_empty_or_nonempty with h | h
  · subst h
    refine ⟨∅, ⟨oneIdeal, PrincipalMonomialIdeals.isIdeal_oneIdeal ∅, fun R hR => by simp at hR, ?_⟩, fun R hR => by simp at hR,
      fun R hR => by simp at hR⟩
    ext R'
    simp [Desingularization.LogRegularModels.normalizedBlowup]
  · obtain ⟨hWv, -, hmod, -⟩ := hM.var hW
    have hV : Desingularization.LogRegularModels.IsNormalVariety V := hVar.openVar K V W hWv hVW h
    have hG : IsGoodModelOver F.X F.π V := ⟨F.var, F.idl, hV, fun R hR => hmod.1 R (hVW.1 hR), hgood⟩
    exact hT K F.X F.π V hG

theorem globalToricResolution_of_starSubdivision (hL : LocalToricStructure k) (hP1 : StarSubdivisionRemovesMinimalNonSimplicial k) (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k)
    (hN : NormalizedBlowupChartDescription k) (hB : SubalgebraSpectrumProperties k) (hM : NormalizedBlowupModelProperties k) (hVar : NormalVarietyProperties k) : Desingularization.SemistableReduction.BallPresentations.ToricResolution k :=
  globalToricResolution_of_toricResolution k (toricResolution_of_starSubdivision k hL hP1 hP2 hC hN hB) hM hVar

theorem toricResolution_local_principalizing_global (hL : LocalToricStructure k) (hP1 : StarSubdivisionRemovesMinimalNonSimplicial k) (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k)
    (hN : NormalizedBlowupChartDescription k) (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hM : NormalizedBlowupModelProperties k) (hVar : NormalVarietyProperties k) :
    ToricResolution k ∧ ToricResolutionPrincipalizing k ∧ Desingularization.SemistableReduction.BallPresentations.ToricResolution k :=
  ⟨toricResolution_of_starSubdivision k hL hP1 hP2 hC hN hB, toricResolutionPrincipalizing_of_starSubdivision k hL hP1 hP2 hC hN hB hI,
    globalToricResolution_of_starSubdivision k hL hP1 hP2 hC hN hB hM hVar⟩

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
