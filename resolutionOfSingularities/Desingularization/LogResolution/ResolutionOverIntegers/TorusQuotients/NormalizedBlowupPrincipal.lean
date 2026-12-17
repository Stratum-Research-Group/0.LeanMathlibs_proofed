import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialPrincipalization
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialPrincipalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RegularLogBlowup

universe u

section

variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isMonomialIdealAt_pullback_of_liesOver (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVa : VarietyProperties k) (hI : IdealSheafProperties k) (hM : ModelProperties k) {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {I : IdealSheaf k K} {V : PointSpace k K} {m : IdealSheaf k K} (hl : IsRegularInvariantOpenOfModel F I V) (hm : IsInvariantMonomialIdeal F V m)
    {W : PointSpace k K} (hW : IsNormalVariety W) (hWV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W V) :
    ∀ R ∈ W, IsMonomialIdealAt (pullback F.X F.π) (pullback V m) R := by
  intro R hR
  obtain ⟨Rv, hRv, d⟩ := hWV R hR
  obtain ⟨Rx, hRx, dx⟩ := Domination.exists_mem_dominates_of_mem_normalizedBlowup (hl.2.1.1 hRv)
  exact isMonomialIdealAt_pullback_of_dominates hB hVa hI F.var (isNormalVariety_of_isRegularInvariantOpenOfModel hM hVa hl) hRv ⟨Rx, hRx, dx⟩
    (isLocalSubalgebra_of_mem hB hVa hW hR) d (hm.2.2 Rv hRv)

theorem dominatesSpace_normalizedBlowup_of_isPrincipalAt (hVa : VarietyProperties k) (hN2 : NormalizedBlowupCalculus k) {V W' : PointSpace k K} {c : IdealSheaf k K} (hV : IsNormalVariety V)
    (hc : IsCoherentIdeal V c) (hW' : IsNormalVariety W') (hWV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W' V) (h : ∀ R ∈ W', IsPrincipalAt (pullback V c) R) :
    DominatesSpace W' (normalizedBlowup V c) :=
  (hN2.over_iff hV hc (fun R hR => isChartPoint_of_mem hVa hW' hR) hWV).1 h

theorem isNormalVariety_and_liesOver_of_isRegularLogBlowup (hM : ModelProperties k) (hVa : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupCalculus k) {j : ℕ} {F : EquivariantBoundaryVariety k K j}
    {I : IdealSheaf k K} {V S : PointSpace k K} (hl : IsRegularInvariantOpenOfModel F I V) (hS : IsRegularLogBlowup F V S) :
    IsNormalVariety S ∧ F.G.IsCoveredByHomogeneousCharts S ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver S V := by
  obtain ⟨r, hr, rfl, -⟩ := hS
  obtain ⟨-, hinv, hv⟩ := isOpenSubspace_normalizedBlowup_of_isInvariantMonomialIdeal hM hVa hI hN hN2 hl hr
  exact ⟨hv, hinv, fun R hR => Domination.exists_mem_dominates_of_mem_normalizedBlowup hR⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialPrincipalization
