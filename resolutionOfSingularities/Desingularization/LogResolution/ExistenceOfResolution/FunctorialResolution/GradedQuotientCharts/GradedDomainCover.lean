import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.IdempotentDomainFactors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.IntegralityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousBasicOpens
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.GradedDomainCover
open AlgebraicGeometry CategoryTheory

universe u

section

set_option backward.isDefEq.respectTransparency.types false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.graded_domain_cover : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.GradedDomainCover.{u} := by
  intro Y _ hdom g hg W hW y hy
  have hWa : IsAffineOpen W.1 := W.2
  haveI : IsNoetherianRing Γ(Y, W.1) := IsLocallyNoetherian.component_noetherian W
  haveI : ∀ x : Y, _root_.IsReduced (Y.presheaf.stalk x) := fun x => by
    haveI := hdom x
    infer_instance
  haveI : IsReduced Y := isReduced_of_isReduced_stalk Y
  have hloc : ∀ P : Ideal Γ(Y, W.1), P.IsPrime →
      ∃ K : Ideal Γ(Y, W.1), K.IsPrime ∧ ∀ x, x ∈ K ↔ ∃ s ∉ P, s * x = 0 := by
    intro P hP
    let yP : PrimeSpectrum Γ(Y, W.1) := ⟨P, hP⟩
    have hmem : hWa.fromSpec yP ∈ W.1 := by
      have h0 : hWa.fromSpec yP ∈ Set.range hWa.fromSpec := ⟨yP, rfl⟩
      rwa [hWa.range_fromSpec] at h0
    letI := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨hWa.fromSpec yP, hmem⟩
    have hL := hWa.isLocalization_stalk' yP hmem
    haveI := hdom (hWa.fromSpec yP)
    refine ⟨RingHom.ker (algebraMap Γ(Y, W.1) (Y.presheaf.stalk (hWa.fromSpec yP))),
      RingHom.ker_isPrime _, fun x => ?_⟩
    rw [RingHom.mem_ker]
    refine (@IsLocalization.map_eq_zero_iff _ _ yP.asIdeal.primeCompl _ _ _ hL x).trans ?_
    constructor
    · rintro ⟨⟨s, hs⟩, hsx⟩
      exact ⟨s, hs, hsx⟩
    · rintro ⟨s, hs, hsx⟩
      exact ⟨⟨s, hs⟩, hsx⟩
  let P0 := hWa.primeIdealOf ⟨y, hy⟩
  obtain ⟨e, he, heP, q, hq, hker⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.exists_idempotent_domain_factor hloc P0.asIdeal
  have hye : y ∈ Y.basicOpen e := by
    have hPx : hWa.fromSpec P0 = y := hWa.fromSpec_primeIdealOf _
    rw [← hPx]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff hWa e P0).mpr heP
  refine ⟨e, ?_, hye, ?_⟩
  · let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (g.wt W) (hg.2.2.1 W hW).1 (hg.2.2.1 W hW).2
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.idempotent_mem_degree_zero (g.wt W) he
  · letI := (Y.presheaf.map (homOfLE (Y.basicOpen_le e)).op).hom.toAlgebra
    haveI := hWa.isLocalization_basicOpen e
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.isDomain_away_idempotent he hq hker _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.GradedDomainCover
