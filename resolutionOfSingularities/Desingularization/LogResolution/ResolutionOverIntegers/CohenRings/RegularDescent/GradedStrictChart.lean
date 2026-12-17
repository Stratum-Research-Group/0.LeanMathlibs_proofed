import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.StrictLogChartWithCofactor
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart

universe u

theorem existsGradedStrictChartWithDimension_of_existsHomogeneousChartData {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p) (hCN : AdicCompletionNoetherian.{u}) (hD : ExistsHomogeneousChartData Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsGradedStrictChartWithDimension Λ := by
  intro p _ κ _ _ red e m s t φ hB K _ _ _ j F W U R hW hU hInv hR hsnc h1
  obtain ⟨A, n, xs, α, tA, g, Rb, _, _, _, tb, eb, wt, gw, hchart, hsub, hRA, hxs, hpos, hzero, hpg, hreg, hpi, hδ,
    htb, heb, hInvA, hwt, hgw, hsum⟩ := hD p κ red e m s t φ hB K j F W U R hW hU hInv hR hsnc h1
  haveI : IsNoetherianRing Λ := FrobeniusLiftBase.isNoetherianRing_of_frobeniusLiftBase hB
  haveI : Algebra.FiniteType Λ A := (Subalgebra.fg_iff_finiteType A).1 hchart.1
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing Λ A
  obtain ⟨S, _, C, E, hCxs, hCα, hι, hg⟩ :=
    exists_strictLogChart_with_cofactor_of_isSMulRegular p (hFL p) hCN xs hxs α hpos hzero tA g hpg hreg tb htb eb heb
  letI : GradedAlgebra (subalgebraPiece F.G A) := subalgebraGradedAlgebra F.G A hInvA
  have hwtC : ∀ i, tA i ∈ subalgebraPiece F.G A (wt i) := fun i => mem_subalgebraPiece_iff.2 (hwt i)
  have hπ : ∃ h : A, Ideal.span {∏ i, tA i ^ C.α i} = Ideal.span {h} ∧ ∃ w : Fin j → ℤ, h ∈ subalgebraPiece F.G A w :=
    ⟨_, rfl, _, SetLike.prod_pow_mem_graded _ _ _ _ (fun i _ => hwtC i)⟩
  let H : HomogeneousChartDataWithCofactor E (Fin j → ℤ) (subalgebraPiece F.G A) :=
    { tR := tA, wt := wt, htR := hwtC, hι := hι, hπ := hπ, gR := g, gw := gw, hgR := mem_subalgebraPiece_iff.2 hgw,
      hgw := (by rw [hCα]; exact hsum), hg := hg }
  let 𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) (homogeneousCofactorChart H) j :=
    { 𝒜 := homogeneousPiece H.toHomogeneousChartData
      graded := fun M => gradedRingQuotientPowMap H.toHomogeneousChartData M
      closed := mem_homogeneousPiece_of_forall_sub_mem_pow H.toHomogeneousChartData
      wt := wt
      ht := coord_mem_homogeneousPiece H.toHomogeneousChartData
      equation_mem_zero := homogeneousCofactorChart_definingEquation_mem H }
  have hpiC : ∀ R' ∈ spec A, pullback F.X F.π R' = spanIn R' {((∏ i, tA i ^ (homogeneousCofactorChart H).α i : A) : K)} := by
    intro R' hR'
    rw [hpi R' hR']
    show spanIn R' {((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA α : A) : K)} = spanIn R' {((∏ i, tA i ^ C.α i : A) : K)}
    rw [hCα]; rfl
  let c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) U :=
    { n := n
      S := S
      C := homogeneousCofactorChart H
      A := A
      chart := hchart
      sub := hsub
      xA := tA
      fch := homogeneousCofactorChartOfAffine H
      hx := fun i => homogeneousCofactorChartOfAffine_toQuotient H _ _ (hι i)
      pi := hpiC }
  refine ⟨c, hRA, hInvA, hδ, 𝒢, ?_, ?_, ?_⟩
  · intro i _
    exact hwt i
  · intro l a ha
    obtain ⟨s, hs, h⟩ := exists_homogeneousPiece_lift H.toHomogeneousChartData (mem_subalgebraPiece_iff.2 ha)
    exact ⟨s, hs, (homogeneousCofactorChartOfAffine_toQuotient H a s h.symm).symm⟩
  · intro l s hs M
    obtain ⟨a, ha, y, h⟩ := exists_homogeneous_sub_eq_monomial_pow_mul H.toHomogeneousChartData M hs
    refine ⟨a, mem_subalgebraPiece_iff.1 ha, y, ?_⟩
    have := congrArg (Ideal.Quotient.factor (le_of_eq (span_homogeneousCofactorChart_definingEquation H).symm)) h
    rw [map_sub] at this
    exact this

theorem existsGradedStrictChartOfNatCastNeZero_of_existsHomogeneousChartData {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p) (hCN : AdicCompletionNoetherian.{u}) (hD : ExistsHomogeneousChartData Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsGradedStrictChartOfNatCastNeZero Λ := by
  intro p _ κ _ _ red e m s t φ hB K _ _ _ j F W U R _ hW hU hInv hR hsnc h1
  exact existsGradedStrictChartWithDimension_of_existsHomogeneousChartData hFL hCN hD p κ red e m s t φ hB K j F W U R hW hU hInv hR hsnc h1

end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
