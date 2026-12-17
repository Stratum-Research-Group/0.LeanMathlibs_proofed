import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.GradedStrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart

universe u

def ExistsOrbitChartData (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K (j + 1) p t)
    (W V : PointSpace Λ K) (R : Subalgebra Λ K) (r : ℕ),
    F.IsBlowupModel W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → 1 ≤ r →
    (∀ R' ∈ V, ∃ (d : Fin j → ℤ) (u : K), u ∈ F.G.pc (Fin.snoc d (r : ℤ)) ∧ IsUnitIn R' u) →
    R ∈ V → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R → (1 : K) ∉ pullback F.X F.π R →
    ∀ T : Finset K, (∀ f ∈ T, f ∈ R ∧ ∃ l', f ∈ F.G.pc l') →
    ∃ (x : Subalgebra Λ K) (A : Subalgebra Λ K) (n : ℕ) (xs : Finset (Fin n)) (α : Fin n → ℕ) (tA : Fin n → A) (g : A)
      (Rb : Type u) (_ : CommRing Rb) (_ : CharP Rb p) (_ : IsNoetherianRing Rb) (tb : Fin n → Rb)
      (eb : Rb ⧸ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tb α} ≃+* A ⧸ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA α}) (wt : Fin n → Fin (j + 1) → ℤ)
      (gw : Fin (j + 1) → ℤ),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ spec A ⊆ V ∧ R ∈ spec A ∧ xs.Nonempty ∧ (∀ i ∈ xs, 1 ≤ α i) ∧ (∀ i ∉ xs, α i = 0) ∧
      (p : A) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA α * g ∧ IsSMulRegular A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA α) ∧
      (∀ R' ∈ spec A, pullback F.X F.π R' = spanIn R' {((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA α : A) : K)}) ∧
      IsPBasisOfRing p tb ∧ (∀ i, eb (Ideal.Quotient.mk _ (tb i)) = Ideal.Quotient.mk _ (tA i)) ∧
      F.G.IsHomogeneous A ∧ (∀ i, ((tA i : A) : K) ∈ F.G.pc (wt i)) ∧ ((g : A) : K) ∈ F.G.pc gw ∧ gw + ∑ i, α i • wt i = 0 ∧
      (∀ i ∈ xs, ((tA i : A) : K) ∈ nonUnitsIn R) ∧ (∀ f ∈ T, f ∈ A) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.IsClosedBoundaryPoint F.toEquivariantBoundaryVariety V x ∧ x ≤ R ∧ x ∈ spec A ∧
      ∃ (iν : Fin n) (Io : Finset (Fin n)),
        iν ∉ Io ∧ xs ⊆ Io ∧ (∀ i ∈ Io, ((tA i : A) : K) ∈ nonUnitsIn x) ∧
        ∃ ν : Aˣ, (ν : A) = tA iν ∧ 1 ≤ wt iν (Fin.last j) ∧
        (∀ i, i ∉ Io → i ≠ iν → wt i (Fin.last j) = 0) ∧
        (∀ (l : Fin (j + 1) → ℤ) (a : A), (a : K) ∈ F.G.pc l → ∃ (k : ℤ) (l₀ : Fin (j + 1) → ℤ) (c₀ : A),
          l₀ (Fin.last j) = 0 ∧ (c₀ : K) ∈ F.G.pc l₀ ∧
          a - c₀ * ((ν ^ k : Aˣ) : A) ∈ Ideal.span ((fun i => tA i) '' (Io : Set (Fin n)))) ∧
        ∀ (l : Fin (j + 1) → ℤ) (a : A), l (Fin.last j) = 0 → (a : K) ∈ F.G.pc l →
          a ∉ Ideal.span ((fun i => tA i) '' (Io : Set (Fin n))) →
          ∃ b : A, a * b - 1 ∈ Ideal.span ((fun i => tA i) '' (Io : Set (Fin n)))

theorem existsOrbitAdaptedChart_of_existsOrbitChartData {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p) (hCN : AdicCompletionNoetherian.{u}) (hD : ExistsOrbitChartData Λ)
    (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsOrbitAdaptedChart Λ p κ red s t φ := by
  intro hB K _ _ _ j F W V R r hW hV hInv hr hu hR hsnc h1 T hT
  obtain ⟨x, A, n, xs, α, tA, g, Rb, _, _, _, tb, eb, wt, gw, hchart, hsub, hRA, hxs, hpos, hzero, hpg, hreg, hpi,
    htb, heb, hInvA, hwt, hgw, hsum, hxsR, hTA, hx, hxR, hxA, hOrb⟩ :=
    hD p κ red e m s t φ hB K j F W V R r hW hV hInv hr hu hR hsnc h1 T hT
  haveI : IsNoetherianRing Λ := FrobeniusLiftBase.isNoetherianRing_of_frobeniusLiftBase hB
  haveI : Algebra.FiniteType Λ A := (Subalgebra.fg_iff_finiteType A).1 hchart.1
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing Λ A
  obtain ⟨S, _, C, E, hCxs, hCα, hι, hg⟩ :=
    exists_strictLogChart_with_cofactor_of_isSMulRegular p (hFL p) hCN xs hxs α hpos hzero tA g hpg hreg tb htb eb heb
  letI : GradedAlgebra (subalgebraPiece F.G A) := subalgebraGradedAlgebra F.G A hInvA
  have hwtC : ∀ i, tA i ∈ subalgebraPiece F.G A (wt i) := fun i => mem_subalgebraPiece_iff.2 (hwt i)
  have hπ : ∃ h : A, Ideal.span {∏ i, tA i ^ C.α i} = Ideal.span {h} ∧ ∃ w : Fin (j + 1) → ℤ, h ∈ subalgebraPiece F.G A w :=
    ⟨_, rfl, _, SetLike.prod_pow_mem_graded _ _ _ _ (fun i _ => hwtC i)⟩
  let H : HomogeneousChartDataWithCofactor E (Fin (j + 1) → ℤ) (subalgebraPiece F.G A) :=
    { tR := tA, wt := wt, htR := hwtC, hι := hι, hπ := hπ, gR := g, gw := gw, hgR := mem_subalgebraPiece_iff.2 hgw,
      hgw := (by rw [hCα]; exact hsum), hg := hg }
  let 𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) (homogeneousCofactorChart H) (j + 1) :=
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
  let c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) V :=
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
  have hσ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsGradedChartMap 𝒢 F.G c.A (c.C.definingEquation p) c.fch.ι := by
    refine ⟨fun l a ha => ?_, fun l s' hs M => ?_⟩
    · obtain ⟨s', hs', h⟩ := exists_homogeneousPiece_lift H.toHomogeneousChartData (mem_subalgebraPiece_iff.2 ha)
      exact ⟨s', hs', (homogeneousCofactorChartOfAffine_toQuotient H a s' h.symm).symm⟩
    · obtain ⟨a, ha, y, h⟩ := exists_homogeneous_sub_eq_monomial_pow_mul H.toHomogeneousChartData M hs
      refine ⟨a, mem_subalgebraPiece_iff.1 ha, y, ?_⟩
      have := congrArg (Ideal.Quotient.factor (le_of_eq (span_homogeneousCofactorChart_definingEquation H).symm)) h
      rw [map_sub] at this
      exact this
  have hxsC : (homogeneousCofactorChart H).xs = xs := hCxs
  let D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAt p F.toEquivariantBoundaryVariety V R :=
    { c := c
      mem := hRA
      inv := hInvA
      𝒢 := 𝒢
      hwt := fun i _ => hwt i
      hσ := hσ
      xsR := fun i hi => hxsR i (by rw [← hxsC]; exact hi) }
  refine ⟨x, D, hx, hxR, ⟨hxA, fun i => hwt i, ?_⟩, hTA⟩
  obtain ⟨iν, Io, h1, h2, h3, ν, h4, h5, h6, h7, h8⟩ := hOrb
  exact ⟨iν, Io, h1, by rw [show D.c.C.xs = xs from hCxs]; exact h2, h3, ν, h4, h5, h6, h7, h8⟩

end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
