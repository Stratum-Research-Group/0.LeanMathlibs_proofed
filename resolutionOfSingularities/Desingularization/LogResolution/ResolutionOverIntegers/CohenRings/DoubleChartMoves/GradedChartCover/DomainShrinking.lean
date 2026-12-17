import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.HomogeneousAwayPrimality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedChartAwayOfDvdLogCoords
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RegularityOfLocalizations
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LexGrading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway

universe u

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.logLiftComp {p n₀ n : ℕ} {S₀ S S' : Type u} [CommRing S₀] [CommRing S] [CommRing S']
    {C₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₀ S₀} {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S'}
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C₀ C) (θ : S →+* S') (hxs : C'.xs = C.xs) (ht : ∀ i, C'.coord i = θ (C.coord i))
    (hα : ∀ i, C'.α i = C.α i) (hFF : C'.definingEquation p = θ (C.definingEquation p)) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C₀ C' where
  Φ := θ.comp L.Φ
  a := L.a
  a_zero := fun i l hl => L.a_zero i l (hxs ▸ hl)
  u := fun i => θ (L.u i)
  u_unit := fun i => (L.u_unit i).map θ
  hx := fun i hi => by simp only [RingHom.comp_apply, L.hx i hi, map_mul, map_prod, map_pow, ht]
  v := θ L.v
  v_unit := L.v_unit.map θ
  map_equation_eq_unit_mul := by rw [RingHom.comp_apply, L.map_equation_eq_unit_mul, map_mul, hFF]
  wπ := θ L.wπ
  wπ_unit := L.wπ_unit.map θ
  hπ := by rw [RingHom.comp_apply, L.hπ]; simp only [map_mul, map_prod, map_pow, ht, hα]

@[reducible] noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.subalgebraGradedRing {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)
    (A : Subalgebra k K) (hA : G.IsHomogeneous A) :
    GradedRing (fun l => (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.subalgebraPiece G A l).toAddSubgroup) :=
  let I := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.subalgebraGradedAlgebra G A hA
  { one_mem := I.one_mem, mul_mem := I.mul_mem, decompose' := I.decompose', left_inv := I.left_inv,
    right_inv := I.right_inv }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.existsDomainShrinking_of_kunzRegularity (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsDomainShrinking Λ p κ red s t φ := by
  classical
  intro hB K K' _ _ _ _ _ _ _ _ F₀ l X' V R _ h1 D
  have := hB.noeth
  have : IsNoetherianRing D.c.A := isNoetherianRing_of_fg D.c.chart.1
  have hprod : ∀ {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback X'.F.X X'.F.π) V} {q : Ideal c.A} (hq : q.IsPrime),
      (∀ i ∈ c.C.xs, c.xA i ∈ q) → (∏ i, c.xA i ^ c.C.α i) ∈ q := by
    intro c q hq h
    obtain ⟨i, hi⟩ := c.C.xs_ne
    exact Ideal.mem_of_dvd _ ((dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (c.C.α_pos i hi))).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) (h i hi)
  have hU : ∀ (A : Subalgebra Λ K') (q : Ideal A), q.IsPrime → R = localizationAt A q → ∀ a : A, IsUnitIn R (a : K') ↔ a ∉ q :=
    fun A q hq h a => by rw [h]; exact isUnitIn_localizationAt_iff hq a
  obtain ⟨q, hq, hRq⟩ := D.mem
  have hxq : ∀ i ∈ D.c.C.xs, D.c.xA i ∈ q := fun i hi => by
    exact not_not.1 fun hn => (D.xsR i hi).2 ((hU _ _ hq hRq _).2 hn)
  obtain ⟨Q, hQ, hcQ, hQq⟩ := exists_isPrime_comap_of_monomial_mem D.c.fch D.c.hx q (hprod hq hxq)
  letI := subalgebraGradedRing X'.F.G D.c.A D.inv
  obtain ⟨d, f, hf, hfq, hP⟩ := exists_homogeneous_away_span_isPrime (fun l => (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.subalgebraPiece X'.F.G D.c.A l).toAddSubgroup)
    D.c.C.xs D.c.xA D.𝒢.wt D.hwt q hxq (fun i hi => isPrime_map_span_of_isPrime_map_span_natCast_coord D.c.fch D.c.hx hi q Q hcQ hQq (hxq i hi)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals.isPrime_map_span_natCast_coord p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.localizationIsRegular_of_kunzRegularity hK) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.cotangentLinearIndependentOfCoordsMem_of_kunzRegularity hK) D.c.C Q i
        (hcQ (Ideal.subset_span (by simp))) ((hQq _ _ (D.c.hx i).symm).2 (hxq i hi))))
  have hfu : IsUnitIn R (f : K') := (hU _ _ hq hRq f).2 hfq
  have h0 : (f : K') ≠ 0 := hfu.2.1
  obtain ⟨S', _, C', E', θ, 𝒢', h, hxs, hα, ht, hFF, -, -, hE, hw, hθ, hσ', -⟩ :=
    exists_gradedChartAway_of_dvd_logCoords X'.F.G D.c D.𝒢 D.hσ f h0 hf ∅ (by simp) (by simpa using D.c.C.xs_ne)
  rw [Finset.sdiff_empty] at hxs
  have hx' : ∀ i, E'.ι (toAdjoinInv D.c.A f (D.c.xA i)) = Ideal.Quotient.mk _ (C'.coord i) := fun i => by
    rw [ht]; exact (hE _ _ (D.c.hx i).symm).symm
  let c' := adjoinInvZariskiChart D.c f h0 ∅ (by simp) C' E' hα hx'
  have hmem : R ∈ spec (adjoinInv D.c.A (f : K')) := by
    rw [(isNormalAffineChart_adjoinInv_and_spec_eq D.c.chart f.2 h0).2]; exact ⟨D.mem, hfu⟩
  letI alg1 : Algebra D.c.A (adjoinInv D.c.A f) := adjoinInvAlgebra D.c.A f
  haveI : IsLocalization.Away f (adjoinInv D.c.A f) := isLocalization_away_adjoinInv f.2 h0
  have hPi : ∀ i ∈ C'.xs, (Ideal.span {(p : S'), C'.coord i}).IsPrime := fun i hi =>
    isPrime_span_natCast_coord_of_isPrime_span E' hx' hi (hP (adjoinInv D.c.A f) i (hxs ▸ hi))
  obtain ⟨q', hq', hRq'⟩ := id hmem
  have hxq' : ∀ i ∈ C'.xs, toAdjoinInv D.c.A f (D.c.xA i) ∈ q' := fun i hi => by
    exact not_not.1 fun hn => (D.xsR i (hxs ▸ hi)).2 ((hU _ _ hq' hRq' (toAdjoinInv D.c.A f (D.c.xA i))).2 hn)
  obtain ⟨Q', hQ', hcQ', hQq'⟩ := exists_isPrime_comap_of_monomial_mem E' hx' q' (hprod (c := c') hq' hxq')
  have hP0 := span_natCast_isPrime (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.localizationIsRegular_of_kunzRegularity hK) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.cotangentLinearIndependentOfCoordsMem_of_kunzRegularity hK) C' Q' (hcQ' (Ideal.subset_span (by simp)))
    (fun i hi => (hQq' _ _ (hx' i).symm).2 (hxq' i hi)) hPi
  let B' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.BaseLogLift p D.cB.C l C' :=
    { L := logLiftComp D.B.L θ hxs ht (fun i => by simpa using hα i) hFF, v := fun a => θ (D.B.v a), av := D.B.av,
      uv := fun a => θ (D.B.uv a), uv_unit := fun a => (D.B.uv_unit a).map θ,
      hv := fun a => by rw [D.B.hv a]; simp only [map_mul, map_prod, map_pow, ht] }
  exact ⟨{
    c := c', cB := D.cB, B := B', mem := hmem
    hΦ := fun a sB hs => by
      obtain ⟨a', h1, h2⟩ := D.hΦ a sB hs
      exact ⟨toAdjoinInv D.c.A f a', h1, (hE a' _ h2.symm).symm⟩
    hv := fun a => by
      obtain ⟨a', h1, h2⟩ := D.hv a
      exact ⟨toAdjoinInv D.c.A f a', h1, (hE a' _ h2.symm).symm⟩
    dom := (Ideal.Quotient.isDomain_iff_prime _).2 hP0
    domx := fun i hi => (Ideal.Quotient.isDomain_iff_prime _).2 (hPi i hi)
    inv := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousPrimeLocalization.isHomogeneous_adjoinInv X'.F.G D.inv hf
    𝒢 := 𝒢'
    hwt := fun i hi => by rw [hw]; exact D.hwt i (hxs ▸ hi)
    hσ := hσ'
    hΦ0 := fun sB => hθ _ _ (D.hΦ0 sB)
    mono := fun a i hi => D.mono a i (hxs ▸ hi)
    xsR := fun i hi => D.xsR i (hxs ▸ hi) }⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking
