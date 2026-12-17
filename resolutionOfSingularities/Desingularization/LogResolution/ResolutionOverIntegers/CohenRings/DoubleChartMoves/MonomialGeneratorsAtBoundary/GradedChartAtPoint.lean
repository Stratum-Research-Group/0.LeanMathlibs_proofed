import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OrbitAdaptedCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.DefiningEquationQuotientDomain
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitAdaptedCoordinates

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousPrimeLocalization
theorem exists_gradedChartAtPoint_of_gradedLogLiftAtPoint {Λ K K' : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
    [Algebra K K'] [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {m : ℕ} {t : Fin m → Λ} (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{u} p)
    (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') (R : Subalgebra Λ K')
    (D : GradedLogLiftAtPoint p F₀ X' V R) (P : ∀ (n : ℕ) (A : Subalgebra Λ K'), (Fin n → A) → Finset (Fin n) → (Fin n → Fin l → ℤ) → Prop) (hS : IsStableUnderHomogeneousAway X'.F.G R P) (hP₀ : P D.c.n D.c.A D.c.xA D.c.C.xs D.𝒢.wt) :
    ∃ E : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAtPoint p F₀ X' V R, P E.c.n E.c.A E.c.xA E.c.C.xs E.𝒢.wt := by
  classical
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
  refine ⟨{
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
    xsR := fun i hi => D.xsR i (hxs ▸ hi) }, ?_⟩
  show P D.c.n (adjoinInv D.c.A (f : K')) (fun i => toAdjoinInv D.c.A f (D.c.xA i)) C'.xs 𝒢'.wt
  rw [hxs, hw]; exact hS _ _ _ _ _ f d D.c.chart D.inv hf hfu hP₀

end

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {m : ℕ} {t : Fin m → Λ} {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {l : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}

theorem exists_gradedChartAtPoint_var_mem_homogeneous_single [IsNoetherianRing Λ] (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAtPoint p F₀ X' V R)
    (P : ∀ (n : ℕ) (A : Subalgebra Λ K'), (Fin n → A) → Finset (Fin n) → (Fin n → Fin l → ℤ) → Prop) (hP : P D.c.n D.c.A D.c.xA D.c.C.xs D.𝒢.wt) :
    ∃ D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAtPoint p F₀ X' V R, (∀ a, D'.B.v a ∈ D'.𝒢.𝒜 (Pi.single a 1)) ∧
      P D'.c.n D'.c.A D'.c.xA D'.c.C.xs D'.𝒢.wt := by
  classical
  have := isDomain_chartRing_quotient_span_definingEquation D
  have : Nontrivial D.c.S := (Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p})).domain_nontrivial
  have hinj := ZeroSectionFraction.toQuotient_injective D.c
  haveI : SetLike.GradedMonoid D.𝒢.𝒜 := gradedMonoid_homogeneous ⟨D.𝒢.𝒜, D.𝒢.graded, D.𝒢.closed⟩
  have key : ∀ a, ∃ u' : D.c.S, IsUnit u' ∧ (∏ i, D.c.C.coord i ^ D.B.av a i) * u' ∈ D.𝒢.𝒜 (Pi.single a 1) ∧
      Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) ((∏ i, D.c.C.coord i ^ D.B.av a i) * u') = Ideal.Quotient.mk _ (D.B.v a) := fun a => by
    obtain ⟨a', ha1, ha2⟩ := D.hv a
    set Xa : D.c.A := ∏ i, D.c.xA i ^ D.B.av a i with hXa
    have hι : D.c.fch.ι Xa = Ideal.Quotient.mk _ (∏ i, D.c.C.coord i ^ D.B.av a i) := by simp [hXa, D.c.hx]
    have hne : a' ≠ 0 := fun h => X'.indep.ne_zero a (by rw [← ha1, h]; rfl)
    set M := ∑ i, D.B.av a i
    have hdvd : Xa ∣ (∏ i, D.c.xA i ^ D.c.C.α i) ^ M := by
      rw [← Finset.prod_pow]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
      rw [← pow_mul]
      refine pow_dvd_pow _ ?_
      by_cases hi : i ∈ D.c.C.xs
      · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (Nat.le_mul_of_pos_left _ (D.c.C.α_pos i hi))
      · rw [D.mono a i hi]; exact Nat.zero_le _
    obtain ⟨r, y, hy⟩ := (D.c.fch.modπ M).1 (D.B.uv a)
    have h1 := (D.c.fch.modπ M).2 (a' - Xa * r) ⟨(∏ i, D.c.C.coord i ^ D.B.av a i) * y, by
      rw [map_sub, map_mul, ha2, hι, D.B.hv, map_mul, ← mul_sub, hy, ← map_mul]; congr 1; ring⟩
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
    obtain ⟨w, hw⟩ := hdvd.trans h1
    have ha' : a' = Xa * (r + w) := by linear_combination hw
    have hX0 : Xa ≠ 0 := fun h => hne (by rw [ha', h, zero_mul])
    have hwt : ∀ s : Finset (Fin D.c.n), ((∏ i ∈ s, D.c.xA i ^ D.B.av a i : D.c.A) : K') ∈
        X'.F.G.pc (∑ i ∈ s, D.B.av a i • D.𝒢.wt i) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using X'.F.G.one
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, Subalgebra.coe_mul]
        refine X'.F.G.mul _ _ _ _ ?_ ih
        by_cases h : i ∈ D.c.C.xs
        · induction D.B.av a i with
          | zero => simpa using X'.F.G.one
          | succ k ih => rw [pow_succ, succ_nsmul, Subalgebra.coe_mul]; exact X'.F.G.mul _ _ _ _ ih (D.hwt i h)
        · rw [D.mono a i h]; simpa using X'.F.G.one
    have hw0 : ((r + w : D.c.A) : K') ∈ X'.F.G.pc (Pi.single a 1 + -∑ i, D.B.av a i • D.𝒢.wt i) := by
      have := X'.F.G.mul _ _ _ _ (X'.degv a) (X'.F.G.inv _ _ (hwt Finset.univ))
      rwa [← ha1, ha', Subalgebra.coe_mul, mul_right_comm, ← hXa,
        mul_inv_cancel₀ (fun h => hX0 (Subtype.ext h)), one_mul] at this
    obtain ⟨u', hu1, hu2⟩ := D.hσ.1 _ _ hw0
    have h2 : Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) u' = Ideal.Quotient.mk _ (D.B.uv a) := by
      refine mul_left_cancel₀ (fun h => hX0 (hinj (h.trans (map_zero _).symm))) ?_
      rw [hu2, ← map_mul, ← ha', ha2, hι, ← map_mul, D.B.hv]
    refine ⟨u', ?_, ?_, by rw [map_mul, h2, ← map_mul, D.B.hv]⟩
    · have hc := D.c.C.complete
      have hF : D.c.C.definingEquation p ∈ Ideal.span {(p : D.c.S), ∏ i, D.c.C.τ (MvPolynomial.X i) ^ D.c.C.α i} :=
        sub_mem (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      have hj : u' - D.B.uv a ∈ Ideal.jacobson ⊥ := IsAdicComplete.le_jacobson_bot _
        ((Ideal.span_singleton_le_iff_mem _).2 hF (Ideal.Quotient.eq.1 h2))
      obtain ⟨v, hv⟩ := (D.B.uv_unit a).exists_right_inv
      have := Ideal.mem_jacobson_bot.1 hj v
      rw [sub_mul, hv, sub_add_cancel] at this
      exact isUnit_of_mul_isUnit_left this
    · have h3 : (∏ i, D.c.C.coord i ^ D.B.av a i) ∈ D.𝒢.𝒜 (∑ i, D.B.av a i • D.𝒢.wt i) :=
        SetLike.prod_mem_graded _ _ _ fun i _ => SetLike.pow_mem_graded _ (D.𝒢.ht i)
      have := SetLike.mul_mem_graded h3 hu1
      rwa [add_comm, neg_add_cancel_right] at this
  choose u' h1 h2 h3 using key
  refine ⟨{ D with
    B := { D.B with v := fun a => (∏ i, D.c.C.coord i ^ D.B.av a i) * u' a, uv := u', uv_unit := h1, hv := fun _ => rfl }
    hv := fun a => ?_ }, h2, hP⟩
  obtain ⟨a', ha1, ha2⟩ := D.hv a
  exact ⟨a', ha1, ha2.trans (h3 a).symm⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitAdaptedCoordinates
