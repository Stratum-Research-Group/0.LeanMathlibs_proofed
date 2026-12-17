import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FaithfulChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogChartFromLocalTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.BoundaryZariskiChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.ZariskiChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart IsLocalRing

universe u

theorem exists_isNormalAffineChart_of_dominates {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] (hRing : LogChartExistsAtPrime Λ) :
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K j)
    (W U : PointSpace Λ K) (R : Subalgebra Λ K), F.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t →
    (∃ R0 ∈ F.X, Dominates R R0) → IsOpenSubspace U W → R ∈ U → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R → (1 : K) ∉ pullback F.X F.π R →
    ∃ (A : Subalgebra Λ K) (n : ℕ) (xs : Finset (Fin n)) (α : Fin n → ℕ) (tA : Fin n → A) (g : A)
      (Rb : Type u) (_ : CommRing Rb) (_ : CharP Rb p) (_ : IsNoetherianRing Rb) (tb : Fin n → Rb)
      (eb : Rb ⧸ Ideal.span {monomial tb α} ≃+* A ⧸ Ideal.span {monomial tA α}),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ spec A ⊆ U ∧ R ∈ spec A ∧ xs.Nonempty ∧ (∀ i ∈ xs, 1 ≤ α i) ∧ (∀ i ∉ xs, α i = 0) ∧
      (p : A) = monomial tA α * g ∧ IsSMulRegular A (monomial tA α) ∧
      (∀ R' ∈ spec A, pullback F.X F.π R' = spanIn R' {((monomial tA α : A) : K)}) ∧
      (∀ R' ∈ spec A, (1 : K) ∉ pullback F.X F.π R' → DimAddPDegreeEq p R' n) ∧
      IsPBasisOfRing p tb ∧ ∀ i, eb (Ideal.Quotient.mk _ (tb i)) = Ideal.Quotient.mk _ (tA i) := by
  intro p _ κ _ _ red e m s t φ hB K _ _ _ j F W U R hFp0 hsc hdom0 hU hRU hs h1
  classical
  haveI : IsNoetherianRing Λ := FrobeniusLiftBase.isNoetherianRing_of_frobeniusLiftBase hB
  have hFp : F.p = p := hFp0
  obtain ⟨normalChart, hA0, hRA0, hA0U⟩ := hU.2 R hRU
  have hRpt : IsChartPoint R := ⟨normalChart, hA0, hRA0⟩
  have hloc : IsLocalSubalgebra R := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint hRpt).1
  haveI : IsLocalRing R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_iff.1 hloc
  obtain ⟨R0, hR0, hdom⟩ := hdom0
  have hpR : (p : K) ∈ pullback F.X F.π R :=
    Submodule.subset_span ⟨R0, hR0, hdom, by have h' := F.pπ R0 hR0; rwa [hFp] at h'⟩
  have htR : ∀ i, algebraMap Λ K (t i) ∈ pullback F.X F.π R := fun i =>
    Submodule.subset_span ⟨R0, hR0, hdom, hsc R0 hR0 i⟩
  obtain ⟨r, x, α, g1, hα, hnon, hdim, hpi, hpg⟩ :=
    exists_monomial_generator_of_isStrictNormalCrossingsPrincipal hRpt hs h1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.pullback_apply_subset F.var F.idl R) p hpR
  obtain ⟨m0, hm0def⟩ : ∃ m0 : K, ((∏ i, x i ^ α i : R) : K) = m0 := ⟨_, rfl⟩
  have hm0R : m0 ∈ R := hm0def ▸ (∏ i, x i ^ α i : R).2
  rw [hm0def] at hpi
  obtain ⟨hc, hcA0, hcU, hcoh⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SncPrincipalDomination.exists_isUnitIn_pullback_eq_spanIn_away F hA0 hRA0 ⟨R0, hR0, hdom⟩ hm0R hpi
  have hc0 : hc ≠ 0 := hcU.2.1
  have hRA1 : R ∈ spec (away normalChart hc) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn hcA0 hc0 hRA0 hcU
  have hTf : (Set.range (fun i => (x i : K)) ∪ {(g1 : K)}).Finite :=
    (Set.finite_range _).union (Set.finite_singleton _)
  have hTR : Set.range (fun i => (x i : K)) ∪ {(g1 : K)} ⊆ R := by
    rintro _ (⟨i, rfl⟩ | h)
    · exact (x i).2
    · rw [Set.mem_singleton_iff.1 h]; exact g1.2
  obtain ⟨ht, htA1, htU, hTA⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_isUnitIn_subset_away hRA1 hTf hTR
  have ht0 : ht ≠ 0 := htU.2.1
  have hRA : R ∈ spec (away (away normalChart hc) ht) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn htA1 ht0 hRA1 htU
  have hA1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (away normalChart hc) := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away hA0 hcA0 hc0).1
  have hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (away (away normalChart hc) ht) := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away hA1 htA1 ht0).1
  have hspA : ∀ R' ∈ spec (away (away normalChart hc) ht), R' ∈ spec (away normalChart hc) := fun R' hR' =>
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away htA1 ht0 hR').1
  generalize away (away normalChart hc) ht = A at hRA hA hspA hTA
  obtain ⟨-, -, -, hAft⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isNoetherianRing_and_isIntegrallyClosed_of_isNormalAffineChart hA
  have hAR : A ≤ R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRA
  obtain ⟨q, hq, hqU, -, hqloc⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.exists_isPrime_eq_localizationAt_of_mem_spec hAR hRA
  letI : Algebra A R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  haveI := hq
  haveI := hqloc
  let xA : Fin r → A := fun i => ⟨x i, hTA (Or.inl ⟨i, rfl⟩)⟩
  let g1A : A := ⟨g1, hTA (Or.inr rfl)⟩
  have hxR : (fun i => algebraMap A R (xA i)) = x := funext fun i => Subtype.ext rfl
  have hmR : algebraMap A R (monomial xA α) = ∏ i, x i ^ α i := by
    rw [map_monomial, hxR]; rfl
  have hpA : (p : A) = monomial xA α * g1A := by
    apply Subalgebra.inclusion_injective hAR
    have h2 : Subalgebra.inclusion hAR (monomial xA α) = ∏ i, x i ^ α i := hmR
    rw [map_mul, h2, map_natCast, hpg]
    rfl
  have htq : ∀ i, algebraMap A R (algebraMap Λ A (t i)) ∈ Ideal.span {algebraMap A R (monomial xA α)} := by
    intro i
    rw [hmR, Ideal.mem_span_singleton']
    have h2 := htR i
    rw [hpi] at h2
    obtain ⟨c, hc', hce⟩ := mem_spanIn_singleton.1 h2
    refine ⟨⟨c, hc'⟩, Subtype.ext ?_⟩
    show c * ((∏ i, x i ^ α i : R) : K) = algebraMap Λ K (t i)
    rw [hm0def]; exact hce.symm
  have hnonA : (Ideal.span (Set.range fun i => algebraMap A R (xA i)) : Set R) = nonunits R := by
    rw [hxR]; exact hnon
  obtain ⟨h, hhq, hBall⟩ := hRing p κ red e m s t φ hB A q R r xA α g1A hα hpA htq hnonA hdim
  have hhU : IsUnitIn R (h : K) := by
    by_contra hn; exact hhq ((hqU h).2 hn)
  have h0 : (h : K) ≠ 0 := hhU.2.1
  have hRA' : R ∈ spec (away A (h : K)) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn h.2 h0 hRA hhU
  have hA' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (away A (h : K)) := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away hA h.2 h0).1
  letI : Algebra A (away A (h : K)) := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A (h : K))).toRingHom.toAlgebra
  haveI : IsLocalization.Away h (away A (h : K)) := isLocalization_away h.2 h0
  obtain ⟨n, α', tA, g, Rb, i1, i2, i3, tb, eb, hxm, hpg', hreg, htb, heb, hδ⟩ := hBall (away A (h : K))
  have hsp : ∀ R' ∈ spec (away A (h : K)), R' ∈ spec (away normalChart hc) := fun R' hR' =>
    hspA R' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away h.2 h0 hR').1
  have hsubU : spec (away A (h : K)) ⊆ U := fun R' hR' => hA0U (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away hcA0 hc0 (hsp R' hR')).1
  have e1 : ∀ a : A, ((algebraMap A (away A (h : K)) a : away A (h : K)) : K) = (a : K) := fun a =>
    coe_algebraMap_inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A (h : K)) a
  have e2 : ∀ a : A, ((algebraMap A R a : R) : K) = (a : K) := fun a => coe_algebraMap_inclusion hAR a
  have hcoe : ((monomial tA α' : away A (h : K)) : K) = m0 := by
    rw [hxm, e1, ← hm0def, ← hmR, e2]
  have hpi' : ∀ R' ∈ spec (away A (h : K)), pullback F.X F.π R' = spanIn R' {((monomial tA α' : away A (h : K)) : K)} := fun R' hR' => by
    rw [hcoe]; exact hcoh R' (hsp R' hR')
  have hne : (Finset.univ.filter (fun i => α' i ≠ 0)).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have h1' : monomial tA α' = 1 := by
      simp only [monomial]
      exact Finset.prod_eq_one fun i _ => by rw [not_not.1 (hne (Finset.mem_univ i)), pow_zero]
    apply h1
    rw [hpi, ← hcoe, h1']
    exact mem_spanIn_singleton.2 ⟨1, one_mem _, by simp⟩
  refine ⟨(away A (h : K)), n, Finset.univ.filter (fun i => α' i ≠ 0), α', tA, g, Rb, i1, i2, i3, tb, eb, hA', hsubU, hRA', hne,
    fun i hi => Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hi).2,
    fun i hi => by simpa using hi, hpg', hreg, hpi', ?_, htb, heb⟩
  intro R' hR' h1'
  have hA'R' : (away A (h : K)) ≤ R' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR'
  obtain ⟨Q, hQ, hQU, -, hQloc⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.exists_isPrime_eq_localizationAt_of_mem_spec hA'R' hR'
  letI : Algebra (away A (h : K)) R' := (Subalgebra.inclusion hA'R').toRingHom.toAlgebra
  haveI := hQ
  haveI := hQloc
  have hmem : monomial tA α' ∈ Q := by
    rw [hQU]
    intro hu
    apply h1'
    rw [hpi' R' hR']
    exact mem_spanIn_singleton.2 ⟨_, hu.2.2, (inv_mul_cancel₀ hu.2.1).symm⟩
  exact hδ Q hmem R'

theorem exists_zariskiChart_of_dominates {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p) (hCN : AdicCompletionNoetherian.{u}) (hRing : LogChartExistsAtPrime Λ) :
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K j)
    (W U : PointSpace Λ K) (R : Subalgebra Λ K), F.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t →
    (∃ R0 ∈ F.X, Dominates R R0) → IsOpenSubspace U W → R ∈ U → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R → (1 : K) ∉ pullback F.X F.π R →
    ∃ c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) U, R ∈ spec c.A ∧
      ∀ R' ∈ spec c.A, (1 : K) ∉ pullback F.X F.π R' → DimAddPDegreeEq p R' c.n := by
  intro p _ κ _ _ red e m s t φ hB K _ _ _ j F W U R hFp0 hsc hW hU hR hsnc h1
  obtain ⟨A, n, xs, α, tA, g, Rb, _, _, _, tb, eb, hchart, hsub, hRA, hxs, hpos, hzero, hpg, hreg, hpi, hδ, htb,
    heb⟩ := exists_isNormalAffineChart_of_dominates hRing p κ red e m s t φ hB K j F W U R hFp0 hsc hW hU hR hsnc h1
  haveI : IsNoetherianRing Λ := FrobeniusLiftBase.isNoetherianRing_of_frobeniusLiftBase hB
  haveI : Algebra.FiniteType Λ A := (Subalgebra.fg_iff_finiteType A).1 hchart.1
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing Λ A
  obtain ⟨S, _, C, E, hCxs, hCα, hι⟩ := exists_chartOfAffine_of_isSMulRegular_monomial p (hFL p) hCN xs hxs α hpos hzero tA g hpg hreg tb htb eb heb
  refine ⟨{ n := n, S := S, C := C, A := A, chart := hchart, sub := hsub, xA := tA, fch := E,
            hx := fun i => hι i, pi := fun R' hR' => ?_ }, hRA, hδ⟩
  rw [hpi R' hR', hCα]
  rfl

theorem existsZariskiChartAt_of_logChartExistsAtPrime {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p) (hRing : LogChartExistsAtPrime Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ExistsZariskiChartAt Λ := by
  intro p _ κ _ _ red e m s t φ hB K _ _ _ j F W U R hFp hsc hU hR hdom hsnc h1
  exact exists_zariskiChart_of_dominates hFL Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian hRing p κ red e m s t φ hB K j F W U R hFp hsc hdom hU hR hsnc h1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.ZariskiChart

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart

universe u

theorem existsZariskiChartAt_of_localTiltExists {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p) (hLocalTilt : LocalTiltExists Λ)
    (hK2 : ∀ (p : ℕ) [Fact p.Prime], PBasisOfRegularLocalRing.{u} p) (hN : ∀ (p : ℕ) [Fact p.Prime], PBasisSpreadsOut.{u} p)
    (hReg : ∀ (p : ℕ) [Fact p.Prime], KunzRegularity.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ExistsZariskiChartAt Λ :=
  ZariskiChart.existsZariskiChartAt_of_logChartExistsAtPrime hFL (logChartExistsAtPrime_of_localTiltExists hLocalTilt hK2 hN hReg)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart
