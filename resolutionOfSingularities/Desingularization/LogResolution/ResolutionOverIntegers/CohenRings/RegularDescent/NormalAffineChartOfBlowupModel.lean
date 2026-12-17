import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogChartOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ZariskiChartLogLift
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart
namespace LogChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance IsLocalRing

theorem exists_isNormalAffineChart_of_isBlowupModel {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
    {p : ℕ} [Fact p.Prime] (hRing : LogChartExistsOverBase p k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) (hFp : F.p = p) (hnn : NonUnitsMemBoundaryIdeal F)
    {W U : PointSpace k K} {R : Subalgebra k K} (hW : F.IsBlowupModel W) (hU : IsOpenSubspace U W) (hRU : R ∈ U)
    (hs : IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) (h1 : (1 : K) ∉ pullback F.X F.π R) :
    ∃ (A : Subalgebra k K) (n : ℕ) (xs : Finset (Fin n)) (α : Fin n → ℕ) (tA : Fin n → A) (g : A)
      (Rb : Type u) (_ : CommRing Rb) (_ : CharP Rb p) (_ : IsNoetherianRing Rb) (tb : Fin n → Rb)
      (eb : Rb ⧸ Ideal.span {monomial tb α} ≃+* A ⧸ Ideal.span {monomial tA α}),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ spec A ⊆ U ∧ R ∈ spec A ∧ xs.Nonempty ∧ (∀ i ∈ xs, 1 ≤ α i) ∧ (∀ i ∉ xs, α i = 0) ∧
      (p : A) = monomial tA α * g ∧ IsSMulRegular A (monomial tA α) ∧
      (∀ R' ∈ spec A, pullback F.X F.π R' = spanIn R' {((monomial tA α : A) : K)}) ∧
      IsPBasisOfRing p tb ∧ (∀ i, eb (Ideal.Quotient.mk _ (tb i)) = Ideal.Quotient.mk _ (tA i)) ∧
      ((p : K) = 0 → g = 0) ∧
      ∃ (_ : IsLocalRing R) (h : ∀ l ∈ xs, ((tA l : A) : K) ∈ R)
        (hm : ∀ l : xs, (⟨_, h l l.2⟩ : R) ∈ IsLocalRing.maximalIdeal R),
        LinearIndependent (IsLocalRing.ResidueField R)
          (fun l : xs => (IsLocalRing.maximalIdeal R).toCotangent ⟨_, hm l⟩) := by
  classical
  obtain ⟨normalChart, hA0, hRA0, hA0U⟩ := hU.2 R hRU
  have hRpt : IsChartPoint R := ⟨normalChart, hA0, hRA0⟩
  have hloc : IsLocalSubalgebra R := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint hRpt).1
  haveI : IsLocalRing R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_iff.1 hloc
  obtain ⟨R0, hR0, hdom⟩ : ∃ R0 ∈ F.X, Dominates R R0 := by
    obtain ⟨J, -, hWe⟩ := hW
    have h' := hU.1 hRU
    rw [hWe] at h'
    obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h'
    exact ⟨R0, hR0, hdom⟩
  have hpR : (p : K) ∈ pullback F.X F.π R :=
    Submodule.subset_span ⟨R0, hR0, hdom, by have h' := F.pπ R0 hR0; rwa [hFp] at h'⟩
  have hnnR : ∀ a : k, ¬ IsUnit a → algebraMap k K a ∈ pullback F.X F.π R := fun a ha =>
    Submodule.subset_span ⟨R0, hR0, hdom, hnn R0 hR0 a ha⟩
  obtain ⟨r, x, α, g1₀, hα, hnon, hdim, hpi, hpg₀⟩ :=
    exists_monomial_generator_of_isStrictNormalCrossingsPrincipal hRpt hs h1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.pullback_apply_subset F.var F.idl R) p hpR
  obtain ⟨g1, hpg, hg1⟩ : ∃ g1 : R, (p : R) = (∏ i, x i ^ α i) * g1 ∧ ((p : K) = 0 → g1 = 0) := by
    by_cases hp0 : (p : K) = 0
    · refine ⟨0, Subtype.ext ?_, fun _ => rfl⟩
      simpa using hp0
    · exact ⟨g1₀, hpg₀, fun h => absurd h hp0⟩
  obtain ⟨m0, hm0def⟩ : ∃ m0 : K, ((∏ i, x i ^ α i : R) : K) = m0 := ⟨_, rfl⟩
  have hm0R : m0 ∈ R := hm0def ▸ (∏ i, x i ^ α i : R).2
  rw [hm0def] at hpi
  obtain ⟨hc, hcA0, hcU, hcoh⟩ := exists_away_pullback_eq_spanIn_singleton F hW hU hA0 hA0U hRA0 hm0R hpi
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
  have hnnq : ∀ a : k, ¬ IsUnit a →
      algebraMap A R (algebraMap k A a) ∈ Ideal.span {algebraMap A R (monomial xA α)} := by
    intro a ha
    rw [hmR, Ideal.mem_span_singleton']
    have h2 := hnnR a ha
    rw [hpi] at h2
    obtain ⟨c, hc', hce⟩ := mem_spanIn_singleton.1 h2
    refine ⟨⟨c, hc'⟩, Subtype.ext ?_⟩
    show c * ((∏ i, x i ^ α i : R) : K) = algebraMap k K a
    rw [hm0def]; exact hce.symm
  have hnonA : (Ideal.span (Set.range fun i => algebraMap A R (xA i)) : Set R) = nonunits R := by
    rw [hxR]; exact hnon
  obtain ⟨h, hhq, hBall⟩ := hRing A q R r xA α g1A hα hpA hnnq hnonA hdim
  have hhU : IsUnitIn R (h : K) := by
    by_contra hn; exact hhq ((hqU h).2 hn)
  have h0 : (h : K) ≠ 0 := hhU.2.1
  have hRA' : R ∈ spec (away A (h : K)) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn h.2 h0 hRA hhU
  have hA' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (away A (h : K)) := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away hA h.2 h0).1
  letI : Algebra A (away A (h : K)) := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A (h : K))).toRingHom.toAlgebra
  haveI : IsLocalization.Away h (away A (h : K)) := isLocalization_away h.2 h0
  obtain ⟨n, α', tA, g, Rb, i1, i2, i3, tb, eb, hxm, hpg', hreg, htb, heb, hgg, ρ, hρ, hρinj⟩ := hBall (away A (h : K))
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
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : IsNoetherianRing R := IsLocalization.isNoetherianRing q.primeCompl R inferInstance
  have hxmR : ∀ i, (x i : R) ∈ maximalIdeal R := fun i => by
    have h3 : (x i : R) ∈ (Ideal.span (Set.range x) : Set R) := Ideal.subset_span ⟨i, rfl⟩
    rw [hnon] at h3; exact h3
  have hcoeρ : ∀ l ∈ Finset.univ.filter (fun i => α' i ≠ 0), ((tA l : away A (h : K)) : K) = ((x (ρ l) : R) : K) := by
    intro l hl
    rw [hρ l (Finset.mem_filter.1 hl).2, e1]
  have hmemR : ∀ l ∈ Finset.univ.filter (fun i => α' i ≠ 0), ((tA l : away A (h : K)) : K) ∈ R := fun l hl => by
    rw [hcoeρ l hl]; exact (x (ρ l)).2
  have hmm : ∀ l : (Finset.univ.filter (fun i => α' i ≠ 0) : Finset (Fin n)), (⟨_, hmemR l l.2⟩ : R) ∈ maximalIdeal R :=
    fun l => by
      have h3 : (⟨_, hmemR l l.2⟩ : R) = x (ρ l) := Subtype.ext (hcoeρ l l.2)
      rw [h3]; exact hxmR _
  have hli := linearIndependent_toCotangent_of_krullDim_eq x hxmR hnon hdim
  have heqf : (fun l : (Finset.univ.filter (fun i => α' i ≠ 0) : Finset (Fin n)) =>
      (maximalIdeal R).toCotangent ⟨_, hmm l⟩) =
      (fun i => (maximalIdeal R).toCotangent ⟨x i, hxmR i⟩) ∘ (fun l : (Finset.univ.filter (fun i => α' i ≠ 0) : Finset (Fin n)) => ρ l) := by
    funext l
    simp only [Function.comp]
    congr 1
    exact Subtype.ext (Subtype.ext (hcoeρ l l.2))
  refine ⟨(away A (h : K)), n, Finset.univ.filter (fun i => α' i ≠ 0), α', tA, g, Rb, i1, i2, i3, tb, eb, hA', hsubU, hRA', hne,
    fun i hi => Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hi).2,
    fun i hi => by simpa using hi, hpg', hreg, hpi', htb, heb, ?_, inferInstance, hmemR, hmm, ?_⟩
  · intro hp0
    have hg0 : g1A = 0 := Subtype.ext (by show ((g1 : R) : K) = 0; rw [hg1 hp0]; rfl)
    rw [hgg, hg0, map_zero]
  · rw [heqf]
    exact hli.comp _ (fun l l' hll => Subtype.ext (hρinj l l' (Finset.mem_filter.1 l.2).2 (Finset.mem_filter.1 l'.2).2 hll))

end LogChart
end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
