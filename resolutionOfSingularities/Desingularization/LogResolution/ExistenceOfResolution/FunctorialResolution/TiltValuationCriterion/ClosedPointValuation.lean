import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.ChartValuativeCriterion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.FiniteTypeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ClosedPointValuation
open AlgebraicGeometry CategoryTheory NNReal Topology

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.mem_closedPoint_iff_valuation_lt_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (x : PrimeSpectrum O) (hx : IsClosed ({x} : Set (PrimeSpectrum O)))
    (b : O) : b ∈ x.asIdeal ↔ Vp.v b < 1 := by
  have hM : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).1 hx
  have sub : x.asIdeal ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal Vp.v Vp.le_one := by
    intro c hc
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.mem_valuationLtOneIdeal]
    by_contra hlt
    have h1 : Vp.v c = 1 := le_antisymm (Vp.le_one c) (not_lt.1 hlt)
    have hdvd : c ∣ 1 := Vp.dvd_of_le 1 c (by rw [h1, map_one])
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ hc (isUnit_of_dvd_one hdvd))
  have heq := hM.eq_of_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal_isPrime Vp.v Vp.le_one).ne_top sub
  rw [heq]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.mem_valuationLtOneIdeal

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.bot_isPrime_of_perfectCompleteValuation (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : (⊥ : Ideal O).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_bot]
    intro h
    have := congrArg Vp.v h
    rw [map_one, map_zero] at this
    exact one_ne_zero this
  · intro a b hab
    rw [Ideal.mem_bot] at hab ⊢
    rw [Ideal.mem_bot]
    have := congrArg Vp.v hab
    rw [map_mul, map_zero, mul_eq_zero] at this
    exact this.imp (Vp.eq_zero a) (Vp.eq_zero b)

end

section
variable {X : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.fromSpec_minimal_not_mem_of_isNowhereDense (U : X.affineOpens) [IsNoetherianRing Γ(X, U)] (q : PrimeSpectrum Γ(X, U))
    (hq : q.asIdeal ∈ minimalPrimes Γ(X, U)) (Z : Set X) (hZc : IsClosed Z) (hZn : IsNowhereDense Z) :
    U.2.fromSpec.base q ∉ Z := by
  intro hqZ
  let M : Set (Ideal Γ(X, U)) := minimalPrimes Γ(X, U) \ {q.asIdeal}
  have hMf : M.Finite := ((⊥ : Ideal Γ(X, U)).finite_minimalPrimes_of_isNoetherianRing Γ(X, U)).subset
    Set.sdiff_subset
  let O' : Set (PrimeSpectrum Γ(X, U)) := (⋃ q' ∈ M, PrimeSpectrum.zeroLocus (q' : Set Γ(X, U)))ᶜ
  have hO' : IsOpen O' :=
    (hMf.isClosed_biUnion fun q' _ => PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  have hqO : q ∈ O' := by
    simp only [O', Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro q' hq' hz
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe] at hz
    have hle := hq.2 ⟨hq'.1.1.1, bot_le⟩ hz
    exact hq'.2 (le_antisymm hz hle)
  have hsub : ∀ r ∈ O', q.asIdeal ≤ r.asIdeal := by
    intro r hr
    obtain ⟨q'', hq'', hle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal Γ(X, U))) (J := r.asIdeal) bot_le
    by_cases he : q'' = q.asIdeal
    · exact he ▸ hle
    · exfalso
      apply hr
      exact Set.mem_biUnion (x := q'') ⟨hq'', he⟩ (by rw [PrimeSpectrum.mem_zeroLocus]; exact hle)
  have := U.2.isOpenImmersion_fromSpec
  have himg : IsOpen (U.2.fromSpec.base '' O') := U.2.fromSpec.isOpenEmbedding.isOpenMap _ hO'
  have hZ : U.2.fromSpec.base '' O' ⊆ Z := by
    rintro _ ⟨r, hr, rfl⟩
    have hsp : q ⤳ r := (PrimeSpectrum.le_iff_specializes q r).1 (hsub r hr)
    exact (hsp.map U.2.fromSpec.base.hom.continuous).mem_closed hZc hqZ
  have hint : U.2.fromSpec.base '' O' ⊆ interior (closure Z) :=
    interior_maximal (hZ.trans subset_closure) himg
  rw [hZn] at hint
  exact hint ⟨q, hqO, rfl⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ClosedPointValuation
