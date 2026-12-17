import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ChartToQuotientPrimality
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.HomogeneousSubmodule
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousPrimeLocalization end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousPrimeLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousPrimeLocalization

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance DirectSum

universe w

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.map_isPrime_of_mul_mem {S S' : Type w} [CommRing S] [CommRing S'] [Algebra S S'] (I P : Ideal S) (hP : P.IsPrime) (hIP : I ≤ P)
    (F : S) [IsLocalization.Away F S'] (hF : F ∉ P) (hk : ∀ x ∈ P, F * x ∈ I) : (I.map (algebraMap S S')).IsPrime := by
  have e : I.map (algebraMap S S') = P.map (algebraMap S S') := by
    apply le_antisymm (Ideal.map_mono hIP)
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap]
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := S') F
    have h1 : algebraMap S S' x = ↑u⁻¹ * algebraMap S S' (F * x) := by
      rw [map_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [h1]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hk x hx))
  rw [e]
  refine IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers F) _ P hP (Set.disjoint_left.2 ?_)
  rintro _ ⟨m, rfl⟩ hm
  exact hF (hP.mem_of_pow_mem m hm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.exists_homogeneous_away_span_isPrime {n : ℕ} {A : Type w} [CommRing A] [IsNoetherianRing A] {j : ℕ}
    (𝒜 : (Fin j → ℤ) → AddSubgroup A) [GradedRing 𝒜] (xs : Finset (Fin n)) (x : Fin n → A) (wt : Fin n → Fin j → ℤ)
    (hwt : ∀ i ∈ xs, x i ∈ 𝒜 (wt i)) (Q : Ideal A) [hQ : Q.IsPrime] (ht : ∀ i ∈ xs, x i ∈ Q)
    (hpr : ∀ i ∈ xs, ((Ideal.span {x i}).map (algebraMap A (Localization.AtPrime Q))).IsPrime) :
    ∃ d, ∃ F ∈ 𝒜 d, F ∉ Q ∧ ∀ (A' : Type w) [CommRing A'] [Algebra A A'] [IsLocalization.Away F A'],
      ∀ i ∈ xs, (Ideal.span {algebraMap A A' (x i)}).IsPrime := by
  classical
  have one_nQ : (1 : A) ∉ Q := fun h => hQ.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hi : ∀ i, ∃ d, ∃ f ∈ 𝒜 d, f ∉ Q ∧ (i ∈ xs → ∃ P : Ideal A, P.IsPrime ∧
      Ideal.span {x i} ≤ P ∧ P ≤ Q ∧ ∀ y ∈ P, f * y ∈ Ideal.span {x i}) := by
    intro i
    by_cases h : i ∈ xs
    · obtain ⟨d, f, hf, hfQ, P, hP, hIP, hPQ, hk⟩ := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousPrimeLocalization.exists_homogeneous_prime_mul_mem_of_isPrime_map 𝒜
        (Ideal.homogeneous_span 𝒜 {x i} (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact ⟨wt i, hwt i h⟩))
        ((Ideal.span_singleton_le_iff_mem _).2 (ht i h)) (hpr i h)
      exact ⟨d, f, hf, hfQ, fun _ => ⟨P, hP, hIP, hPQ, hk⟩⟩
    · exact ⟨0, 1, SetLike.GradedOne.one_mem, one_nQ, fun h' => absurd h' h⟩
  choose dd ff hff hffQ hP using hi
  have hF : ∏ i, ff i ∉ Q := (Submonoid.prod_mem Q.primeCompl (fun i _ => hffQ i) : ∏ i, ff i ∈ Q.primeCompl)
  refine ⟨∑ i, dd i, ∏ i, ff i,
    SetLike.prod_mem_graded (A := 𝒜) (i := dd) (g := ff) (F := Finset.univ) (fun i _ => hff i), hF, ?_⟩
  intro A' _ _ _ i hi
  obtain ⟨P, hPp, hIP, hPQ, hk⟩ := hP i hi
  have := map_isPrime_of_mul_mem (S' := A') _ P hPp hIP (∏ i, ff i) (fun h => hF (hPQ h)) (fun y hy => by
    have : (∏ i, ff i) * y = (∏ i' ∈ Finset.univ.erase i, ff i') * (ff i * y) := by
      rw [← Finset.mul_prod_erase Finset.univ ff (Finset.mem_univ i)]; ring
    rw [this]; exact Ideal.mul_mem_left _ _ (hk y hy))
  rwa [Ideal.map_span, Set.image_singleton] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.span_natCast_isPrime {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type w} [CommRing S] (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LocalizationIsRegular p n S)
    (hIL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CotangentLinearIndependentOfCoordsMem p n S) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (Q : Ideal S) [Q.IsPrime] (hp : (p : S) ∈ Q)
    (ht : ∀ i ∈ C.xs, C.coord i ∈ Q) (hi : ∀ i ∈ C.xs, (Ideal.span {(p : S), C.coord i}).IsPrime) :
    (Ideal.span {(p : S)}).IsPrime := by
  refine isPrime_of_isPrime_map_localization_of_connected (Q := Q) ((Ideal.span_singleton_le_iff_mem _).2 hp)
    (fun z _ hz => isPrime_map_span_natCast_localization p hR hIL C z ((Ideal.span_singleton_le_iff_mem _).1 hz)) fun m hm => ?_
  have hcm : C.completionIdeal ≤ m := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.completionIdeal_le_jacobson_bot C).trans
    (sInf_le (⟨bot_le, hm⟩ : (⊥ : Ideal S) ≤ m ∧ m.IsMaximal) : (⊥ : Ideal S).jacobson ≤ m)
  have hx : C.monomial ∈ m := hcm (Ideal.subset_span (by simp))
  obtain ⟨i, -, h⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hm.isPrime)).1 hx
  have hα : C.α i ≠ 0 := fun h0 => hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa [h0] using h))
  have hxs : i ∈ C.xs := by by_contra hn; exact hα (C.α_zero i hn)
  refine ⟨_, hi i hxs, Ideal.span_mono (by simp), Ideal.span_le.2 (Set.insert_subset_iff.2
    ⟨hcm (Ideal.subset_span (by simp)), Set.singleton_subset_iff.2 (hm.isPrime.mem_of_pow_mem _ h)⟩),
    Ideal.span_le.2 (Set.insert_subset_iff.2 ⟨hp, Set.singleton_subset_iff.2 (ht i hxs)⟩)⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking
