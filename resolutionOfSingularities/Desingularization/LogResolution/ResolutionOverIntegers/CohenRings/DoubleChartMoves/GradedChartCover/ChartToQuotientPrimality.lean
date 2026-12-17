import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CompletionIdealRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartDefiningEquationPrime
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AwayGradedRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GradingPreservingMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LexGrading
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.HomogeneousPrimeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousPrimeLocalization end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousPrimeLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousPrimeLocalization

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance IsLocalRing DirectSum

universe w

section
variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.isPrime_map_span_natCast_localization (p : ℕ) [Fact p.Prime] (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LocalizationIsRegular p n S) (hIL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CotangentLinearIndependentOfCoordsMem p n S) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (Q : Ideal S) [Q.IsPrime] (hp : (p : S) ∈ Q) :
    ((Ideal.span {(p : S)}).map (algebraMap S (Localization.AtPrime Q))).IsPrime := by
  have : IsRegularLocalRing (Localization.AtPrime Q) := hR C Q
  obtain ⟨hy, hli⟩ := hIL C Q (k := 0) (fun j => Fin.elim0 j) (fun a _ _ => Fin.elim0 a) hp
    (fun j => Fin.elim0 j)
  obtain ⟨_, hreg⟩ := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent _ hy hli
  have := hreg
  have hd := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain
    (Localization.AtPrime Q ⧸ Ideal.span (Set.range (fun j => algebraMap S (Localization.AtPrime Q)
      ((Fin.cases (p : S) (fun j : Fin 0 => C.coord (Fin.elim0 j)) : Fin (0 + 1) → S) j))))
  have e : Ideal.span (Set.range (fun j => algebraMap S (Localization.AtPrime Q)
      ((Fin.cases (p : S) (fun j : Fin 0 => C.coord (Fin.elim0 j)) : Fin (0 + 1) → S) j))) =
      (Ideal.span {(p : S)}).map (algebraMap S (Localization.AtPrime Q)) := by
    rw [Ideal.map_span]
    congr 1
    ext y
    simp only [Set.mem_range, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨(p : S), rfl, ?_⟩
      rw [Fin.fin_one_eq_zero j]; rfl
    · rintro ⟨z, rfl, rfl⟩
      exact ⟨0, rfl⟩
  rw [← e]
  exact (Ideal.Quotient.isDomain_iff_prime _).1 hd

end

section
variable {T : Type w} [CommRing T]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.mem_map_localization_iff_exists_mul_mem {I z : Ideal T} [z.IsPrime] {b : T} :
    algebraMap T (Localization.AtPrime z) b ∈ I.map (algebraMap T (Localization.AtPrime z)) ↔ ∃ s, s ∉ z ∧ s * b ∈ I := by
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff z.primeCompl]
  exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, h⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, h⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.exists_not_mem_mul_mem_of_le {I J z : Ideal T} [hJ : J.IsPrime] [z.IsPrime] (hIleJ : I ≤ J) (hJz : J ≤ z)
    (hz : (I.map (algebraMap T (Localization.AtPrime z))).IsPrime) {b : T} (h : ∃ s, s ∉ J ∧ s * b ∈ I) :
    ∃ s, s ∉ z ∧ s * b ∈ I := by
  obtain ⟨s, hs, hb⟩ := h
  have h1 := Ideal.mem_map_of_mem (algebraMap T (Localization.AtPrime z)) hb
  rw [map_mul] at h1
  refine mem_map_localization_iff_exists_mul_mem.1 ((hz.mem_or_mem h1).resolve_left fun h2 => ?_)
  obtain ⟨u, hu, hus⟩ := mem_map_localization_iff_exists_mul_mem.1 h2
  exact (hJ.mem_or_mem (hIleJ hus)).elim (fun h => hu (hJz h)) hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.isPrime_of_isPrime_map_localization_of_connected {I Q : Ideal T} [hQ : Q.IsPrime] (hIQ : I ≤ Q)
    (hloc : ∀ (z : Ideal T) [z.IsPrime], I ≤ z → (I.map (algebraMap T (Localization.AtPrime z))).IsPrime)
    (hconn : ∀ m : Ideal T, m.IsMaximal → ∃ J : Ideal T, J.IsPrime ∧ I ≤ J ∧ J ≤ m ∧ J ≤ Q) : I.IsPrime := by
  have key : ∀ b, (∃ s, s ∉ Q ∧ s * b ∈ I) → b ∈ I := by
    rintro b ⟨s, hs, hb⟩
    refine Ideal.mem_of_localization_maximal fun m hm => ?_
    obtain ⟨J, hJ, hIleJ, hJm, hJQ⟩ := hconn m hm
    exact mem_map_localization_iff_exists_mul_mem.2 (exists_not_mem_mul_mem_of_le hIleJ hJm (hloc m (hIleJ.trans hJm)) ⟨s, fun h => hs (hJQ h), hb⟩)
  refine ⟨fun h => hQ.ne_top (top_le_iff.1 (h ▸ hIQ)), fun {a b} hab => ?_⟩
  have h1 := Ideal.mem_map_of_mem (algebraMap T (Localization.AtPrime Q)) hab
  rw [map_mul] at h1
  exact ((hloc Q hIQ).mem_or_mem h1).imp (fun h => key a (mem_map_localization_iff_exists_mul_mem.1 h)) (fun h => key b (mem_map_localization_iff_exists_mul_mem.1 h))

end

section
variable {p n : ℕ} {S A : Type w} [CommRing S] [CommRing A] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {x : Fin n → A}
  (E : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartOfAffine C A (Ideal.span {∏ i, x i ^ C.α i}))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.chartToQuotient {J : Ideal S} (hJ : C.completionIdeal ≤ J) : A →+* S ⧸ J :=
  (Ideal.Quotient.factor ((Ideal.span_singleton_le_iff_mem _).2 (hJ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.definingEquation_mem_completionIdeal C)))).comp E.ι

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.chartToQuotient_eq_mk {J : Ideal S} (hJ : C.completionIdeal ≤ J) {a : A} {s : S} (h : Ideal.Quotient.mk _ s = E.ι a) :
    chartToQuotient E hJ a = Ideal.Quotient.mk J s := by
  rw [chartToQuotient, RingHom.comp_apply, ← h, Ideal.Quotient.factor_mk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.exists_eq_add_monomial_mul_add_definingEquation_mul (s : S) : ∃ (a : A) (sa : S), Ideal.Quotient.mk _ sa = E.ι a ∧ ∃ y z, s = sa + C.monomial * y + C.definingEquation p * z := by
  obtain ⟨a, y, hy⟩ := (E.modπ 1).1 s
  obtain ⟨sa, hsa⟩ := Ideal.Quotient.mk_surjective (E.ι a)
  rw [← hsa, ← map_sub, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hy
  obtain ⟨z, hz⟩ := hy
  exact ⟨a, sa, hsa, y, z, by rw [mul_comm _ z, hz]; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.chartToQuotient_surjective {J : Ideal S} (hJ : C.completionIdeal ≤ J) : Function.Surjective (chartToQuotient E hJ) := fun b => by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨a, sa, hsa, y, z, e⟩ := exists_eq_add_monomial_mul_add_definingEquation_mul E s
  refine ⟨a, ?_⟩
  rw [chartToQuotient_eq_mk E hJ hsa, eq_comm, Ideal.Quotient.eq, e, add_assoc, add_sub_cancel_left]
  exact J.add_mem (J.mul_mem_right _ (hJ (Ideal.subset_span (by simp)))) (J.mul_mem_right _ (hJ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.definingEquation_mem_completionIdeal C)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.coord_dvd_monomial {i : Fin n} (hi : i ∈ C.xs) : C.coord i ∣ C.monomial :=
  (dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (C.α_pos i hi))).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.completionIdeal_le_span_natCast_coord {i : Fin n} (hi : i ∈ C.xs) : C.completionIdeal ≤ Ideal.span {(p : S), C.coord i} := by
  refine Ideal.span_le.2 (Set.insert_subset_iff.2 ⟨Ideal.subset_span (by simp), Set.singleton_subset_iff.2 ?_⟩)
  obtain ⟨c, hc⟩ := coord_dvd_monomial (C := C) hi
  rw [SetLike.mem_coe, hc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.ker_chartToQuotient_eq_span {u : S} {xu : A} (hu : u ∣ C.monomial) (hxu : E.ι xu = Ideal.Quotient.mk _ u) (hd : xu ∣ ∏ i, x i ^ C.α i)
    (hJ : C.completionIdeal ≤ Ideal.span {(p : S), u}) : RingHom.ker (chartToQuotient E hJ) = Ideal.span {xu} := by
  refine le_antisymm (fun a ha => ?_) ?_
  · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (E.ι a)
    rw [RingHom.mem_ker, chartToQuotient_eq_mk E hJ hs, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair] at ha
    obtain ⟨c₁, c₂, e⟩ := ha
    obtain ⟨w, hw⟩ := hu
    obtain ⟨b, sb, hsb, y, z, e2⟩ := exists_eq_add_monomial_mul_add_definingEquation_mul E (c₁ * w * C.g + c₂)
    have h1 : a - xu * b ∈ Ideal.span {∏ i, x i ^ C.α i} ^ 1 := by
      refine (E.modπ 1).2 _ ⟨u * y, ?_⟩
      rw [map_sub, map_mul, ← hs, hxu, ← hsb, ← map_mul, ← map_sub, Ideal.Quotient.eq, Ideal.mem_span_singleton']
      refine ⟨c₁ + u * z, ?_⟩
      have e3 : (p : S) = C.definingEquation p + u * w * C.g := by rw [StrictLogChart.definingEquation, hw]; ring
      rw [e3] at e
      linear_combination e - u * e2
    rw [pow_one] at h1
    have h2 : a - xu * b ∈ Ideal.span {xu} := Ideal.span_singleton_le_span_singleton.2 hd h1
    simpa using Ideal.add_mem _ h2 (Ideal.mul_mem_right b _ (Ideal.mem_span_singleton_self xu))
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, chartToQuotient_eq_mk E hJ hxu.symm, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.exists_isPrime_comap_of_monomial_mem (hx : ∀ i, E.ι (x i) = Ideal.Quotient.mk _ (C.coord i)) (q : Ideal A) [q.IsPrime]
    (hq : (∏ i, x i ^ C.α i) ∈ q) :
    ∃ Q : Ideal S, Q.IsPrime ∧ C.completionIdeal ≤ Q ∧ ∀ a s, Ideal.Quotient.mk _ s = E.ι a → (s ∈ Q ↔ a ∈ q) := by
  have hk : RingHom.ker (chartToQuotient E (le_refl C.completionIdeal)) ≤ q := by
    have := ker_chartToQuotient_eq_span E (u := C.monomial) dvd_rfl (by
      rw [StrictLogChart.monomial, map_prod, map_prod]; exact Finset.prod_congr rfl fun i _ => by rw [map_pow, map_pow, hx]) dvd_rfl le_rfl
    exact this.le.trans ((Ideal.span_singleton_le_iff_mem _).2 hq)
  have := Ideal.map_isPrime_of_surjective (chartToQuotient_surjective E (le_refl C.completionIdeal)) hk
  refine ⟨(q.map (chartToQuotient E le_rfl)).comap (Ideal.Quotient.mk C.completionIdeal), Ideal.comap_isPrime _ _, fun s hs => ?_, fun a s h => ?_⟩
  · rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hs]; exact Ideal.zero_mem _
  · rw [Ideal.mem_comap, ← chartToQuotient_eq_mk E le_rfl h, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ (chartToQuotient_surjective E le_rfl),
      sup_eq_left.2 (show Ideal.comap (chartToQuotient E (le_refl C.completionIdeal)) ⊥ ≤ q from hk)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.isPrime_span_natCast_coord_of_isPrime_span (hx : ∀ i, E.ι (x i) = Ideal.Quotient.mk _ (C.coord i)) {i : Fin n} (hi : i ∈ C.xs)
    (h : (Ideal.span {x i}).IsPrime) : (Ideal.span {(p : S), C.coord i}).IsPrime := by
  have hk := ker_chartToQuotient_eq_span E (coord_dvd_monomial hi) (hx i) ((dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (C.α_pos i hi))).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) (completionIdeal_le_span_natCast_coord hi)
  rw [← hk] at h
  have := (Ideal.Quotient.isDomain_iff_prime _).2 h
  exact (Ideal.Quotient.isDomain_iff_prime _).1
    (RingHom.quotientKerEquivOfSurjective (chartToQuotient_surjective E (completionIdeal_le_span_natCast_coord hi))).symm.toMulEquiv.isDomain

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.isPrime_map_span_of_isPrime_map_span_natCast_coord (hx : ∀ i, E.ι (x i) = Ideal.Quotient.mk _ (C.coord i)) {i : Fin n} (hi : i ∈ C.xs) (q : Ideal A) [q.IsPrime]
    (Q : Ideal S) [Q.IsPrime] (hcQ : C.completionIdeal ≤ Q) (hQ : ∀ a s, Ideal.Quotient.mk _ s = E.ι a → (s ∈ Q ↔ a ∈ q)) (hxq : x i ∈ q)
    (hP : ((Ideal.span {(p : S), C.coord i}).map (algebraMap S (Localization.AtPrime Q))).IsPrime) :
    ((Ideal.span {x i}).map (algebraMap A (Localization.AtPrime q))).IsPrime := by
  have hk := ker_chartToQuotient_eq_span E (coord_dvd_monomial hi) (hx i) ((dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (C.α_pos i hi))).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) (completionIdeal_le_span_natCast_coord hi)
  have hJQ : Ideal.span {(p : S), C.coord i} ≤ Q := Ideal.span_le.2 (Set.insert_subset_iff.2
    ⟨hcQ (Ideal.subset_span (by simp)), Set.singleton_subset_iff.2 ((hQ _ _ (hx i).symm).2 hxq)⟩)
  have tr : ∀ a s, Ideal.Quotient.mk _ s = E.ι a →
      ((∃ u, u ∉ Q ∧ u * s ∈ Ideal.span {(p : S), C.coord i}) ↔ ∃ u, u ∉ q ∧ u * a ∈ Ideal.span {x i}) := by
    intro a s hs
    constructor
    · rintro ⟨u, hu, hus⟩
      obtain ⟨b, hb⟩ := chartToQuotient_surjective E (completionIdeal_le_span_natCast_coord hi) (Ideal.Quotient.mk _ u)
      obtain ⟨sb, hsb⟩ := Ideal.Quotient.mk_surjective (E.ι b)
      refine ⟨b, fun hbq => hu ?_, ?_⟩
      · rw [chartToQuotient_eq_mk E _ hsb, Ideal.Quotient.eq] at hb
        simpa using Q.sub_mem ((hQ b sb hsb).2 hbq) (hJQ hb)
      · rw [← hk, RingHom.mem_ker, map_mul, hb, chartToQuotient_eq_mk E _ hs, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hus
    · rintro ⟨b, hb, hba⟩
      obtain ⟨sb, hsb⟩ := Ideal.Quotient.mk_surjective (E.ι b)
      refine ⟨sb, fun h => hb ((hQ b sb hsb).1 h), ?_⟩
      rwa [← hk, RingHom.mem_ker, map_mul, chartToQuotient_eq_mk E _ hsb, chartToQuotient_eq_mk E _ hs, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hba
  have hP0 : (((Ideal.span {x i}).map (algebraMap A (Localization.AtPrime q))).comap
      (algebraMap A (Localization.AtPrime q))).IsPrime := by
    refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
    · obtain ⟨u, hu, h1⟩ := mem_map_localization_iff_exists_mul_mem.1 (Ideal.mem_comap.1 ((Ideal.eq_top_iff_one _).1 h))
      exact hu (by simpa using (Ideal.span_singleton_le_iff_mem _).2 hxq h1)
    · obtain ⟨sa, hsa⟩ := Ideal.Quotient.mk_surjective (E.ι a)
      obtain ⟨sb, hsb⟩ := Ideal.Quotient.mk_surjective (E.ι b)
      have h1 := mem_map_localization_iff_exists_mul_mem.2 ((tr (a * b) (sa * sb) (by rw [map_mul, map_mul, hsa, hsb])).2 (mem_map_localization_iff_exists_mul_mem.1 (Ideal.mem_comap.1 hab)))
      rw [map_mul] at h1
      exact (hP.mem_or_mem h1).imp (fun h => Ideal.mem_comap.2 (mem_map_localization_iff_exists_mul_mem.2 ((tr a sa hsa).1 (mem_map_localization_iff_exists_mul_mem.1 h))))
        (fun h => Ideal.mem_comap.2 (mem_map_localization_iff_exists_mul_mem.2 ((tr b sb hsb).1 (mem_map_localization_iff_exists_mul_mem.1 h))))
  exact (IsLocalization.isPrime_iff_isPrime_disjoint q.primeCompl _ _).2 ⟨hP0, Set.disjoint_left.2 fun u hu hm => by
    obtain ⟨v, hv, h1⟩ := mem_map_localization_iff_exists_mul_mem.1 (Ideal.mem_comap.1 hm)
    exact (‹q.IsPrime›.mem_or_mem ((Ideal.span_singleton_le_iff_mem _).2 hxq h1)).elim hv hu⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking
